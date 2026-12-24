/*
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
*/
#include <Python.h>
#include <lean/lean.h>
#include <stdatomic.h>
#include <string.h>

#ifdef _WIN32
#include <windows.h>
#else
#include <pthread.h>
#endif

/* ## Python Mutex */

#ifdef _WIN32
static CRITICAL_SECTION g_py_mutex;
static INIT_ONCE g_py_mutex_once = INIT_ONCE_STATIC_INIT;
static BOOL CALLBACK py_init_mutex(PINIT_ONCE once, PVOID param, PVOID *ctx) {
  InitializeCriticalSection(&g_py_mutex);
  return TRUE;
}
#define py_mutex_lock()   (InitOnceExecuteOnce(&g_py_mutex_once, py_init_mutex, NULL, NULL), \
                           EnterCriticalSection(&g_py_mutex))
#define py_mutex_unlock() LeaveCriticalSection(&g_py_mutex)
#else
static pthread_mutex_t g_py_mutex;
static pthread_once_t g_py_mutex_once = PTHREAD_ONCE_INIT;
static void py_init_mutex(void) {
  pthread_mutexattr_t attr;
  pthread_mutexattr_init(&attr);
  pthread_mutexattr_settype(&attr, PTHREAD_MUTEX_RECURSIVE);
  pthread_mutex_init(&g_py_mutex, &attr);
  pthread_mutexattr_destroy(&attr);
}
#define py_mutex_lock()   (pthread_once(&g_py_mutex_once, py_init_mutex), \
                           pthread_mutex_lock(&g_py_mutex))
#define py_mutex_unlock() pthread_mutex_unlock(&g_py_mutex)
#endif

/* ## Basics */

static void nop_foreach(void* p, b_lean_obj_arg f) {
  return;
}

typedef struct {
  bool is_held;
  atomic_int holders;
  bool is_initializer;
  bool is_finalizing;
} py_environment;

static py_environment g_py_env = {
  .is_finalizing = false,
  .is_held = false,
  .holders = 0,
};

typedef struct {
  int holders;
  PyGILState_STATE gil;
} py_thread_ctx;

static _Thread_local py_thread_ctx g_py_ctx = {
  .holders = 0,
};

static lean_external_class* g_py_environment_external_class = NULL;
static lean_external_class* g_py_thread_ctx_external_class = NULL;
static lean_external_class* g_py_object_external_class = NULL;

static inline void py_ctx_init(void) {
  g_py_ctx.gil = PyGILState_Ensure();
}

// Increments the context reference counter.
// Returns whether the context is new and should be initialized.
static inline bool py_ctx_acquire(void) {
  return ++g_py_ctx.holders == 1;
}

// Must be paired with `py_gil_release`.
// Never increments the environment reference counter.
static inline void py_gil_ensure(void) {
  if (py_ctx_acquire()) py_ctx_init();
}

// Must be paired with `py_gil_ensure`.
// Never decrements the environment reference counter.
static inline void py_gil_release(void) {
  if (--g_py_ctx.holders == 0) {
    PyGILState_Release(g_py_ctx.gil);
  }
}

static inline void py_finalize(void) {
  if (g_py_env.is_finalizing) {
    // mutex is already locked and the GIL is still held by the finalizer
    return;
  }
  py_mutex_lock();
  if (!g_py_env.is_held) {
    // somebody else resurrected and finalized the environment first
    py_mutex_unlock();
    return;
  }
  // `g_py_env.holders > 0` implies we raced with the environment initializer,
  // they acquired the lock first, and they want the environment alive.
  if (atomic_load(&g_py_env.holders) == 0) {
    if (g_py_env.is_initializer) {
      // Must take GIL within the mutex to avoid deadlock with the mutex.
      // No environment holders implies no context holders / Nerodia GIL holders.
      g_py_ctx.holders = 1;
      py_ctx_init();
      // `Py_Finalize` may reenter Nerodia
      g_py_env.is_finalizing = true;
      Py_Finalize();
      g_py_ctx.holders = 0;
      g_py_env.is_finalizing = false;
      g_py_env.is_held = false;
      py_mutex_unlock();
      return;
    }
    g_py_env.is_held = false;
  }
  py_mutex_unlock();
}

static void py_environment_finalize(void* p) {
  if (atomic_fetch_sub(&g_py_env.holders, 1) == 1) {
    py_finalize();
  }
}

static void py_thread_ctx_foreach(void* p, b_lean_obj_arg f) {
  lean_internal_panic(
    "`PyThreadCtx` marked persistent or multi-threaded. "
    "This is forbidden as `PyThreadCtx` holds the Python GIL.");
}

static void py_thread_ctx_finalize(void* p) {
  if (--g_py_ctx.holders == 0) {
    PyGILState_Release(g_py_ctx.gil);
    if (atomic_fetch_sub(&g_py_env.holders, 1) == 1) {
      py_finalize();
    }
  }
}

static void py_object_finalize(void* p) {
  py_gil_ensure();
  Py_DECREF(p);
  py_gil_release();
  if (atomic_fetch_sub(&g_py_env.holders, 1) == 1) {
    py_finalize();
  }
}

static void py_env_ensure(void) {
  py_mutex_lock();
  if (g_py_env.is_held) {
    atomic_fetch_add(&g_py_env.holders, 1);
  } else {
    if (!g_py_environment_external_class) {
      g_py_environment_external_class = lean_register_external_class(
        py_environment_finalize, nop_foreach);
    }
    if (!g_py_thread_ctx_external_class) {
      g_py_thread_ctx_external_class = lean_register_external_class(
        py_thread_ctx_finalize, py_thread_ctx_foreach);
    }
    if (!g_py_object_external_class) {
      g_py_object_external_class = lean_register_external_class(
        py_object_finalize, nop_foreach);
    }
    if (Py_IsInitialized()) {
      g_py_env.is_initializer = false;
    } else {
      g_py_env.is_initializer = true;
      Py_Initialize();
      // Release the initial GIL and discard the main thread state.
      // Note: Ideally, we could save the main thread state and restore it in
      // `py_finalize`. However, there is no clear way to ensure both happen in
      // the same thread, so we take this approach instead.
      PyEval_SaveThread();
    }
    g_py_env.is_held = true;
    atomic_store(&g_py_env.holders, 1);
  }
  py_mutex_unlock();
}

/* getOrInit : BaseIO PyEnvironment */
LEAN_EXPORT lean_obj_res nerodia_py_environment_get_or_init(void) {
  py_env_ensure();
  return lean_alloc_external(g_py_environment_external_class, NULL);
}

/* getOrInit : BaseIO PyThreadCtx */
LEAN_EXPORT lean_obj_res nerodia_py_thread_ctx_get_or_init(void) {
  if (py_ctx_acquire()) {
    py_env_ensure();
    py_ctx_init();
  }
  return lean_alloc_external(g_py_thread_ctx_external_class, NULL);
}

/* get : CPyCoreIO PyThreadCtx */
LEAN_EXPORT lean_obj_res nerodia_py_thread_ctx_get(void) {
  if (py_ctx_acquire()) {
    // Python holds the context, but Nerodia does not yet
    py_env_ensure();
    py_ctx_init();
  }
  return lean_alloc_external(g_py_thread_ctx_external_class, NULL);
}

/* mk : @& PyEnvironment -> BaseIO PyThreadCtx */
LEAN_EXPORT lean_obj_res nerodia_py_thread_ctx_mk(b_lean_obj_arg env) {
  if (py_ctx_acquire()) {
    atomic_fetch_add(&g_py_env.holders, 1);
    py_ctx_init();
  }
  return lean_alloc_external(g_py_thread_ctx_external_class, NULL);
}

/* env : @& PyThreadCtx -> PyEnvironment */
LEAN_EXPORT lean_obj_res nerodia_py_thread_ctx_env(b_lean_obj_arg ctx) {
  atomic_fetch_add(&g_py_env.holders, 1);
  // Remark: Consider caching this object if performance becomes an issue.
  return lean_alloc_external(g_py_environment_external_class, NULL);
}

static inline lean_obj_res nerodia_of_object(PyObject* o, b_lean_obj_arg env_or_ctx) {
  // convert reference to `env_or_ctx` to a global reference to the Python environment
  atomic_fetch_add(&g_py_env.holders, 1);
  return lean_alloc_external(g_py_object_external_class, o);
}

static inline lean_obj_res nerodia_of_immortal_object(PyObject* o, b_lean_obj_arg env_or_ctx) {
  // Note: Python 3.13+ allows references to immortal objects (e.g., types)
  // to be decremented without an increment, so we can avoid one here.
  return nerodia_of_object(o, env_or_ctx);
}

static inline PyObject* nerodia_to_object(b_lean_obj_arg o) {
  assert(lean_get_external_class(o) == g_py_object_external_class);
  return (PyObject*)lean_get_external_data(o);
}

static inline PyTypeObject* nerodia_to_type_object(b_lean_obj_arg o) {
  return (PyTypeObject*)nerodia_to_object(o);
}

/* ## Python C Extension API */

#ifdef _WIN32
static CRITICAL_SECTION g_lean_mutex;
static INIT_ONCE g_lean_mutex_once = INIT_ONCE_STATIC_INIT;
static BOOL CALLBACK lean_init_mutex(PINIT_ONCE once, PVOID param, PVOID *ctx) {
  InitializeCriticalSection(&g_lean_mutex);
  return TRUE;
}
#define lean_mutex_lock() (InitOnceExecuteOnce(&g_lean_mutex_once, lean_init_mutex, NULL, NULL), \
                           EnterCriticalSection(&g_lean_mutex))
#define lean_mutex_unlock() LeaveCriticalSection(&g_lean_mutex)
#else
static pthread_mutex_t g_lean_mutex;
static pthread_once_t g_lean_mutex_once = PTHREAD_ONCE_INIT;
static void lean_init_mutex(void) {
  pthread_mutexattr_t attr;
  pthread_mutexattr_init(&attr);
  pthread_mutexattr_settype(&attr, PTHREAD_MUTEX_RECURSIVE);
  pthread_mutex_init(&g_lean_mutex, &attr);
  pthread_mutexattr_destroy(&attr);
}
#define lean_mutex_lock() (pthread_once(&g_lean_mutex_once, lean_init_mutex), \
                           pthread_mutex_lock(&g_lean_mutex))
#define lean_mutex_unlock() pthread_mutex_unlock(&g_lean_mutex)
#endif

void lean_initialize(void);
uint8_t lean_io_initializing(void);
uint8_t l_Lean_initializing(void);
lean_obj_res lean_set_initializing(uint8_t init);

static const char* g_mod_initializing = NULL;

/** Initializes Nerodia for use in a Python extension.  */
LEAN_EXPORT bool nerodia_initialize_lean(const char *mod_name) {
  // Remark: This function may be called from multiple Lean extension imports,
  // or if Lean code imports a Python module which imports Lean code, so it must
  // be idempotent and race-free in all cases.
  lean_mutex_lock();
  // TODO: Distinguish module initialization initiated by the Lean runtime from
  // initialization of the Lean runtime itself (likely requires a core change).
  if (lean_io_initializing()) {
    // Remark: Consider use of `lean_setup_args` via `Py_GetArgcArgv`.
    // However, it is not clear whether there is a good way to keep them in sync.
    lean_initialize();
    lean_init_task_manager();
    lean_io_mark_end_initialization();
  } else if (g_mod_initializing) {
    PyErr_Format(PyExc_ImportError, // TODO: Error class for Lean errors
      "Cannot initialize Lean module '%s' via Python during "
      "the initialization of '%s'. Recursive initialization is not supported.",
      mod_name, g_mod_initializing);
    lean_mutex_unlock();
    return false;
  } else if (l_Lean_initializing()) {
    PyErr_Format(PyExc_ImportError,
      "Cannot initialize Lean module '%s' via Python during "
      "Lean initialization. Recursive initialization is not supported.",
      mod_name);
    lean_mutex_unlock();
    return false;
  }
  g_mod_initializing = mod_name;
  lean_set_initializing(true);
  return true;
}

lean_obj_res lean_io_error_to_string(lean_obj_arg e);

/**
Marks the end of Nerodia initialization from Python.

`init_res` is result of the Lean module initialization.
*/
LEAN_EXPORT bool nerodia_mark_end_initialization(lean_obj_arg init_res) {
  assert(g_mod_initializing);
  bool ok = lean_io_result_is_ok(init_res);
  if (!ok) {
    lean_object* err = lean_io_result_get_error(init_res);
    lean_inc_ref(err);
    err = lean_io_error_to_string(err);
    PyErr_Format(PyExc_ImportError, // TODO: Error class for Lean errors
      "Failed to initialize Lean module '%s': %s",
      g_mod_initializing, lean_string_cstr(err));
    lean_dec_ref(err);
  }
  lean_dec_ref(init_res);
  g_mod_initializing = NULL;
  // Remark: Must hold mutex until here to avoid races on the `Lean.initializing` flag.
  lean_set_initializing(false);
  lean_mutex_unlock();
  return ok;
}

/* ## Lean API */

/* addr : @& PyObject -> Addr */
LEAN_EXPORT size_t nerodia_py_object_addr(b_lean_obj_arg self) {
  return (size_t)nerodia_to_object(self);
}

/* newRef : @& Py T -> CPyBaseIO (Py T) */
LEAN_EXPORT size_t nerodia_py_object_new_ref(b_lean_obj_arg self) {
  return (size_t)Py_NewRef(nerodia_to_object(self));
}

/* mkObjectUnsafe : @& PyEnvironment|PyThreadCtx -> CPyBaseResult α -> α */
LEAN_EXPORT lean_obj_res nerodia_mk_object(b_lean_obj_arg env_or_ctx, size_t ptr) {
  return nerodia_of_object((PyObject*)ptr, env_or_ctx);
}

/* mkArgUnsafe : @& PyThreadCtx ->  CPyArg α -> α */
LEAN_EXPORT lean_obj_res nerodia_py_thread_ctx_mk_arg(b_lean_obj_arg ctx, size_t ptr) {
  return nerodia_of_object(Py_NewRef((PyObject*)ptr), ctx);
}

/* mkArgsUnsafe : @& PyThreadCtx -> CPyArgs -> USize -> Array PyObject */
LEAN_EXPORT lean_obj_res nerodia_py_thread_ctx_mk_args(b_lean_obj_arg ctx, size_t args, size_t nargs) {
  lean_obj_res objs = lean_alloc_array(nargs, nargs);
  for (size_t i = 0; i < nargs; ++i) {
    lean_array_set_core(objs, i,
      nerodia_of_object(Py_NewRef(((PyObject**)args)[i]), ctx));
  }
  return objs;
}

/* mkNthArgUnsafe : @& PyThreadCtx -> CPyArgs -> USize -> PyObject */
LEAN_EXPORT lean_obj_res nerodia_py_thread_ctx_mk_nth_arg(b_lean_obj_arg ctx, size_t args, size_t i) {
  return nerodia_of_object(Py_NewRef(((PyObject**)args)[i]), ctx);
}

/* releaseUnsafe : CPyBaseResult -> CPyCoreIO Unit */
LEAN_EXPORT lean_obj_res nerodia_cpy_base_result_release(size_t result) {
  Py_DECREF((PyObject*)result);
  return lean_box(0);
}

/* ### Exceptions */

/* hasTypeErrorUnsafe : @& PyThreadCtx -> BaseIO Bool */
LEAN_EXPORT uint8_t nerodia_py_thread_ctx_has_type_error(b_lean_obj_arg ctx) {
  return (uint8_t)PyErr_ExceptionMatches(PyExc_TypeError);
}

/* clearError : @& PyThreadCtx -> BaseIO Unit */
LEAN_EXPORT lean_obj_res nerodia_py_thread_ctx_clear_error(b_lean_obj_arg ctx) {
  PyErr_Clear();
  return lean_box(0);
}

/* getCRaisedException : CPyIO PyBaseException */
LEAN_EXPORT size_t nerodia_get_raised_exception(void) {
  return (size_t)PyErr_GetRaisedException();
}

/* getCRaisedExceptionUnsafe : [IsPyBaseException ε] -> CPyBaseIO ε */
LEAN_EXPORT size_t nerodia_get_raised_exception_unsafe(void) {
  PyObject* e = PyErr_GetRaisedException();
  assert(e != NULL);
  return (size_t)e;
}

/* setRaisedExceptionUnsafe : @& PyBaseException -> CPyCoreIO Unit */
LEAN_EXPORT lean_obj_res nerodia_set_raised_exception(b_lean_obj_arg e) {
  PyErr_SetRaisedException((PyObject*)Py_NewRef(nerodia_to_object(e)));
  return lean_box(0);
}

/* setExceptionResultUnsafe : CPyBaseResult PyBaseException -> CPyCoreIO Unit */
LEAN_EXPORT lean_obj_res nerodia_set_exception_result(size_t e) {
  PyErr_SetRaisedException((PyObject*)e);
  return lean_box(0);
}

/* mkPyEOFError : CPyIO PyEOFError */
LEAN_EXPORT size_t nerodia_mk_py_eof_error() {
  return (size_t)PyObject_CallNoArgs(PyExc_EOFError);
}

static inline PyObject* mk_str(b_lean_obj_arg s) {
  // Lean strings include a null-terminator.
  // `FromStringAndSize` does not expect one, so use `size-1`.
  // Lean guarantees that the string is properly UTF-8 encoded.
  return PyUnicode_FromStringAndSize(
    lean_string_cstr(s), lean_string_size(s)-1);
}

static inline size_t calls(PyObject* err, b_lean_obj_arg msg) {
  PyObject* msg_obj = mk_str(msg);
  if (msg_obj == NULL) {
    return (size_t)NULL;
  }
  PyObject* ex = PyObject_CallFunctionObjArgs(
    err, msg_obj, NULL);
  Py_DECREF(msg_obj);
  return (size_t)ex;
}

/* mkPyTypeError : @& String -> CPyIO PyTypeError */
LEAN_EXPORT size_t nerodia_mk_py_type_error(b_lean_obj_arg msg) {
  return calls(PyExc_TypeError, msg);
}

/* mkPyValueError : @& String -> CPyIO PyValueError */
LEAN_EXPORT size_t nerodia_mk_py_value_error(b_lean_obj_arg msg) {
  return calls(PyExc_ValueError, msg);
}

/* mkPyRuntimeError : @& String -> CPyIO PyRuntimeError */
LEAN_EXPORT size_t nerodia_mk_py_runtime_error(b_lean_obj_arg msg) {
  return calls(PyExc_RuntimeError, msg);
}

/* mkPyOSError2 : UInt32 -> @& String -> CPyIO PyOSError */
LEAN_EXPORT size_t nerodia_mk_py_os_error2(
  uint32_t errno_l, b_lean_obj_arg strerror_l
) {
  PyObject* errno_obj = PyLong_FromUInt32(errno_l);
  if (errno_obj == NULL) {
    return (size_t)NULL;
  }
  PyObject* strerror_obj = mk_str(strerror_l);
  if (strerror_obj == NULL) {
    Py_DECREF(errno_obj);
    return (size_t)NULL;
  }
  PyObject* ex = PyObject_CallFunctionObjArgs(
    PyExc_OSError, errno_obj, strerror_obj, NULL);
  Py_DECREF(errno_obj);
  Py_DECREF(strerror_obj);
  return (size_t)ex;
}

/* mkPyOSError3 : UInt32 -> @& String -> @& System.FilePath -> CPyIO PyOSError */
LEAN_EXPORT size_t nerodia_mk_py_os_error3(
  uint32_t errno_l, b_lean_obj_arg strerror_l, b_lean_obj_arg filename
) {
  PyObject* errno_obj = PyLong_FromUInt32(errno_l);
  if (errno_obj == NULL) {
    return (size_t)NULL;
  }
  PyObject* strerror_obj = mk_str(strerror_l);
  if (strerror_obj == NULL) {
    Py_DECREF(errno_obj);
    return (size_t)NULL;
  }
  PyObject* filename_obj = mk_str(filename);
  if (filename_obj == NULL) {
    Py_DECREF(errno_obj);
    Py_DECREF(strerror_obj);
    return (size_t)NULL;
  }
  PyObject* ex = PyObject_CallFunctionObjArgs(
    PyExc_OSError, errno_obj, strerror_obj, filename_obj, NULL);
  Py_DECREF(errno_obj);
  Py_DECREF(strerror_obj);
  Py_DECREF(filename_obj);
  return (size_t)ex;
}

LEAN_NORETURN void nerodia_exception_panic(void) {
  if (PyErr_ExceptionMatches(PyExc_MemoryError)) {
    lean_internal_panic_out_of_memory();
  } else {
    PyErr_WriteUnraisable(NULL);
    lean_internal_panic_unreachable();
  }
}

/* systemError : @& String -> @& PyThreadCtx -> PySystemError */
LEAN_EXPORT lean_obj_res nerodia_py_thread_ctx_system_error(b_lean_obj_arg msg, b_lean_obj_arg ctx) {
  py_gil_ensure();
  PyObject* msg_obj = mk_str(msg);
  if (LEAN_LIKELY(msg_obj != NULL)) {
    PyObject* ex = PyObject_CallFunctionObjArgs(
      PyExc_SystemError, msg_obj, NULL);
    Py_DECREF(msg_obj);
    if (LEAN_LIKELY(ex != NULL)) {
      py_gil_release();
      return nerodia_of_object(ex, ctx);
    }
  }
  nerodia_exception_panic();
}

/* ### None */

/* none : @& PyEnvironment -> PyNone */
LEAN_EXPORT lean_obj_res nerodia_py_environment_none(b_lean_obj_arg env) {
  return nerodia_of_immortal_object(Py_None, env);
}

/* getPyNone : CPyBaseIO PyNone */
LEAN_EXPORT size_t nerodia_get_py_none() {
  return (size_t)Py_None;
}

/* isNone : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_none(b_lean_obj_arg self) {
  return nerodia_to_object(self) == Py_None;
}

/* ### Ellipsis */

/* ellipsis : @& PyEnvironment -> PyEllipsis */
LEAN_EXPORT lean_obj_res nerodia_py_environment_ellipsis(b_lean_obj_arg env) {
  return nerodia_of_immortal_object(Py_Ellipsis, env);
}

/* getPyEllipsis : CPyBaseIO PyEllipsis */
LEAN_EXPORT size_t nerodia_get_py_ellipsis() {
  return (size_t)Py_Ellipsis;
}

/* isEllipsis : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_ellipsis(b_lean_obj_arg self) {
  return nerodia_to_object(self) == Py_Ellipsis;
}

/* ### NotImplemented */

/* notImplemented : @& PyEnvironment -> PyNotImplemented */
LEAN_EXPORT lean_obj_res nerodia_py_environment_not_implemented(b_lean_obj_arg env) {
  return nerodia_of_immortal_object(Py_NotImplemented, env);
}

/* getPyNotImplemented : CPyBaseIO PyNotImplemented */
LEAN_EXPORT size_t nerodia_get_py_not_implemented() {
  return (size_t)Py_NotImplemented;
}

/* isNotImplemented : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_not_implemented(b_lean_obj_arg self) {
  return nerodia_to_object(self) == Py_NotImplemented;
}

/* ### bool */

/* false : @& PyEnvironment -> PyFalse */
LEAN_EXPORT lean_obj_res nerodia_py_environment_false(b_lean_obj_arg env) {
  return nerodia_of_immortal_object(Py_False, env);
}

/* getPyFalse : CPyBaseIO PyFalse */
LEAN_EXPORT size_t nerodia_get_py_false() {
  return (size_t)Py_False;
}

/* isFalse : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_false(b_lean_obj_arg self) {
  return nerodia_to_object(self) == Py_False;
}

/* true : @& PyEnvironment -> PyTrue */
LEAN_EXPORT lean_obj_res nerodia_py_environment_true(b_lean_obj_arg env) {
  return nerodia_of_immortal_object(Py_True, env);
}

/* getPyTrue : CPyBaseIO PyTrue */
LEAN_EXPORT size_t nerodia_get_py_true() {
  return (size_t)Py_True;
}

/* isTrue : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_true(b_lean_obj_arg self) {
  return nerodia_to_object(self) == Py_True;
}

/* isBoolInstance : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_bool_instance(b_lean_obj_arg self) {
  return PyBool_Check(nerodia_to_object(self));
}

/* ### Etc */

/* import : @& String -> CPyIO PyObject */
LEAN_EXPORT size_t nerodia_import(b_lean_obj_arg mod_name) {
  return (size_t)PyImport_ImportModule(lean_string_cstr(mod_name));
}

/* addByString : @& String -> @& PyObject -> @& Module -> CPyUnitIO */
LEAN_EXPORT uint32_t nerodia_py_module_add_by_string
  (b_lean_obj_arg name, b_lean_obj_arg val, b_lean_obj_arg mod)
{
  return PyModule_AddObjectRef(nerodia_to_object(mod),
    lean_string_cstr(name), nerodia_to_object(val));
}

/* getAttr : @& PyObject -> @& PyStr -> CPyIO PyObject */
LEAN_EXPORT size_t nerodia_py_object_get_attr(b_lean_obj_arg self, b_lean_obj_arg name) {
  return (size_t)PyObject_GetAttr(nerodia_to_object(self), nerodia_to_object(name));
}

/* getAttrByString : @& PyObject -> @& String -> CPyIO PyObject */
LEAN_EXPORT size_t nerodia_py_object_get_attr_by_string(b_lean_obj_arg self, b_lean_obj_arg name) {
  return (size_t)PyObject_GetAttrString(nerodia_to_object(self), lean_string_cstr(name));
}

/* setAttr : @& PyObject -> @& PyStr -> @& PyObject -> CPyUnitIO */
LEAN_EXPORT uint32_t nerodia_py_object_set_attr
  (b_lean_obj_arg self, b_lean_obj_arg name, b_lean_obj_arg val)
{
  return (uint32_t)PyObject_SetAttr(nerodia_to_object(self),
    nerodia_to_object(name), nerodia_to_object(val));
}

/* setAttrByString : @& PyObject -> @& String -> @& PyObject -> CPyUnitIO */
LEAN_EXPORT uint32_t nerodia_py_object_set_attr_by_string
  (b_lean_obj_arg self, b_lean_obj_arg name, b_lean_obj_arg val)
{
  return (uint32_t)PyObject_SetAttrString(nerodia_to_object(self),
    lean_string_cstr(name), nerodia_to_object(val));
}

/* lenUnsafe : @& PyObject -> CPyCoreIO ISize */
LEAN_EXPORT size_t nerodia_py_object_len(b_lean_obj_arg self) {
  return (size_t)PyObject_Size(nerodia_to_object(self));
}

/* containsUnsafe : @& PyObject -> @& PyObject -> CPyCoreIO Int32 */
LEAN_EXPORT uint32_t nerodia_py_object_contains(b_lean_obj_arg self, b_lean_obj_arg item) {
  return (uint32_t)PySequence_Contains(nerodia_to_object(self), nerodia_to_object(item));
}

/* getItem : @& PyObject -> @& PyObject -> CPyIO PyObject */
LEAN_EXPORT size_t nerodia_py_object_get_item(b_lean_obj_arg self, b_lean_obj_arg key) {
  return (size_t)PyObject_GetItem(nerodia_to_object(self), nerodia_to_object(key));
}

/* setItem : @& PyObject -> @& PyObject -> @& PyObject -> CPyUnitIO */
LEAN_EXPORT uint32_t nerodia_py_object_set_item
  (b_lean_obj_arg self, b_lean_obj_arg key, b_lean_obj_arg val)
{
  return (uint32_t)PyObject_SetItem(nerodia_to_object(self),
    nerodia_to_object(key), nerodia_to_object(val));
}

/* delItem : @& PyObject -> @& PyObject -> CPyUnitIO */
LEAN_EXPORT uint32_t nerodia_py_object_del_item(b_lean_obj_arg self, b_lean_obj_arg key) {
  return (uint32_t)PyObject_DelItem(nerodia_to_object(self), nerodia_to_object(key));
}

/* iter : @& PyObject -> CPyIO PyIterator */
LEAN_EXPORT size_t nerodia_py_object_iter(b_lean_obj_arg self) {
  return (size_t)PyObject_GetIter(nerodia_to_object(self));
}

/* aiter : @& PyObject -> CPyIO PyAsyncIterator */
LEAN_EXPORT size_t nerodia_py_object_aiter(b_lean_obj_arg self) {
  return (size_t)PyObject_GetAIter(nerodia_to_object(self));
}

/* getBufferAsByteArrayUnsafe : @& PyObject -> CPyCoreIO (Option ByteArray) */
LEAN_EXPORT lean_obj_res nerodia_py_object_get_buffer_as_byte_array(b_lean_obj_arg buf) {
  // When Nerodia supports free-threading, ensure thread-safe buffer use.
  Py_buffer view;
  PyObject *buf_obj = nerodia_to_object(buf);
  if (PyObject_GetBuffer(buf_obj, &view, PyBUF_SIMPLE) < 0) {
    return lean_box(0); // Option.none
  }
  lean_object* ba = lean_alloc_sarray(1, view.len, view.len);
  memcpy(lean_sarray_cptr(ba), view.buf, view.len);
  PyBuffer_Release(&view);
  lean_object* opt = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(opt, 0, ba); // Option.some
  return opt;
}

/* call : @& PyObject -> @& PyTuple -> @& PyDict -> CPyIO PyObject */
LEAN_EXPORT size_t nerodia_py_object_call
  (b_lean_obj_arg self, b_lean_obj_arg args, b_lean_obj_arg kwargs)
{
  return (size_t)PyObject_Call(nerodia_to_object(self),
    nerodia_to_object(args), nerodia_to_object(kwargs));
}

/* call0 : @& PyObject -> CPyIO PyObject */
LEAN_EXPORT size_t nerodia_py_object_call0(b_lean_obj_arg self) {
  return (size_t)PyObject_CallNoArgs(nerodia_to_object(self));
}

/* call1 : @& PyObject -> @& PyObject -> CPyIO PyObject */
LEAN_EXPORT size_t nerodia_py_object_call1(b_lean_obj_arg self, b_lean_obj_arg arg) {
  return (size_t)PyObject_CallFunctionObjArgs(
    nerodia_to_object(self), nerodia_to_object(arg), NULL);
}

/* ### Types */

/** getType : @& PyObject -> CPyBaseIO PyType  */
LEAN_EXPORT size_t nerodia_py_object_get_type(b_lean_obj_arg self) {
  return (size_t)Py_NewRef((PyObject*)Py_TYPE(nerodia_to_object(self)));
}

/* isTypeInstance : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_type_instance(b_lean_obj_arg self) {
  return PyType_Check(nerodia_to_object(self));
}

/* isBaseExceptionInstance : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_base_exception_instance(b_lean_obj_arg self) {
  return PyExceptionInstance_Check(nerodia_to_object(self));
}

/* isStrInstance : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_str_instance(b_lean_obj_arg self) {
  return PyUnicode_Check(nerodia_to_object(self));
}

/* isBytesInstance : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_bytes_instance(b_lean_obj_arg self) {
  return PyBytes_Check(nerodia_to_object(self));
}

/* isByteArrayInstance : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_byte_array_instance(b_lean_obj_arg self) {
  PyObject* o = nerodia_to_object(self);
  if (PyByteArray_CheckExact(o)) {
    return true;
  }
  // `PyByteArray_Check` walks the type's MRO, which requires the GIL.
  py_gil_ensure();
  uint8_t r = PyByteArray_Check(o);
  py_gil_release();
  return r;
}

/* isTupleInstance : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_tuple_instance(b_lean_obj_arg self) {
  return PyTuple_Check(nerodia_to_object(self));
}

/* isListInstance : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_list_instance(b_lean_obj_arg self) {
  return PyList_Check(nerodia_to_object(self));
}

/* isDictInstance : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_dict_instance(b_lean_obj_arg self) {
  return PyDict_Check(nerodia_to_object(self));
}

/* isIntInstance : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_int_instance(b_lean_obj_arg self) {
  return PyLong_Check(nerodia_to_object(self));
}

/* isFloatInstance : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_float_instance(b_lean_obj_arg self) {
  PyObject* o = nerodia_to_object(self);
  if (PyFloat_CheckExact(o)) {
    return true;
  }
  // `PyFloat_Check` walks the type's MRO, which requires the GIL.
  py_gil_ensure();
  uint8_t r = PyFloat_Check(o);
  py_gil_release();
  return r;
}

/* isModuleInstance : @& PyObject -> Bool */
LEAN_EXPORT uint8_t nerodia_py_object_is_module_instance(b_lean_obj_arg self) {
  // `PyModule_Check` walks the type's MRO, which requires the GIL.
  py_gil_ensure();
  uint8_t r = PyModule_Check(nerodia_to_object(self));
  py_gil_release();
  return r;
}

/* ### Types */

/** getQualName : @& PyType -> CPyIO PyStr */
LEAN_EXPORT size_t nerodia_py_type_get_qual_name(b_lean_obj_arg self) {
  return (size_t)PyType_GetQualName(nerodia_to_type_object(self));
}

/** ### Strings */

/* mkPyStr : @& String -> CPyIO PyStr */
LEAN_EXPORT size_t nerodia_mk_py_str(b_lean_obj_arg s) {
  return (size_t)mk_str(s);
}

/* str : @& PyObject -> CPyIO PyStr */
LEAN_EXPORT size_t nerodia_py_object_str(b_lean_obj_arg o) {
  return (size_t)PyObject_Str(nerodia_to_object(o));
}

/* repr : @& PyObject -> CPyIO PyStr */
LEAN_EXPORT size_t nerodia_py_object_repr(b_lean_obj_arg o) {
  return (size_t)PyObject_Repr(nerodia_to_object(o));
}

/* toString : @& PyStr -> String */
LEAN_EXPORT lean_obj_res nerodia_py_str_to_string(b_lean_obj_arg self) {
  py_gil_ensure();
  Py_ssize_t size;
  PyObject * o = nerodia_to_object(self);
  const char * cs = PyUnicode_AsUTF8AndSize(o, &size);
  if (LEAN_LIKELY(cs != NULL)) {
    py_gil_release();
    // Both Lean and `AsUTF8AndSize` have a null terminator,
    // but neither include it in `size`
    return lean_mk_string_from_bytes_unchecked(cs, size);
  } else if (PyErr_ExceptionMatches(PyExc_UnicodeEncodeError)) {
    PyErr_Clear();
    PyObject* b = PyUnicode_AsEncodedString(o, "utf-8", "surrogatepass");
    if (LEAN_LIKELY(b != NULL)) {
      lean_obj_res r = lean_mk_string_from_bytes(
        PyBytes_AsString(b), PyBytes_Size(b));
      Py_DECREF(b);
      py_gil_release();
      return r;
    }
  }
  // It should be impossible for the encode to fail
  // except in the case of memory errors
  nerodia_exception_panic();
}

/* encode : @& PyStr -> @& String -> @& String -> CPyIO PyBytes */
LEAN_EXPORT size_t nerodia_py_str_encode(
  b_lean_obj_arg self, b_lean_obj_arg encoding, b_lean_obj_arg errors
) {
  return (size_t)PyUnicode_AsEncodedString(nerodia_to_object(self),
    lean_string_cstr(encoding), lean_string_cstr(errors));
}

/* utf8Encode : @& PyStr -> CPyIO PyBytes */
LEAN_EXPORT size_t nerodia_py_str_encode_utf8(b_lean_obj_arg o) {
  return (size_t)PyUnicode_AsUTF8String(nerodia_to_object(o));
}

/* decode : @& ByteArray -> @& String -> @& String -> CPyIO PyStr */
LEAN_EXPORT size_t nerodia_decode(
  b_lean_obj_arg bytes, b_lean_obj_arg encoding, b_lean_obj_arg errors
) {
  return (size_t)PyUnicode_Decode(
    (const char *)lean_sarray_cptr(bytes), lean_sarray_size(bytes),
    lean_string_cstr(encoding), lean_string_cstr(errors));
}

/* decode : @& PyObject -> @& String -> @& String -> CPyIO PyStr */
LEAN_EXPORT size_t nerodia_py_str_decode(
  b_lean_obj_arg self, b_lean_obj_arg encoding, b_lean_obj_arg errors
) {
  return (size_t)PyUnicode_FromEncodedObject(nerodia_to_object(self),
    lean_string_cstr(encoding), lean_string_cstr(errors));
}

/** ### Bytes */

/* bytes : @& PyObject -> CPyIO PyBytes */
LEAN_EXPORT size_t nerodia_py_object_bytes(b_lean_obj_arg o) {
  return (size_t)PyObject_Bytes(nerodia_to_object(o));
}

/* mkPyBytes : @& ByteArray -> CPyIO PyBytes */
LEAN_EXPORT size_t nerodia_mk_py_bytes(b_lean_obj_arg self) {
  return (size_t)PyBytes_FromStringAndSize(
    (const char *)lean_sarray_cptr(self), lean_sarray_size(self));
}

/* usize : @& PyBytes -> USize */
LEAN_EXPORT size_t nerodia_py_bytes_usize(b_lean_obj_arg self) {
  // Note: Context not needed as operations are immutable pointer accesses
  PyObject* o = nerodia_to_object(self);
  // `self` must be a proper Python bytes object to avoid raising an error.
  assert(PyBytes_Check(o));
  return PyBytes_Size(o);
}

/* uget : (self : @& PyBytes) -> (i : USize) -> i.toNat < self.size -> UInt8 */
LEAN_EXPORT uint8_t nerodia_py_bytes_uget(b_lean_obj_arg self, size_t i) {
  // Note: Context not needed as operations are immutable pointer accesses.
  PyObject* o = nerodia_to_object(self);
  // `self` must be a proper Python bytes object to avoid raising an error.
  assert(PyBytes_Check(o));
  assert(i < (size_t)PyBytes_Size(o));
  return (uint8_t)PyBytes_AsString(o)[i];
}

/* toByteArray : @& PyBytes -> ByteArray */
LEAN_EXPORT lean_obj_res nerodia_py_bytes_to_byte_array(b_lean_obj_arg self) {
  // Note: Context not needed as operations are immutable pointer accesses.
  PyObject* o = nerodia_to_object(self);
  // `self` must be a proper Python bytes object to avoid raising an error.
  assert(PyBytes_Check(o));
  Py_ssize_t sz = PyBytes_Size(o);
  lean_object* r = lean_alloc_sarray(1, sz, sz);
  memcpy(lean_sarray_cptr(r), PyBytes_AsString(o), sz);
  return r;
}

/* decode : @& PyBytes -> @& String -> @& String -> CPyIO PyStr */
LEAN_EXPORT size_t nerodia_py_bytes_decode(
  b_lean_obj_arg self, b_lean_obj_arg encoding, b_lean_obj_arg errors
) {
  PyObject* o = nerodia_to_object(self);
  // `self` must be a proper Python bytes object to avoid raising an error.
  assert(PyBytes_Check(o));
  return (size_t)PyUnicode_Decode(PyBytes_AsString(o), PyBytes_Size(o),
    lean_string_cstr(encoding), lean_string_cstr(errors));
}

/** ### Byte Arrays */

/* mkPyByteArray : @& ByteArray -> CPyIO PyByteArray */
LEAN_EXPORT size_t nerodia_mk_py_byte_array(b_lean_obj_arg self) {
  return (size_t)PyByteArray_FromStringAndSize(
    (const char *)lean_sarray_cptr(self), lean_sarray_size(self));
}

/* getByteArrayCore : @& PyByteArray -> CPyCoreIO ByteArray */
LEAN_EXPORT lean_obj_res nerodia_py_byte_array_get_byte_array(b_lean_obj_arg self) {
  // When Nerodia supports free-threading, ensure thread-safe bytearray use.
  PyObject* o = nerodia_to_object(self);
  // `self` must be a proper Python bytearray object to avoid raising an error.
  assert(PyByteArray_Check(o));
  // The bytearray must not be mutated between here and the end of the copy.
  Py_ssize_t sz = PyByteArray_Size(o);
  lean_object* r = lean_alloc_sarray(1, sz, sz);
  memcpy(lean_sarray_cptr(r), PyByteArray_AsString(o), sz);
  return r;
}

/* getUSizeCore : @& PyByteArray -> CPyCoreIO USize */
LEAN_EXPORT size_t nerodia_py_byte_array_get_usize(b_lean_obj_arg self) {
  PyObject* o = nerodia_to_object(self);
  // `self` must be a proper Python bytearray object to avoid raising an error.
  assert(PyByteArray_Check(o));
  return (size_t)PyByteArray_Size(o);
}

/* concat : @& PyByteArray -> @& PyByteArray -> CPyIO PyByteArray */
LEAN_EXPORT size_t nerodia_py_byte_array_concat(b_lean_obj_arg self, b_lean_obj_arg other) {
  return (size_t)PyByteArray_Concat(nerodia_to_object(self), nerodia_to_object(other));
}

/* decode : @& PyByteArray -> @& String -> @& String -> CPyIO PyStr */
LEAN_EXPORT size_t nerodia_py_byte_array_decode(
  b_lean_obj_arg self, b_lean_obj_arg encoding, b_lean_obj_arg errors
) {
  PyObject* o = nerodia_to_object(self);
  // `self` must be a proper Python bytearray object to avoid raising an error.
  assert(PyByteArray_Check(o));
  // The bytearray must not be resized while it is decoded, so its buffer is
  // exported for the duration. The slots of `bytearray` itself are used so
  // that a subclass cannot redirect the export.
  getbufferproc get_buffer =
    (getbufferproc)PyType_GetSlot(&PyByteArray_Type, Py_bf_getbuffer);
  releasebufferproc release_buffer =
    (releasebufferproc)PyType_GetSlot(&PyByteArray_Type, Py_bf_releasebuffer);
  Py_buffer view;
  if (get_buffer(o, &view, PyBUF_SIMPLE) < 0) { return (size_t)NULL; }
  PyObject* r = PyUnicode_Decode((const char *)view.buf, view.len,
    lean_string_cstr(encoding), lean_string_cstr(errors));
  // `PyBuffer_Release` is not used as it dispatches on the type of `self`.
  release_buffer(o, &view);
  Py_CLEAR(view.obj);
  return (size_t)r;
}

/* checkBuffer : @& PyObject -> CPyCoreIO Bool */
LEAN_EXPORT uint8_t nerodia_py_object_check_buffer(b_lean_obj_arg o) {
  return PyObject_CheckBuffer(nerodia_to_object(o));
}

/** ### Iterators */

/* checkIterator : @& PyObject -> CPyCoreIO Bool */
LEAN_EXPORT uint8_t nerodia_py_object_check_iterator(b_lean_obj_arg o) {
  return PyIter_Check(nerodia_to_object(o));
}

/* checkAsyncIterator : @& PyObject -> CPyCoreIO Bool */
LEAN_EXPORT uint8_t nerodia_py_object_check_async_iterator(b_lean_obj_arg o) {
  return PyAIter_Check(nerodia_to_object(o));
}

/* nextUnsafe? : @& PyIterator -> CPyCoreIO (Option (Option PyObject)) */
LEAN_EXPORT lean_obj_res nerodia_py_iterator_next(b_lean_obj_arg self) {
  PyObject* item;
  int r = PyIter_NextItem(nerodia_to_object(self), &item);
  if (r < 0) {
    return lean_box(0); // Option.none
  }
  lean_object* item_opt = lean_box(0); // Option.none
  if (r > 0) {
    item_opt = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(item_opt, 0, nerodia_of_object(item, self)); // Option.some
  }
  lean_object* opt = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(opt, 0, item_opt); // Option.some
  return opt;
}

/** ### Tuples */

/* mkPyTuple : @& Array PyObject -> CPyIO PyTuple */
LEAN_EXPORT size_t nerodia_mk_py_tuple(b_lean_obj_arg xs) {
  size_t size = lean_array_size(xs);
  PyObject* tup = PyTuple_New((Py_ssize_t)size);
  if (!tup) { return (size_t)NULL; }
  lean_object** cptr = lean_array_cptr(xs);
  for (size_t i = 0; i < size; ++i) {
    // `PyTuple_SetItem` steals the new reference and cannot fail on a fresh tuple.
    PyTuple_SetItem(tup, (Py_ssize_t)i, Py_NewRef(nerodia_to_object(cptr[i])));
  }
  return (size_t)tup;
}

/* toArray : @& PyTuple -> Array PyObject */
LEAN_EXPORT lean_obj_res nerodia_py_tuple_to_array(b_lean_obj_arg self) {
  PyObject* tup = nerodia_to_object(self);
  // `self` must be a proper Python tuple object to avoid raising an error.
  assert(PyTuple_Check(tup));
  size_t size = (size_t)PyTuple_Size(tup);
  lean_object* arr = lean_alloc_array(size, size);
  lean_object** cptr = lean_array_cptr(arr);
  // RC increments require the GIL (on non-free-threaded builds)
  py_gil_ensure();
  for (size_t i = 0; i < size; ++i) {
    cptr[i] = nerodia_of_object(Py_NewRef(PyTuple_GetItem(tup, (Py_ssize_t)i)), self);
  }
  py_gil_release();
  return arr;
}

/* usize : @& PyTuple -> USize */
LEAN_EXPORT size_t nerodia_py_tuple_usize(b_lean_obj_arg self) {
  // Note: Context not needed as operations are immutable pointer accesses.
  PyObject* tup = nerodia_to_object(self);
  // `self` must be a proper Python tuple object to avoid raising an error.
  assert(PyTuple_Check(tup));
  return (size_t)PyTuple_Size(tup);
}

/* uget : (self : @& PyTuple) -> (i : USize) -> i.toNat < self.size -> PyObject */
LEAN_EXPORT lean_obj_res nerodia_py_tuple_uget(b_lean_obj_arg self, size_t i) {
  PyObject* tup = nerodia_to_object(self);
  // `self` must be a proper Python tuple object to avoid raising an error.
  assert(PyTuple_Check(tup));
  // `i` must be in bounds to avoid raising an error.
  assert(i < (size_t)PyTuple_Size(tup));
  // RC increments require the GIL (on non-free-threaded builds)
  py_gil_ensure();
  PyObject* item = Py_NewRef(PyTuple_GetItem(tup, (Py_ssize_t)i));
  py_gil_release();
  return nerodia_of_object(item, self);
}

/** ### Lists */

/* newUnsafe : USize -> CPyIO PyList */
LEAN_EXPORT size_t nerodia_py_list_new(size_t size) {
  return (size_t)PyList_New((Py_ssize_t)size);
}

/* mkPyList : @& Array PyObject -> CPyIO PyList */
LEAN_EXPORT size_t nerodia_mk_py_list(b_lean_obj_arg xs) {
  size_t size = lean_array_size(xs);
  PyObject* list = PyList_New((Py_ssize_t)size);
  if (!list) { return (size_t)NULL; }
  lean_object** cptr = lean_array_cptr(xs);
  for (size_t i = 0; i < size; ++i) {
    // `PyList_SetItem` steals the new reference and cannot fail on a fresh list.
    PyList_SetItem(list, (Py_ssize_t)i, Py_NewRef(nerodia_to_object(cptr[i])));
  }
  return (size_t)list;
}

/* getArrayCore : @& PyList -> CPyCoreIO (Array PyObject) */
LEAN_EXPORT lean_obj_res nerodia_py_list_get_array(b_lean_obj_arg self) {
  // When Nerodia supports free-threading, ensure thread-safe list use.
  PyObject* list = nerodia_to_object(self);
  // `self` must be a proper Python list object to avoid raising an error.
  assert(PyList_Check(list));
  // The list must not be mutated between here and the end of the loop.
  size_t size = (size_t)PyList_Size(list);
  lean_object* arr = lean_alloc_array(size, size);
  lean_object** cptr = lean_array_cptr(arr);
  for (size_t i = 0; i < size; ++i) {
    cptr[i] = nerodia_of_object(Py_NewRef(PyList_GetItem(list, (Py_ssize_t)i)), self);
  }
  return arr;
}

/* getUSizeCore : @& PyList -> CPyCoreIO USize */
LEAN_EXPORT size_t nerodia_py_list_get_usize(b_lean_obj_arg self) {
  PyObject* list = nerodia_to_object(self);
  // `self` must be a proper Python list object to avoid raising an error.
  assert(PyList_Check(list));
  return (size_t)PyList_Size(list);
}

/* getListItem : @& PyList -> USize -> CPyIO PyObject */
LEAN_EXPORT size_t nerodia_py_list_get_item(b_lean_obj_arg self, size_t i) {
  return (size_t)PyList_GetItemRef(nerodia_to_object(self), (Py_ssize_t)i);
}

/* setListItemUnsafe : CPyArg list -> USize -> CPyBaseResult PyObject -> CPyUnitIO */
LEAN_EXPORT uint32_t nerodia_py_list_set_item_unsafe(size_t self, size_t i, size_t item) {
  return (uint32_t)PyList_SetItem((PyObject*)self, (Py_ssize_t)i, (PyObject*)item);
}

/* setListItem : @& PyList -> USize -> @& PyObject -> CPyUnitIO */
LEAN_EXPORT uint32_t nerodia_py_list_set_item
  (b_lean_obj_arg self, size_t i, b_lean_obj_arg item)
{
  // `PyList_SetItem` steals the new reference, even on failure.
  return (uint32_t)PyList_SetItem(nerodia_to_object(self),
    (Py_ssize_t)i, Py_NewRef(nerodia_to_object(item)));
}

/* append : @& PyList -> @& PyObject -> CPyUnitIO */
LEAN_EXPORT uint32_t nerodia_py_list_append(b_lean_obj_arg self, b_lean_obj_arg item) {
  return (uint32_t)PyList_Append(nerodia_to_object(self), nerodia_to_object(item));
}

/* insert : @& PyList -> ISize -> @& PyObject -> CPyUnitIO */
LEAN_EXPORT uint32_t nerodia_py_list_insert
  (b_lean_obj_arg self, size_t i, b_lean_obj_arg item)
{
  return (uint32_t)PyList_Insert(nerodia_to_object(self),
    (Py_ssize_t)i, nerodia_to_object(item));
}

/* sort : @& PyList -> CPyUnitIO */
LEAN_EXPORT uint32_t nerodia_py_list_sort(b_lean_obj_arg self) {
  return (uint32_t)PyList_Sort(nerodia_to_object(self));
}

/* reverse : @& PyList -> CPyUnitIO */
LEAN_EXPORT uint32_t nerodia_py_list_reverse(b_lean_obj_arg self) {
  return (uint32_t)PyList_Reverse(nerodia_to_object(self));
}

/** ### Dictionaries */

/* new : CPyIO PyDict */
LEAN_EXPORT size_t nerodia_py_dict_new(void) {
  return (size_t)PyDict_New();
}

/* getKeys : @& PyDict -> CPyIO PyList */
LEAN_EXPORT size_t nerodia_py_dict_get_keys(b_lean_obj_arg self) {
  return (size_t)PyDict_Keys(nerodia_to_object(self));
}

/* getValues : @& PyDict -> CPyIO PyList */
LEAN_EXPORT size_t nerodia_py_dict_get_values(b_lean_obj_arg self) {
  return (size_t)PyDict_Values(nerodia_to_object(self));
}

/* getItems : @& PyDict -> CPyIO PyList */
LEAN_EXPORT size_t nerodia_py_dict_get_items(b_lean_obj_arg self) {
  return (size_t)PyDict_Items(nerodia_to_object(self));
}

/* getUSizeCore : @& PyDict -> CPyCoreIO USize */
LEAN_EXPORT size_t nerodia_py_dict_get_usize(b_lean_obj_arg self) {
  PyObject* dict = nerodia_to_object(self);
  // `self` must be a proper Python dictionary object to avoid raising an error.
  assert(PyDict_Check(dict));
  return (size_t)PyDict_Size(dict);
}

/* getDictItemUnsafe? : @& PyDict -> @& PyObject -> CPyCoreIO (Option (Option PyObject)) */
LEAN_EXPORT lean_obj_res nerodia_py_dict_get_item(b_lean_obj_arg self, b_lean_obj_arg key) {
  PyObject* val;
  int r = PyDict_GetItemRef(nerodia_to_object(self), nerodia_to_object(key), &val);
  if (r < 0) {
    return lean_box(0); // Option.none
  }
  lean_object* val_opt = lean_box(0); // Option.none
  if (r > 0) {
    val_opt = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(val_opt, 0, nerodia_of_object(val, self)); // Option.some
  }
  lean_object* opt = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(opt, 0, val_opt); // Option.some
  return opt;
}

/* setDictItem : @& PyDict -> @& PyObject -> @& PyObject -> CPyUnitIO */
LEAN_EXPORT uint32_t nerodia_py_dict_set_item
  (b_lean_obj_arg self, b_lean_obj_arg key, b_lean_obj_arg val)
{
  return (uint32_t)PyDict_SetItem(nerodia_to_object(self),
    nerodia_to_object(key), nerodia_to_object(val));
}

/* delDictItem : @& PyDict -> @& PyObject -> CPyUnitIO */
LEAN_EXPORT uint32_t nerodia_py_dict_del_item(b_lean_obj_arg self, b_lean_obj_arg key) {
  return (uint32_t)PyDict_DelItem(nerodia_to_object(self), nerodia_to_object(key));
}

/* clearCore : @& PyDict -> CPyCoreIO Unit */
LEAN_EXPORT lean_obj_res nerodia_py_dict_clear(b_lean_obj_arg self) {
  PyDict_Clear(nerodia_to_object(self));
  return lean_box(0);
}

/** ### Integers */

/* int : @& PyObject -> CPyIO PyInt */
LEAN_EXPORT size_t nerodia_py_object_int(b_lean_obj_arg o) {
  return (size_t)PyNumber_Long(nerodia_to_object(o));
}

/* index : @& PyObject -> CPyIO PyInt */
LEAN_EXPORT size_t nerodia_py_object_index(b_lean_obj_arg o) {
  return (size_t)PyNumber_Index(nerodia_to_object(o));
}

/* mkPyIntLE : @& ByteArray -> CPyIO PyInt */
LEAN_EXPORT size_t nerodia_mk_py_int_le(b_lean_obj_arg bs) {
  return (size_t)PyLong_FromNativeBytes(
      (const char *)lean_sarray_cptr(bs),
      lean_sarray_size(bs), Py_ASNATIVEBYTES_LITTLE_ENDIAN);
}

size_t nerodia_mk_big_py_int(lean_obj_arg n);

/* mkPyInt : Int -> CPyIO PyInt */
LEAN_EXPORT size_t nerodia_mk_py_int(b_lean_obj_arg n) {
  if (lean_is_scalar(n)) {
    return (size_t)PyLong_FromInt64(lean_scalar_to_int64(n));
  } else {
    lean_inc_ref(n);
    return nerodia_mk_big_py_int(n);
  }
}

/* mkPyNat : Nat -> CPyIO PyInt */
LEAN_EXPORT size_t nerodia_mk_py_nat(b_lean_obj_arg n) {
  if (lean_is_scalar(n)) {
    return (size_t)PyLong_FromSize_t(lean_unbox(n));
  } else {
    lean_inc_ref(n);
    return nerodia_mk_big_py_int(n);
  }
}

/* mkPyISize : ISize -> CPyIO PyInt */
LEAN_EXPORT size_t nerodia_mk_py_isize(size_t n) {
  return (size_t)PyLong_FromSsize_t((Py_ssize_t)n);
}

/* mkPyUSize : USize -> CPyIO PyInt */
LEAN_EXPORT size_t nerodia_mk_py_usize(size_t n) {
  return (size_t)PyLong_FromSize_t(n);
}

/* mkPyInt64 : Int64 -> CPyIO PyInt */
LEAN_EXPORT size_t nerodia_mk_py_int64(uint64_t n) {
  return (size_t)PyLong_FromInt64((int64_t)n);
}

/* mkPyUInt64 : UInt64 -> CPyIO PyInt */
LEAN_EXPORT size_t nerodia_mk_py_uint64(uint64_t n) {
  return (size_t)PyLong_FromUInt64(n);
}

/* mkPyInt32 : Int32 -> CPyIO PyInt */
LEAN_EXPORT size_t nerodia_mk_py_int32(uint32_t n) {
  return (size_t)PyLong_FromInt32((int32_t)n);
}

/* mkPyUInt32 : UInt32 -> CPyIO PyInt */
LEAN_EXPORT size_t nerodia_mk_py_uint32(uint32_t n) {
  return (size_t)PyLong_FromUInt32(n);
}

static inline lean_obj_res py_int_to_byte_array(b_lean_obj_arg self, int flags) {
  // Note: `PyLong_AsNativeBytes` is only called with arguments that cannot
  // error, and a Python `int` is immutable, so we do not need a context here.
  PyObject *v = nerodia_to_object(self);
  assert(PyLong_Check(v));
  Py_ssize_t n_bytes = PyLong_AsNativeBytes(v, NULL, 0, flags);
  assert(n_bytes != -1);
  lean_object* r = lean_alloc_sarray(1, n_bytes, n_bytes);
  n_bytes = PyLong_AsNativeBytes(v, lean_sarray_cptr(r), n_bytes, flags);
  assert(n_bytes != -1);
  return r;
}

/* toByteArrayLE : @& PyInt -> ByteArray */
LEAN_EXPORT lean_obj_res nerodia_py_int_to_byte_array_le(b_lean_obj_arg self) {
  return py_int_to_byte_array(self, Py_ASNATIVEBYTES_LITTLE_ENDIAN);
}

/* toByteArrayBE : @& PyInt -> ByteArray */
LEAN_EXPORT lean_obj_res nerodia_py_int_to_byte_array_be(b_lean_obj_arg self) {
  return py_int_to_byte_array(self, Py_ASNATIVEBYTES_BIG_ENDIAN);
}

/** ### Floats */

/* float : @& PyObject -> CPyIO PyFloat */
LEAN_EXPORT size_t nerodia_py_object_float(b_lean_obj_arg o) {
  return (size_t)PyNumber_Float(nerodia_to_object(o));
}

/* mkPyFloat : Float -> CPyIO PyFloat */
LEAN_EXPORT size_t nerodia_mk_py_float(double x) {
  return (size_t)PyFloat_FromDouble(x);
}

/* toFloat : @& PyFloat -> Float */
LEAN_EXPORT double nerodia_py_float_to_float(b_lean_obj_arg self) {
  // `self` must be a proper Python float object to avoid raising an error.
  PyObject* o = nerodia_to_object(self);
  if (PyFloat_CheckExact(o)) {
    // Note: Context not needed as operations are immutable pointer accesses.
    return PyFloat_AsDouble(o);
  }
  // `PyFloat_AsDouble` calls `PyFloat_Check`,
  // which requires the GIL because it walks its type's MRO.
  // Outside the Limited API, `PyFloat_AS_DOUBLE` would avoid this.
  py_gil_ensure();
  double r = PyFloat_AsDouble(o);
  py_gil_release();
  return r;
}
