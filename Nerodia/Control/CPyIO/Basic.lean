/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.CPtr
public import Nerodia.Data.CPyArg
public import Nerodia.Data.IsPy
public import Nerodia.Data.PyEq
public import Nerodia.Control.PyIO.Basic
public import Nerodia.Data.PyBaseException.Subtypes
public import Nerodia.Control.MonadRaise

/-! # Low-level Python Monads -/

namespace Nerodia.Internal

/-! ## CPyEResult -/

/--
The result of a Python C API function returning a Python object.

Implementation-wise, this is either {lean}`null` or a raw strong reference
to a Python object. {lean}`null` indicates an exception of type {lean}`ε`
has been raised.

**Not memory safe.** The result's lifetime must be manually managed.
It is not managed by Lean. Nerodia handles this within its API, and users
are not expected to manage {name}`CPyEResult` objects manually.
-/
public structure CPyEResult (ε : Type) (α : Type) where
  /--
  Constructs a result from a raw Python object pointer
  (or {lean}`null`), with both sharing the strong reference.

  **Safety**
  * **Correctness:** Users should ensure that an exception of type
  {lean}`ε` is set if {lean}`null`.
  * **Memory:** Users must ensure the pointer is a strong reference
  and manually manage the reference's lifetime.
  -/
  private ofNullableCPtrUnsafe ::
    /--
    Returns the result's raw Python object pointer (or {lean}`null`).

    **Safety**
    * **Correctness:** Users must ensure that the set exception is eventually
    handled if {lean}`null`.
    * **Memory:** Users must manually manage the reference's lifetime.
    -/
    toNullableCPtrUnsafe : NullableCPtr α
    isPyObject_of_not_isNull (h : ¬ toNullableCPtrUnsafe.IsNull) : IsPyObject α := by
      infer_instance
    nonempty_of_isNull (h : toNullableCPtrUnsafe.IsNull) : Nonempty ε := by
      infer_instance
    [isPyBaseException : IsPyBaseException ε]
    deriving DecidableEq

namespace CPyEResult

/--
Constructs a {name}`CPyEResult` from a raw Python object pointer,
with both sharing the strong reference.

**Memory Safety:** Users must ensure the pointer is a strong reference
and manually manage the reference's lifetime.
-/
@[inline] def ofCPtrUnsafe
  [IsPyBaseException ε] [IsPyObject α] (cptr : CPtr α)
: CPyEResult ε α :=
  .ofNullableCPtrUnsafe cptr.toNullableCPtr
    (nonempty_of_isNull := cptr.not_isNull.elim)

public instance [IsPyBaseException ε] [IsPyObject α] [Nonempty α]
  : Nonempty (CPyEResult ε α) := ⟨ofCPtrUnsafe Classical.ofNonempty⟩

public abbrev IsFailure (self : CPyEResult ε α) : Prop :=
  self.toNullableCPtrUnsafe.IsNull

/--
Constructs a {lean}`CPyEResult` indicating failure.

**Safety:** Users should ensure that an exception of type {lean}`ε` is set.
-/
@[inline] public def failureUnsafe [IsPyBaseException ε] [Nonempty ε]
  : CPyEResult ε α := .ofNullableCPtrUnsafe null (by simp)

public instance [IsPyBaseException ε] [Nonempty ε]
  : Inhabited (CPyEResult ε α) := ⟨failureUnsafe⟩

/--
Casts a {name}`CPyEResult` to a result of a different type,
sharing the single strong reference between them.

**Safety:**
- Users must ensure the referenced object can cast to type {lean}`U`.
- **Memory:** Users must manually manage the reference's lifetime.
-/
@[inline] public def castUnsafe
  (self : CPyEResult ε (Py T))
  (h : NonemptyPy T → NonemptyPy U := by intros; infer_instance)
: CPyEResult ε (Py U) :=
  have : IsPyBaseException ε := self.isPyBaseException
  let cptr := .ofNullableAddrUnsafe self.toNullableCPtrUnsafe.nullableAddr fun h' =>
    h (self.toNullableCPtrUnsafe.nonempty_of_not_isNull h')
  .ofNullableCPtrUnsafe cptr (nonempty_of_isNull := self.nonempty_of_isNull)

/--
Promotes a {name}`CPyEResult` returning a typed Python object to one returning
its supertype, sharing the single strong reference between them.

**Memory Safety:** Users must manually manage the reference's lifetime.
-/
@[inline] def promote
  [Promotable U T] (self : CPyEResult ε (Py T))
: CPyEResult ε (Py U) :=
  self.castUnsafe fun h => ⟨Classical.choice h |>.promote⟩

/--
Promotes a {name}`CPyEResult` raising a typed Python object to one raising
its supertype, sharing the single strong reference between them.

**Memory Safety:** Users must manually manage the reference's lifetime.
-/
@[inline] def promoteError
  [Promotable baseException U] [Promotable U T] (self : CPyEResult (Py T) α)
: CPyEResult (Py U) α :=
  .ofNullableCPtrUnsafe self.toNullableCPtrUnsafe self.isPyObject_of_not_isNull fun h =>
    ⟨Classical.choice (self.nonempty_of_isNull h) |>.promote⟩

/--
Casts a {name}`CPyEResult` returning anything to one returning
a {lean}`PyObject`, sharing the single strong reference between them.

**Memory Safety:** Users must manually manage the reference's lifetime.
-/
@[inline] def normalize (self : CPyEResult ε α) : CPyEResult ε PyObject :=
  have : IsPyBaseException ε := self.isPyBaseException
  let cptr := .ofNullableAddrUnsafe self.toNullableCPtrUnsafe.nullableAddr
  .ofNullableCPtrUnsafe cptr (nonempty_of_isNull := self.nonempty_of_isNull)

end CPyEResult

/-! ## CPyBaseResult -/

/--
A raw strong reference to a Python object.

**Not memory safe.** The reference's lifetime must be manually managed.
It is not managed by Lean. Nerodia handles this within its API, and users are
not expected to manage {name}`CPyBaseResult` objects manually.
-/
public abbrev CPyBaseResult (α : Type) := CPyEResult PyNever α

namespace CPyBaseResult

theorem not_isNull (self : CPyBaseResult α) : ¬ self.toNullableCPtrUnsafe.IsNull :=
  fun h => (self.nonempty_of_isNull h).elim PyNever.elim

public theorem isPyObject (self : CPyBaseResult α) : IsPyObject α :=
  self.isPyObject_of_not_isNull self.not_isNull

public theorem nonempty (self : CPyBaseResult α) : Nonempty α :=
  self.toNullableCPtrUnsafe.nonempty_of_not_isNull self.not_isNull

/--
Converts the {name}`CPyBaseResult` to a raw Python object pointer,
with both sharing the strong reference.

**Memory Safety:** Users must manually manage the reference's lifetime.
-/
@[inline] public def toCPtrUnsafe (self : CPyBaseResult α) : CPtr α :=
  .ofNullableCPtr self.toNullableCPtrUnsafe self.not_isNull

/--
Constructs a {name}`CPyArg` from a {name}`CPyBaseResult`,
sharing the single strong reference between them.

**Memory Safety:** Users must manually manage the reference's lifetime.
-/
@[inline] public def toCPyArgUnsafe (self : CPyBaseResult (Py T)) : CPyArg T :=
  .ofCPtrUnsafe self.toCPtrUnsafe

end CPyBaseResult

/--
Constructs a {name}`CPyBaseResult` from a successful {name}`CPyEResult`,
sharing the single strong reference between them.

**Memory Safety:** Users must manually manage the reference's lifetime.
-/
@[inline] public def CPyEResult.toCPyBaseResultUnsafe
  (self : CPyEResult ε α) (h : ¬ self.IsFailure)
: CPyBaseResult α :=
  have : IsPyObject α := self.isPyObject_of_not_isNull h
  .ofCPtrUnsafe (.ofNullableCPtr self.toNullableCPtrUnsafe h)

end Internal

/-! ## C Monad Types -/

/-! ### CPyCoreIO -/

namespace Internal

/--
Monad for external CPython functions that require a Python context.
-/
@[irreducible, expose] -- for codegen
public def CPyCoreIO (α : Type) :=
  BaseIO α

public instance : Monad CPyCoreIO := inferInstanceAs (Monad BaseIO)

namespace CPyCoreIO

unseal CPyCoreIO in
/-- Constructs a {lean}`CPyCoreIO` function from its definition. -/
@[inline, irreducible]
def ofBaseIO (x : BaseIO α) : CPyCoreIO α :=
  x

set_option linter.unusedVariables.funArgs false in
unseal CPyCoreIO in
/--
Runs the {lean}`CPyCoreIO` function in the Python context {lean}`ctx`.

**Safety:** Users must ensure {lean}`ctx` remains alive until after the call.
-/
@[inline, irreducible]
public def runUnsafe (ctx : @& PyThreadCtx) (x : CPyCoreIO α) : BaseIO α :=
  x

end CPyCoreIO

/-- Lifts a {name}`BaseIO` action into {name}`CPyCoreIO`. -/
@[inline] public def BaseIO.toCPyCoreIO (x : BaseIO α) : CPyCoreIO α :=
  .ofBaseIO x

public instance : MonadLift BaseIO CPyCoreIO := ⟨BaseIO.toCPyCoreIO⟩

namespace CPyCoreIO

/-- Runs the {lean}`CPyCoreIO` function in the Python context {lean}`ctx`. -/
@[inline]
public def run (ctx : @& PyThreadCtx) (x : CPyCoreIO α) : BaseIO α := do
  let a ← x.runUnsafe ctx
  Runtime.hold ctx
  return a

/-- Runs the {lean}`CPyCoreIO` function in a supporting monad. -/
@[inline]
public def toM [Monad m] [MonadPy m] [MonadLiftT BaseIO m] (x : CPyCoreIO α) : m α := do
  liftM <| x.run (← Internal.getPyThreadCtxUnsafe)

/--
Lifts the {lean}`CPyCoreIO` function into {lean}`PyBaseIO`,
reusing its Python context.
-/
@[inline]
public def toPyBaseIO (x : CPyCoreIO α) : PyBaseIO α := do
  x.toM

public instance : MonadLift CPyCoreIO PyBaseIO := ⟨CPyCoreIO.toPyBaseIO⟩

end CPyCoreIO

/--
Returns the surrounding Python context.

This creates a new temporary context object to reference it.
-/
@[extern "nerodia_py_thread_ctx_get"]
public opaque PyThreadCtx.get : CPyCoreIO PyThreadCtx

/--
Frees the reference to the result.

**Memory Safety:** Users must manually manage the reference's lifetime.
-/
@[extern "nerodia_cpy_base_result_release"]
public opaque CPyBaseResult.releaseUnsafe (self : CPyBaseResult α) : CPyCoreIO Unit

end Internal

/-! ### CPyEResultT -/

/--
A transformer which converts a monad into a return context for external
CPython functions. Either returns a Python object of type {lean}`α` or
raises a Python exception of type {lean}`ε`.

Not a monad itself, but lifts into monads equipped with a Python context.
-/
@[irreducible, expose] -- for codegen
public def CPyEResultT (ε : Type) (m : Type → Type u) (α : Type) :=
  m (Internal.CPyEResult ε α)

namespace Internal.Nerodia.CPyEResultT

open Internal

unseal CPyEResultT in
/--
Constructs a {lean}`CPyEResultT` function from its definition.

**Memory Safety:** Users must ensure the wrapped result is still alive.
-/
@[inline, irreducible]
public def ofMUnsafe (x : m (CPyEResult ε α)) : CPyEResultT ε m α :=
  x

unseal CPyEResultT in
/--
Runs the {lean}`CPyEResultT` function, returning the raw, unmanaged pointer.

**Safety**
* Users must ensure the raised exception is handled on failure.
* **Memory:** Users must ensure that a returned object reference is consumed,
and that it does not outlive the environment.
-/
@[inline, irreducible]
public def toMUnsafe (x : CPyEResultT ε m α) : m (CPyEResult ε α) :=
  x

public instance
  [Pure m] [IsPyBaseException ε] [IsPyObject α] [Nonempty α]
: Nonempty (CPyEResultT ε m α) := ⟨ofMUnsafe <| pure <| Classical.ofNonempty⟩

/--
Constructs a {lean}`CPyEResultT` that fails.

**Safety:** Users should ensure that an exception of type {lean}`ε` is set.
-/
@[inline] public def failureUnsafe
  [Pure m] [IsPyBaseException ε] [Nonempty ε]
: CPyEResultT ε m α := ofMUnsafe <| pure .failureUnsafe

public instance
  [Pure m] [IsPyBaseException ε] [Nonempty ε]
: Nonempty (CPyEResultT ε m α) := ⟨failureUnsafe⟩

/-- Constructs a {lean}`CPyEResultT` using the result of {lean}`x`. -/
@[inline] public def ofBind
  [Bind m] (x : m α) (f : α → CPyEResultT ε m β) : CPyEResultT ε m β
:= ofMUnsafe <| x >>= fun a => (f a).toMUnsafe

/--
Casts a {lean}`CPyEResultT` returning a
typed Python object to one returning its supertype.
-/
@[inline] public def promote
  [Functor m] [Promotable U T] (x : CPyEResultT ε m (Py T))
: CPyEResultT ε m (Py U) :=
  ofMUnsafe <| (·.promote) <$> x.toMUnsafe

/--
Casts a {lean}`CPyEResultT` raising a typed Python object
to one raising its supertype.
-/
@[inline] public def promoteError
  [Functor m] [Promotable baseException U] [Promotable U T] (x : CPyEResultT (Py T) m α)
: CPyEResultT (Py U) m α :=
  ofMUnsafe <| (·.promoteError) <$> x.toMUnsafe

/--
Casts a {lean}`CPyEResultT` returning an
arbitrary type to one returning {lean}`PyObject`.
-/
@[inline] public def normalize [Functor m] (x : CPyEResultT ε m α) : CPyEResultT ε m PyObject :=
  ofMUnsafe <| (·.normalize) <$> x.toMUnsafe

/-- Lifts a {lean}`CPyEResultT` across monads. -/
@[inline] public def lift [MonadLift m n] (x : CPyEResultT ε m α) : CPyEResultT ε n α :=
  ofMUnsafe x.toMUnsafe

public instance [MonadLift m n] : MonadLift (CPyEResultT ε m) (CPyEResultT ε n) := ⟨lift⟩

end Internal.Nerodia.CPyEResultT

/-! ### CPyEIO -/

open Internal in
/--
Return context for external CPython functions that either return a Python
object of type {lean}`α` or raise a Python exception of type {lean}`ε`.

Not a monad itself, but lifts into monads equipped with a Python context.
-/
@[expose] -- for codegen & dot notation
public def CPyEIO (ε) :=
  CPyEResultT ε CPyCoreIO

namespace Internal.Nerodia.CPyEIO

/-- Constructs a {lean}`CPyEIO` function from its definition. -/
public abbrev ofCPyEResultT (x : CPyEResultT ε CPyCoreIO α) : CPyEIO ε α :=
  x

/-- Converts a {name}`CPyEIO` to the equivalent {name}`CPyEResultT`. -/
public abbrev toCPyEResultT (x : CPyEIO ε α) : CPyEResultT ε CPyCoreIO α :=
  x

end Internal.Nerodia.CPyEIO

open Internal in
public instance
  [IsPyBaseException ε] [IsPyObject α] [Nonempty α]
: Nonempty (CPyEIO ε α) := ⟨.ofCPyEResultT Classical.ofNonempty⟩

open Internal in
public instance
  [IsPyBaseException ε] [Nonempty ε]
: Nonempty (CPyEIO ε α) := ⟨.failureUnsafe⟩

/-! ### CPyIO -/

/--
Return context for external CPython functions that return an object
and may raise an exception.

Not a monad itself, but lifts into monads equipped with a Python context.
-/
public abbrev CPyIO := CPyEIO PyBaseException

namespace CPyIO
open Internal Nerodia.CPyEIO

public instance : Nonempty (CPyIO α) := inferInstance

/-- Constructs a {lean}`CPyIO` using the result of {lean}`x`. -/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-22")]
public nonrec def ofBind (x : BaseIO α) (f : α → CPyIO β) : CPyIO β :=
  .ofBind x f

/--
Casts a {lean}`CPyIO` returning a
typed Python object to one returning its supertype.
-/
@[inline]
public nonrec def promote [Promotable U T] (x : CPyIO (Py T)) : CPyIO (Py U) :=
  x.promote

/--
Casts a {lean}`CPyIO` returning an
arbitrary type to one returning {lean}`PyObject`.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-22")]
public nonrec def normalize (x : CPyIO α) : CPyIO PyObject :=
  x.normalize

end CPyIO

/-! ### CPyBaseIO -/

/--
Return context for external CPython functions that return an object
and cannot raise an exception.

Not a monad itself, but lifts into monads equipped with a Python context.
-/
public abbrev CPyBaseIO := CPyEIO PyNever

namespace CPyBaseIO
open Internal Nerodia.CPyEIO

public instance [IsPyObject α] [Nonempty α] : Nonempty (CPyBaseIO α) := inferInstance

/-- Constructs a {lean}`CPyBaseIO` using the result of {lean}`x`. -/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-22")]
public nonrec def ofBind (x : BaseIO α) (f : α → CPyBaseIO β) : CPyBaseIO β :=
  .ofBind x f

/--
Casts a {lean}`CPyBaseIO` returning a
typed Python object to one returning its supertype.
-/
@[inline]
public nonrec def promote [Promotable U T] (x : CPyBaseIO (Py T)) : CPyBaseIO (Py U) :=
  x.promote

/--
Casts a {lean}`CPyBaseIO` returning an
arbitrary type to one returning {lean}`PyObject`.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-22")]
public nonrec def normalize (x : CPyBaseIO α) : CPyBaseIO PyObject :=
  x.normalize

end CPyBaseIO

open Internal in
/-- Lifts a {lean}`CPyBaseIO` action into a successful {lean}`CPyIO`. -/
@[inline] public def CPyBaseIO.toCPyIO (x : CPyBaseIO α) : CPyIO α :=
  x.promoteError

public instance : MonadLift CPyBaseIO CPyIO := ⟨CPyBaseIO.toCPyIO⟩

/-! ### CPyUnitIO -/

/--
Return type for external CPython functions that may error but do not return
a Python object.

Not a monad itself, but lifts into monads equipped with a Python context.
-/
@[irreducible, expose] -- for codegen
public def CPyUnitIO :=
  Internal.CPyCoreIO Int32

namespace Internal.Nerodia.CPyUnitIO

unseal CPyUnitIO in
/--
Constructs a {lean}`CPyUnitIO` function from its definition.

**Safety:** Users should ensure that an exception is set on error.
-/
@[inline, irreducible]
public def ofCPyCoreIOUnsafe (x : CPyCoreIO Int32) : CPyUnitIO :=
  x

unseal CPyUnitIO in
/--
Runs the {lean}`CPyUnitIO` function.

**Safety:** Users must ensure that a set exception is handled.
-/
@[inline, irreducible]
public def toCPyCoreIOUnsafe (x : CPyUnitIO) : CPyCoreIO Int32 :=
  x

open Internal in
/--
Constructs a {lean}`CPyUnitIO` that fails.

**Safety:** Users should ensure that an exception is set.
-/
@[inline] public def failureUnsafe : CPyUnitIO :=
  .ofCPyCoreIOUnsafe <| pure (-1)

open Internal in
/--
Runs {lean}`e` if {lean}`x` has set an exception.

**Safety:** {lean}`e` must handle the set exception (i.e., at least clear it).
-/
@[inline] public def orElseUnsafe
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m]
  (x : CPyUnitIO) (e : m PUnit)
: m PUnit := do
  let ctx ← Internal.getPyThreadCtxUnsafe
  -- Safety: `e` is expected to retain the context to handle errors
  let r ← x.toCPyCoreIOUnsafe.runUnsafe ctx
  if r < 0 then
    e
  else
    Runtime.hold ctx

/-- Constructs a {lean}`CPyUnitIO` that succeeds. -/
@[inline] public def ok : CPyUnitIO :=
  ofCPyCoreIOUnsafe <| pure 0

public instance : Nonempty CPyUnitIO := ⟨ok⟩

end Internal.Nerodia.CPyUnitIO

namespace CPyUnitIO

open Internal Nerodia in
/-- Constructs a {lean}`CPyUnitIO` that succeeds. -/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public nonrec def ok : CPyUnitIO :=
  CPyUnitIO.ok

public instance : Nonempty CPyUnitIO := inferInstance

open Internal in
/--
Lifts the {lean}`CPyUnitIO` function into {lean}`PyIO`,
reusing its Python context.
-/
@[inline] public def toPyIO (x : CPyUnitIO) : PyIO Unit := do
  x.orElseUnsafe .failureUnsafe

end CPyUnitIO

public instance : Coe CPyUnitIO (PyIO Unit) := ⟨CPyUnitIO.toPyIO⟩

open Internal Nerodia in
/--
Runs a {lean}`PyIO` action producing nothing in {lean}`CPyUnitIO`.

This creates a new temporary Python context object for the call.
-/
@[inline] public def Internal.Nerodia.PyIO.toCPyUnitIO
  (x : PyIO Unit)
: CPyUnitIO := .ofCPyCoreIOUnsafe do
  let ctx ← PyThreadCtx.get
  match (← x.runUnsafe? ctx) with
  | some _ => CPyUnitIO.ok.toCPyCoreIOUnsafe
  | none => CPyUnitIO.failureUnsafe.toCPyCoreIOUnsafe

open Internal Nerodia in
/--
Runs a {lean}`PyIO` action producing nothing in {lean}`CPyUnitIO`.

This creates a new temporary Python context object for the call.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-29")]
public nonrec def PyIO.toCPyUnitIO (x : PyIO Unit) : CPyUnitIO :=
  x.toCPyUnitIO

/-! ### PyCResultIO -/

namespace Internal

public abbrev PyCResultIO :=
  CPyEResultT PyBaseException PyBaseIO

open Internal in
/--
Runs a {lean}`PyCResultIO` action producing a Python object in {lean}`CPyIO`.

This creates a new temporary Python context object for the call.
-/
@[inline] public def PyCResultIO.toCPyIO (x : PyCResultIO α) : CPyIO α := .ofMUnsafe do
  x.toMUnsafe.runUnsafe (← PyThreadCtx.get)

namespace Nerodia

open Internal in
/-- Lifts a {lean}`CPyIO` action into {lean}`PyCResultIO`. -/
@[inline] public def CPyIO.toPyCResultIO
  (x : CPyIO α)
: PyCResultIO α := x.toCPyEResultT

open Internal in
/-- Sequences a {lean}`PyCResultIO` action after a {lean}`PyBaseIO` action. -/
@[inline] public def PyBaseIO.bindPyCResultIO
  (x : PyBaseIO α) (f : α → PyCResultIO β)
: PyCResultIO β := .ofBind x f

open Internal in
/-- Sequences a {lean}`PyCResultIO` action after a {lean}`PyIO` action. -/
@[inline] public def PyIO.bindPyCResultIO
  (x : PyIO α) (f : α → PyCResultIO β)
: PyCResultIO β :=
  .ofBind x.toPyBaseIOUnsafe? fun
  | some a => f a
  | none => .failureUnsafe

end Nerodia

open Internal in
/-- Internal function for {lit}`@[py_module_fn]` -/
@[inline] public def pyBind
  {α : Type} (x : PyIO α) (f : α → PyCResultIO PyObject)
: PyCResultIO PyObject := x.bindPyCResultIO f

end Internal

open Internal (CPyBaseResult)

/-! ## Result Handling -/

/--
Wraps a strong Python object reference into a memory-managed Lean object,
stealing the reference.

**Memory Safety:** {lean}`o` is now borrowed, so its reference must not be
consumed and uses must not outlive the returned Lean object.
-/
-- the resulting object keeps `env` alive
@[extern "nerodia_mk_object"]
opaque PyEnvironment.mkObjectUnsafe (env : @& PyEnvironment) (o : CPyBaseResult α) : α :=
  Classical.choice o.nonempty

@[extern "nerodia_mk_object", inherit_doc PyEnvironment.mkObjectUnsafe]
abbrev Internal.PyThreadCtx.mkObjectUnsafe (ctx : @& PyThreadCtx) (o : CPyBaseResult α) : α :=
  Classical.choice o.nonempty

open Internal in
/--
Sequences a supporting monadic action after a {lean}`CPyBaseIO` action,
reusing its Python context.
-/
@[inline] public def Internal.Nerodia.CPyBaseIO.bindM
  [Bind m] [MonadPy m] [MonadLiftT BaseIO m]
  (x : CPyBaseIO α) (f : α → m α)
: m α :=
  bind getPyThreadCtxUnsafe fun ctx =>
  bind (x.toMUnsafe.runUnsafe ctx) fun res =>
  f (ctx.mkObjectUnsafe res)

open Internal in
/-- Runs the {lean}`CPyBaseIO` function in a supporting monad. -/
@[inline] public def Internal.Nerodia.CPyBaseIO.toM
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m] (x : CPyBaseIO α)
: m α := x.bindM pure

open Internal in
/-- Lifts a {lean}`CPyBaseIO` action into {lean}`PyBaseIO`. -/
@[inline] public def CPyBaseIO.toPyBaseIO (x : CPyBaseIO α) : PyBaseIO α := do
  x.toM

public instance : MonadLift CPyBaseIO PyBaseIO := ⟨CPyBaseIO.toPyBaseIO⟩

open Internal in
/-- Runs the {lean}`CPyBaseIO` function in a supporting monad. -/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public nonrec def CPyBaseIO.toM
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m] (x : CPyBaseIO α)
: m α := x.toM

open Internal in
/--
Runs {lean}`e` if {lean}`x` has set an exception.

**Safety:** {lean}`e` must handle the set exception (i.e., at least clear it).
-/
@[inline] public def Internal.Nerodia.CPyEIO.orElseUnsafe'
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m]
  (x : CPyEIO ε α) (e : (r : CPyEResult ε α) → r.IsFailure → m α)
: m α := do
  let ctx ← getPyThreadCtxUnsafe
  -- Safety: `e` is expected to retain the context to handle errors
  let res ← x.toMUnsafe.runUnsafe ctx
  if h : res.IsFailure then
    e res h
  else
    return ctx.mkObjectUnsafe (res.toCPyBaseResultUnsafe h)

open Internal in
/--
Runs {lean}`e` if {lean}`x` has set an exception.

**Safety:** {lean}`e` must handle the set exception (i.e., at least clear it).
-/
@[inline] public def Internal.Nerodia.CPyEIO.orElseUnsafe
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m]
  (x : CPyEIO ε α) (e : m α)
: m α := x.orElseUnsafe' fun _ _ => e

open Internal in
/-- Returns the address of the Python object (not the Lean wrapper). -/
@[extern "nerodia_py_object_addr"]
def PyObject.addr (self : @& PyObject) : Addr :=
  self.toModel.addr

open Internal in
/-- Returns a new strong reference to Python object's raw unmanaged C pointer. -/
@[extern "nerodia_py_object_new_ref"]
def Py.newRef [IsPyBaseException ε] (self : @& Py T) : CPyEIO ε (PyEq self) :=
  let cptr := .ofAddrUnsafe self.toPyObject.addr
  .ofMUnsafe <| pure (.ofCPtrUnsafe cptr)

open Internal in
/-- Constructs a successful {lean}`CPyEIO` that returns {lean}`o`. -/
@[inline] public def Internal.Nerodia.CPyEIO.pure'
  [IsPyBaseException ε] (o : Py T)
: CPyEIO ε (PyEq o) := o.newRef

open Internal in
/-- Constructs a successful {lean}`CPyEIO` that returns {lean}`o`. -/
@[inline] public protected def Internal.Nerodia.CPyEIO.pure
  [IsPyBaseException ε] (o : Py T)
: CPyEIO ε (Py T) := pure' o |>.promote

open Internal Nerodia in
/-- Constructs a {lean}`CPyBaseIO` that returns {lean}`o`. -/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public protected def CPyBaseIO.pure (o : Py T) : CPyBaseIO (Py T) :=
  CPyEIO.pure o

open Internal in
/--
Sequences a {lean}`CPyEIO` action after a {lean}`PyBaseIO` action.

This creates a new temporary Python context object for the call.
-/
@[inline] public def Internal.Nerodia.PyBaseIO.bindCPyEIO
  (x : PyBaseIO α) (f : α → CPyEIO ε β)
: CPyEIO ε β :=
  CPyEResultT.ofBind PyThreadCtx.get fun ctx =>
  CPyEResultT.ofBind (x.runUnsafe ctx) f

open Internal Nerodia in
/--
Sequences a {lean}`CPyBaseIO` action after a {lean}`PyBaseIO` action.

This creates a new temporary Python context object for the call.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-29")]
public def PyBaseIO.bindCPyBaseIO
  (x : PyBaseIO α) (f : α → CPyBaseIO β)
: CPyBaseIO β := x.bindCPyEIO f

open Internal in
/--
Runs a {lean}`PyBaseIO` action producing a Python object in {lean}`CPyBaseIO`.

This creates a new temporary Python context object for the call.
-/
@[inline] public def Internal.Nerodia.PyBaseIO.toCPyBaseIO
  (x : PyBaseIO (Py T))
: CPyBaseIO (Py T) :=
  x.bindCPyEIO CPyEIO.pure

open Internal Nerodia in
/--
Runs a {lean}`PyBaseIO` action producing a Python object in {lean}`CPyBaseIO`.

This creates a new temporary Python context object for the call.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-29")]
public nonrec def PyBaseIO.toCPyBaseIO (x : PyBaseIO (Py T)) : CPyBaseIO (Py T) :=
  x.toCPyBaseIO

open Internal Nerodia in
/--
Sequences a {lean}`CPyIO` action after a {lean}`PyBaseIO` action.

This creates a new temporary Python context object for the call.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-29")]
public def PyBaseIO.bindCPyIO
  (x : PyBaseIO α) (f : α → CPyIO β)
: CPyIO β := x.bindCPyEIO f

open Internal Nerodia in
/-- Constructs a successful {lean}`CPyIO` that returns {lean}`o`. -/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public protected def CPyIO.pure (o : Py T) : CPyIO (Py T) :=
  CPyEIO.pure o

open Internal Nerodia in
/--
Sequences a {lean}`CPyEIO` action after a {lean}`PyIO` action.

This creates a new temporary Python context object for the call.

**Safety:** Users must ensure the raised exception is actually of type {lean}`ε`.
-/
@[inline] public def Internal.Nerodia.PyIO.bindCPyEIOUnsafe
  [IsPyBaseException ε] [Nonempty ε] (x : PyIO α) (f : α → CPyEIO ε β)
: CPyEIO ε β :=
  CPyEResultT.ofBind PyThreadCtx.get fun ctx =>
  CPyEResultT.ofBind (x.runUnsafe? ctx) fun
  | some a => f a
  | none => .failureUnsafe

open Internal Nerodia in
/--
Sequences a {lean}`CPyIO` action after a {lean}`PyIO` action.

This creates a new temporary Python context object for the call.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-29")]
public def PyIO.bindCPyIO
  (x : PyIO α) (f : α → CPyIO β)
: CPyIO β := x.bindCPyEIOUnsafe f

open Internal Nerodia in
/--
Runs a {lean}`PyIO` action producing a Python object in {lean}`CPyIO`.

This creates a new temporary Python context object for the call.
-/
@[inline] public def Internal.Nerodia.PyIO.toCPyIO (x : PyIO (Py T)) : CPyIO (Py T) :=
  x.bindCPyEIOUnsafe CPyEIO.pure

open Internal Nerodia in
/--
Runs a {lean}`PyIO` action producing a Python object in {lean}`CPyIO`.

This creates a new temporary Python context object for the call.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-29")]
public nonrec def PyIO.toCPyIO (x : PyIO (Py T)) : CPyIO (Py T) :=
  x.toCPyIO

namespace Internal.Nerodia

open Internal in
/-- Constructs a {lean}`PyCResultIO` that returns {lean}`o`. -/
@[inline] public protected def PyCResultIO.pure (o : Py T) : PyCResultIO (Py T) :=
  .ofMUnsafe do
    /-
    Due to the unique requirements of `pure` and `newRef`,
    the context does not need to be held (e.g., via `Runtime.hold`).

    1. `newRef` does not require an attached thread state.
    2. `newRef` is atomic on free-threaded builds.
    3. `PyCResultIO` requires the GIL held on non-free-threaded builds.

    `PyCResultIO` actions only lift to `CPyIO`, which requires a context to be
    held throughout its duration (either a Nerodia one or Python's own through
    a method call). Therefore, the GIL is held when not free-threaded, and the
    environment is always held throughout.
    -/
    let ctx ← getPyThreadCtxUnsafe
    let r ← o.newRef.toMUnsafe.runUnsafe ctx
    return r.promote.promoteError

end Internal.Nerodia

/-! ## Exception Handling -/

/-- Clears the current exception. Does nothing if there is none. -/
@[extern "nerodia_py_thread_ctx_clear_error"]
public opaque Internal.PyThreadCtx.clearError (ctx : @& PyThreadCtx) : BaseIO Unit

@[inline, inherit_doc Internal.PyThreadCtx.clearError]
def clearError [Bind m] [MonadPy m] [MonadLiftT BaseIO m] : m PUnit :=
  Internal.getPyThreadCtxUnsafe >>= (·.clearError)

/--
Constructs a {lit}`SystemError` with the string {lean}`msg`.
Panics if the construction fails (e.g., due to lack of memory).
-/
@[extern "nerodia_py_thread_ctx_system_error"]
opaque Internal.PyThreadCtx.systemError!
  (msg : @& String) (ctx : @& PyThreadCtx) : PySystemError

/-- The exception used when no other exception is set. -/
@[inline] opaque Internal.PyThreadCtx.unsetException (ctx : PyThreadCtx) : PySystemError :=
  ctx.systemError! "no exception was set"

@[inline, inherit_doc Internal.PyThreadCtx.unsetException]
def getUnsetException  [Functor m] [MonadPy m] : m PyBaseException :=
  (·.unsetException) <$> Internal.getPyThreadCtxUnsafe

/-- Clears the current exception and returns it. -/
@[extern "nerodia_get_raised_exception"]
opaque getCRaisedException : CPyIO PyBaseException

open Internal in
/--
Clears the current exception and returns it.
If none, instead returns {name}`getUnsetException`.
-/
@[inline] def getRaisedException
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m]
: m PyBaseException := getCRaisedException.orElseUnsafe getUnsetException

/--
Clears the current exception and returns it.

**Safety:** An exception of type {lean}`ε` must have been raised.
-/
@[extern "nerodia_get_raised_exception_unsafe"]
opaque getCRaisedExceptionUnsafe [IsPyBaseException ε] [Nonempty ε]
  : CPyBaseIO ε

/--
Clears the current exception and returns it.

**Safety:** The raised exception must correspond to that of the result,
and must not yet have been cleared.
-/
@[inline] nonrec def Internal.CPyEResult.getRaisedExceptionUnsafe
  (self : CPyEResult ε α) (h : self.IsFailure)
: CPyBaseIO ε :=
  have : IsPyBaseException ε := self.isPyBaseException
  have : Nonempty ε := self.nonempty_of_isNull h
  getCRaisedExceptionUnsafe

open Internal Nerodia in
/-- Returns the currently raised exception or {name}`unsetException` if none. -/
@[inline] protected def Internal.PyThreadCtx.getRaisedException
  (ctx : PyThreadCtx)
: BaseIO PyBaseException := PyBaseIO.runUnsafe ctx getRaisedException

/--
Sets the currently raised exception to {lean}`e`.

**Safety:** Users must ensure the exception is handled or signaled.
-/
@[extern "nerodia_set_raised_exception"]
opaque setRaisedExceptionUnsafe [IsPyBaseException ε] (e : @& ε) : Internal.CPyCoreIO Unit

/--
Sets the currently raised exception to {lean}`e`, stealing its reference.

**Safety**
* **Memory:** {lean}`e` must not be used after this call.
* **Correctness:** Must ensure the exception is handled or signaled.
-/
@[extern "nerodia_set_exception_result"]
opaque setExceptionResultUnsafe
  (e : CPyBaseResult PyBaseException) : Internal.CPyCoreIO Unit

open Internal in
/-- Raises the error returned by {lean}`x`. -/
@[inline] public def Internal.raiseNew
  (x : CPyIO PyBaseException)
: CPyIO α := .ofMUnsafe do
  let e ← x.toMUnsafe
  if h : ¬ e.IsFailure then
    setExceptionResultUnsafe (e.toCPyBaseResultUnsafe h)
  return .failureUnsafe

namespace PyIO

open Internal in
/-- Raises the exception {lean}`e`. -/
@[inline] public protected def raise (e : PyBaseException) : PyIO α := do
  setRaisedExceptionUnsafe e
  .failureUnsafe

public instance : MonadRaise PyIO := ⟨PyIO.raise⟩

public instance : Inhabited (PyIO α) :=
  ⟨private_decl% getUnsetException >>= raise⟩

open Internal in
/--
Runs the {name}`PyIO` action {name}`x`.
If {name}`x` raises an exception {given}`e`, catches it and runs {lean}`f e`.
Exceptions in {name}`f` are not caught.
-/
@[inline] public def tryCatchM
  [Monad m] [MonadLiftT BaseIO m] [MonadPy m]
  (x : PyIO α) (f : PyBaseException → m α)
: m α := do
  let ctx ← getPyThreadCtxUnsafe
  (← x.runUnsafe? ctx).getDM do
    f (← ctx.getRaisedException)

public instance : MonadExceptOf PyBaseException PyIO where
  throw := PyIO.raise
  tryCatch := PyIO.tryCatchM

/--
Runs the {lean}`PyIO` function in {lean}`EIO`.

This creates a new temporary Python context for the call.
As such, it should only be used when another Python context is not available.
Otherwise, lift {lean}`x` into a supporting monad.
-/
@[inline] public def toEIO (x : PyIO α) : EIO PyBaseException α := do
  PyThreadCtxT.run' <| x.tryCatchM throw

open Internal in
/--
Runs the {name}`PyIO` action {name}`x`,
ensuring some other action always happens afterwards.

If {name}`x` raises an exception, catches it, runs {lean}`f none`, and then
re-raises the exception. Otherwise, if {name}`x` succeeds and returns
{given}`a : α`, runs {lean}`f (some a)`.
-/
@[inline] public protected def tryFinallyM'
  [Monad m] [MonadLiftT BaseIO m] [MonadPy m] [MonadRaise m]
  (x : PyIO α) (f : Option α → m β)
: m (α × β) := do
  let ctx ← getPyThreadCtxUnsafe
  if let some a ← x.runUnsafe? ctx then
    let b ← f (some a)
    return (a, b)
  else
    -- TODO: Should this set `e` as the handled exception for Python?
    let e ← getRaisedException
    let _ ← f none
    raise e

public instance : MonadFinally PyIO := ⟨PyIO.tryFinallyM'⟩

open Internal in
/--
Runs the {name}`PyIO` action {name}`x`.
If {name}`x` raises an exception, clears it and runs {lean}`f ()`.
-/
@[inline] public protected def orElseM
  [Monad m] [MonadLiftT BaseIO m] [MonadPy m]
  (x : PyIO α) (f : Unit → m α)
: m α := do
  let ctx ← getPyThreadCtxUnsafe
  (← x.runUnsafe? ctx).getDM do
    clearError
    f ()

public instance : OrElse (PyIO α) := ⟨PyIO.orElseM⟩

end PyIO

namespace Internal.Nerodia.CPyEIO

open Internal

set_option linter.deprecated false in
@[inline] public def tryCatchM
  [Monad m] [MonadLiftT BaseIO m] [MonadPy m]
  (x : CPyEIO ε α) (f : ε → m α)
: m α := x.orElseUnsafe' fun r h => do
  f (← r.getRaisedExceptionUnsafe h |>.toM)

/--
Runs the {lean}`CPyEIO` function in a supporting monad.
If a Python error occurs, it is raised via {name}`throw`.
-/
@[inline] public def toM {m α}
  [Monad m] [MonadPy m]
  [MonadExcept ε m] [MonadLiftT BaseIO m]
  (x : CPyEIO ε α)
: m α := x.tryCatchM throw

/--
Runs the {lean}`CPyEIO` function in a supporting monad.
If a Python error occurs, it is set as the exception.
-/
@[inline] public def toExceptT
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m] (x : CPyEIO ε α)
: ExceptT ε m α := x.toM

open Internal in
/--
Runs the {lean}`CPyEIO` function in a supporting monad.
If a Python error occurs, it is cleared and {name}`failure` is called.
-/
@[inline] public def toAlternative
  [Monad m] [MonadPy m]
  [Alternative m] [MonadLiftT BaseIO m]
  (x : CPyEIO ε α)
: m α := x.orElseUnsafe do
  clearError
  failure

/--
Runs the {lean}`CPyEIO` function in a supporting monad
If a Python error occurs, it is cleared and {lean}`none` is set.
-/
@[inline] public def toOptionT
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m] (x : CPyEIO ε α)
: OptionT m α := x.toAlternative

/--
Runs the {lean}`CPyEIO` function in a supporting monad.
If a Python error occurs, it is cleared and {lean}`none` is returned.
-/
@[inline] public def toM?
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m] (x : CPyEIO ε α)
: m (Option α) := x.toOptionT.run

open Internal Nerodia in
/-- Raises the exception {lean}`e`.  -/
@[inline] public def raise'
  [Promotable baseException T] (e : Py T)
: CPyEIO (PyEq e) α :=
  CPyEResultT.ofBind (setRaisedExceptionUnsafe e) fun _ =>
  have : PromotableB baseException T := ⟨Promotable.infer⟩
  .failureUnsafe

open Internal Nerodia in
/-- Raises the exception {lean}`e`.  -/
@[inline] public protected def raise
  [Promotable baseException T] (e : Py T)
: CPyEIO (Py T) α := raise' e |>.promoteError

end Internal.Nerodia.CPyEIO

namespace Internal.Nerodia.CPyIO

open Internal in
@[inline] public protected nonrec def tryCatchM
  [Monad m] [MonadLiftT BaseIO m] [MonadPy m]
  (x : CPyIO α) (f : PyBaseException → m α)
: m α := x.orElseUnsafe do f (← getRaisedException)

open Internal in
/--
Runs the {lean}`CPyIO` function in a supporting monad.
If a Python error occurs, it is raised via {name}`throw`.
-/
@[inline] public def toM {m α}
  [Monad m] [MonadPy m]
  [MonadExcept PyBaseException m] [MonadLiftT BaseIO m]
  (x : CPyIO α)
: m α := x.tryCatchM throw

open Internal in
/--
Runs the {lean}`CPyIO` function in a supporting monad.
If a Python error occurs, it is set as the exception.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public def toExceptT
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m] (x : CPyIO α)
: ExceptT PyBaseException m α := x.toM

end Internal.Nerodia.CPyIO

namespace CPyIO

open Internal in
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public protected nonrec def tryCatchM
  [Monad m] [MonadLiftT BaseIO m] [MonadPy m]
  (x : CPyIO α) (f : PyBaseException → m α)
: m α := x.tryCatchM f

open Internal in
/--
Runs the {lean}`CPyIO` function in a supporting monad.
If a Python error occurs, it is raised via {name}`throw`.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public nonrec def toM {m α}
  [Monad m] [MonadPy m]
  [MonadExcept PyBaseException m] [MonadLiftT BaseIO m]
  (x : CPyIO α)
: m α := x.toM

open Internal in
/--
Runs the {lean}`CPyIO` function in a supporting monad.
If a Python error occurs, it is set as the exception.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public nonrec def toExceptT
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m] (x : CPyIO α)
: ExceptT PyBaseException m α := x.toExceptT

open Internal in
/--
Runs the {lean}`CPyIO` function in a supporting monad.
If a Python error occurs, it is cleared and {name}`failure` is called.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public nonrec def toAlternative
  [Monad m] [MonadPy m]
  [Alternative m] [MonadLiftT BaseIO m]
  (x : CPyIO α)
: m α := x.toAlternative

open Internal in
/--
Runs the {lean}`CPyIO` function in a supporting monad
If a Python error occurs, it is cleared and {lean}`none` is set.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public nonrec def toOptionT
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m] (x : CPyIO α)
: OptionT m α := x.toOptionT

open Internal in
/--
Runs the {lean}`CPyIO` function in a supporting monad.
If a Python error occurs, it is cleared and {lean}`none` is returned.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public nonrec def toM?
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m] (x : CPyIO α)
: m (Option α) := x.toM?

open Internal Nerodia in
/-- Raises the exception {lean}`e`.  -/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public protected def raise (e : PyBaseException) : CPyIO α :=
  CPyEIO.raise e

open Internal Nerodia in
public instance : MonadRaise CPyIO where
  raise := private CPyEIO.raise

end CPyIO

open Internal in
/-- Lifts the {lean}`CPyIO` function into {lean}`PyIO`, reusing its Python context. -/
@[inline] public def CPyIO.toPyIO (x : CPyIO α) : PyIO α :=
  x.orElseUnsafe .failureUnsafe

public instance : MonadLift CPyIO PyIO := ⟨CPyIO.toPyIO⟩

/--
Runs the {lean}`CPyIO` function in {lean}`EIO`.

This creates a new temporary Python context for the call.
As such, it should only be used when a Python context is not available.
Otherwise, lift it into {lean}`PyIO` (via {lean}`toPyIO`) and run it from there.
-/
@[inline] public def CPyIO.toEIO (x : CPyIO α) : EIO PyBaseException α :=
  x.toPyIO.toEIO

namespace Internal.Nerodia.CPyUnitIO

open Internal in
/--
Runs the {lean}`CPyUnitIO` function in a supporting monad.
If a Python error occurs, it is raised via {name}`throw`.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public def toM
  [Monad m] [MonadPy m]
  [MonadExcept PyBaseException m] [MonadLiftT BaseIO m]
  (x : CPyUnitIO)
: m PUnit := x.orElseUnsafe do throw (← getRaisedException)

open Internal in
/--
Runs the {lean}`CPyUnitIO` function in a supporting monad.
If a Python error occurs, it is set as the exception.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public def toExceptT
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m] (x : CPyUnitIO)
: ExceptT PyBaseException m PUnit := x.toM

open Internal in
/--
Runs the {lean}`CPyUnitIO` function in a supporting monad.
If a Python error occurs, it is cleared and {name}`failure` is called.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public def toAlternative
  [Monad m] [MonadPy m]
  [Alternative m] [MonadLiftT BaseIO m]
  (x : CPyUnitIO)
: m PUnit := x.orElseUnsafe do clearError; failure

end Internal.Nerodia.CPyUnitIO

namespace CPyUnitIO

open Internal in
/--
Runs the {lean}`CPyUnitIO` function in a supporting monad.
If a Python error occurs, it is raised via {name}`throw`.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public nonrec def toM
  [Monad m] [MonadPy m]
  [MonadExcept PyBaseException m] [MonadLiftT BaseIO m]
  (x : CPyUnitIO)
: m PUnit := x.toM

open Internal in
/--
Runs the {lean}`CPyUnitIO` function in a supporting monad.
If a Python error occurs, it is set as the exception.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public nonrec def toExceptT
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m] (x : CPyUnitIO)
: ExceptT PyBaseException m PUnit := x.toExceptT

/--
Runs the {lean}`CPyUnitIO` function in {lean}`EIO`.

This creates a new temporary Python context for the call.
As such, it should only be used when a Python context is not available.
Otherwise, lift it into {lean}`PyIO` (via {lean}`toPyIO`) and run it from there.
-/
@[inline] public def toEIO (x : CPyUnitIO) : EIO PyBaseException Unit :=
  x.toPyIO.toEIO

open Internal in
/--
Runs the {lean}`CPyUnitIO` function in a supporting monad.
If a Python error occurs, it is cleared and {name}`failure` is called.
-/
@[inline, deprecated "Deprecated without replacement." (since := "2026-12-24")]
public nonrec def toAlternative
  [Monad m] [MonadPy m]
  [Alternative m] [MonadLiftT BaseIO m]
  (x : CPyUnitIO)
: m PUnit := x.toAlternative

end CPyUnitIO
