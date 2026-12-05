/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
import Nerodia.Data.CPtr
public import Nerodia.Data.PyModule.Type
public import Nerodia.Data.Exceptions
public import Nerodia.Data.OfMkPy.OfPyArg
public import Nerodia.Control.CPyIO

/-!
# Python Export Types

This module defines the types of functions exported from Lean to C for Python.
-/

namespace Nerodia

namespace Internal

/-! ## CPyArg -/

/--
A raw Python function argument (a borrowed Python object reference).

**Not memory safe.** The reference must not escape the function.
This is not managed by Lean. Nerodia handles this within its API, and users are
not expected to manage {name}`CPyArg` objects manually.
-/
public structure CPyArg (T : Typing := .object) where
  private ofCPtrUnsafe ::
    private toCPtrUnsafe : Internal.CPtr (Py T)

/--
Wraps a borrowed Python object reference into a memory-managed Lean object.

**Memory Safety:** Users must ensure the reference is currently valid
(e.g., it has not escaped its original function).
-/
@[extern "nerodia_py_thread_ctx_mk_arg"]
def PyThreadCtx.mkArgUnsafe
  (ctx : @& PyThreadCtx) (arg : CPyArg T)
: (Py T) := Classical.choice arg.toCPtrUnsafe.nonempty

/--
A raw C pointer array of Python function arguments
(borrowed Python object references).

**Not memory safe.** The references must not escape the function.
This is not managed by Lean. Nerodia handles this within its API, and users are
not expected to manage {name}`CPyArgs` objects manually.
 -/
public structure CPyArgs where
  private ofAddrUnsafe ::
    private addr : Addr

@[extern "nerodia_py_thread_ctx_mk_args"]
opaque PyThreadCtx.mkArgsUnsafe
  (ctx : @& PyThreadCtx) (args : CPyArgs) (nargs : USize) : Array PyObject

@[extern "nerodia_py_thread_ctx_mk_nth_arg"]
opaque PyThreadCtx.mkNthArgUnsafe
  (ctx : @& PyThreadCtx) (args : CPyArgs) (i : USize) : PyObject

/-- Internal function for {lit}`@[py_module_fn]`.  -/
@[inline] public def ofPyArgUnsafe
  [OfPyArg α T] (fn : String) (i : USize) (args : CPyArgs)
: PyIO α := do
  let obj := ((← getPyThreadCtxUnsafe).mkNthArgUnsafe args i)
  OfPyArg.ofPyArg fn (i.toNat+1) obj

end Internal

/-! ## Python Method Types -/

open Internal (getPyThreadCtxUnsafe CPyArg CPyArgs)

/-! ### PyMethNoArgs -/

/-- The type of a Python method with no arguments. -/
@[irreducible, expose] -- for codegen
public def PyMethNoArgs :=
  (self : CPyArg) → Null → CPyIO PyObject

unseal PyMethNoArgs in
@[inline] public def PyMethNoArgs.ofPyIO
  (x : (self : PyObject) → PyIO PyObject)
: PyMethNoArgs := fun self _ => CPyIO.promote <| PyIO.toCPyIO do
  let ctx ← getPyThreadCtxUnsafe
  let self := ctx.mkArgUnsafe self
  x self

unseal PyMethNoArgs in
/-- Internal function for {lit}`@[py_module_fn]`. -/
@[inline] public def Internal.mkPyMethNoArgs
  (x : CPyIO PyObject)
: PyMethNoArgs := fun _ _ => x

/-! ### PyMethFastCall -/

/-- The type of a Python method using Python's fast calling convention. -/
@[irreducible, expose] -- for codegen
public def PyMethFastCall :=
  (self : CPyArg) → (args : CPyArgs) → (nargs : USize) → CPyIO PyObject

unseal PyMethFastCall in
@[inline] public def PyMethFastCall.ofPyIO
  (x : (self : PyObject) → (args : Array PyObject) → PyIO PyObject)
: PyMethFastCall := fun self args nargs => CPyIO.promote <| PyIO.toCPyIO do
  let ctx ← getPyThreadCtxUnsafe
  let self := ctx.mkArgUnsafe self
  let args := ctx.mkArgsUnsafe args nargs
  x self args

/-- Raises a {lean}`PyTypeError` indicating {lit}`fn` was called with the wrong number of arguments. -/
@[inline] def raiseArityNotEq (fn : String) (expected «given» : USize) : CPyIO α :=
  raisePyTypeError s!"{fn} takes exactly {expected} arguments ({given} given)"

unseal PyMethFastCall in
/-- Internal function for {lit}`@[py_module_fn]`. -/
@[inline] public def Internal.mkPyMethFastCallUnsafe
  (fn : String) (arity : USize)
  (x : (args : CPyArgs) → PyCResultIO PyObject)
: PyMethFastCall := fun _ args nargs =>
  if nargs = arity then
    x args |>.toCPyIO.promote
  else
    raiseArityNotEq fn arity nargs

/-! ### PyMethO -/

/-- The type of a Python method with a single positional argument. -/
@[irreducible, expose] -- for codegen
public def PyMethO :=
  (self : CPyArg) → (arg : CPyArg) → CPyIO PyObject

unseal PyMethO in
@[inline] public def PyMethO.ofPyIO
  (x : (self : PyObject) → (arg : PyObject) → PyIO PyObject)
: PyMethO := fun self arg => CPyIO.promote <| PyIO.toCPyIO do
  let ctx ← getPyThreadCtxUnsafe
  let self := ctx.mkArgUnsafe self
  let arg := ctx.mkArgUnsafe arg
  x self arg

unseal PyMethO in
open Internal Nerodia in
/-- Internal function for {lit}`@[py_module_fn]`. -/
@[inline] public def Internal.mkPyMethO
  (x : (arg : PyObject) → PyCResultIO PyObject)
: PyMethO := fun _ arg =>
  PyCResultIO.toCPyIO <| PyBaseIO.bindPyCResultIO getPyThreadCtxUnsafe fun ctx =>
    x (ctx.mkArgUnsafe arg)

/-! ## PyModuleInit -/

/-- The type of a Python module initialization function. -/
@[irreducible, expose] -- for codegen
public def PyModuleInit :=
  (mod : CPyArg moduleType) → CPyUnitIO

unseal PyModuleInit in
@[inline] public def PyModuleInit.ofPyIO
  (x : PyModule → PyIO Unit)
: PyModuleInit := fun mod => PyIO.toCPyUnitIO do
  let ctx ← getPyThreadCtxUnsafe
  x (ctx.mkArgUnsafe mod)

public instance : Inhabited PyModuleInit := ⟨.ofPyIO fun _ => return⟩

/-! ## PyAttrInit -/

/-- The type of a Python module attribute initialization function. -/
@[irreducible, expose] -- for codegen
public def PyAttrInit :=
  CPyIO PyObject
  deriving Nonempty

unseal PyAttrInit in
@[inline] public def PyAttrInit.ofCPyIO (x : CPyIO α) : PyAttrInit :=
  x.normalize

/-- Internal function for {lit}`@[py_module_attr]` -/
@[inline] public def Internal.mkPyAttrInit (x : CPyIO PyObject) : PyAttrInit :=
  PyAttrInit.ofCPyIO x
