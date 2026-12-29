/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
import Nerodia.Data.CPtr
public import Nerodia.Data.CPyArg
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

/-! ## Argument Handling -/

/--
Wraps a borrowed Python object reference into a memory-managed Lean object.

**Memory Safety:** Users must ensure the reference is currently valid
(e.g., it has not escaped its original function).
-/
@[extern "nerodia_py_thread_ctx_mk_arg"]
def PyThreadCtx.mkArgUnsafe
  (ctx : @& PyThreadCtx) (arg : CPyArg T)
: Py T := Classical.choice arg.nonemptyPy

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
  ofPyFnArg fn (i.toNat+1) obj

end Internal

/-! ## Python Method Types -/

open Internal (getPyThreadCtxUnsafe CPyArg CPyArgs)

/-! ### PyMethNoArgs -/

/-- The type of a Python method with no arguments. -/
@[irreducible, expose] -- for codegen
public def PyMethNoArgs :=
  (self : CPyArg) → Null → CPyIO PyObject

open Nerodia in
unseal PyMethNoArgs in
set_option linter.deprecated false in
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

open Nerodia in
unseal PyMethFastCall in
set_option linter.deprecated false in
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

open Nerodia in
unseal PyMethO in
set_option linter.deprecated false in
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

open Nerodia in
unseal PyModuleInit in
set_option linter.deprecated false in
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
open Internal Nerodia in
@[inline] public def PyAttrInit.ofCPyIO (x : CPyIO α) : PyAttrInit :=
  CPyEResultT.normalize x

/-- Internal function for {lit}`@[py_module_attr]` -/
@[inline] public def Internal.mkPyAttrInit (x : CPyIO PyObject) : PyAttrInit :=
  PyAttrInit.ofCPyIO x
