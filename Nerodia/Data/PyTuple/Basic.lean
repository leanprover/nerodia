/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.PyTuple.Type
public import Nerodia.Control.CPyIO

namespace Nerodia

open Classical in
/-- Returns whether {lean}`self` is an instance of {lit}`tuple`. -/
@[extern "nerodia_py_object_is_tuple_instance"]
def PyObject.isTupleInstance (self : @& PyObject) : Bool :=
  self ⦂ tuple

open PyObject in
public instance : DecidablePy tuple := private_decl%
  (Internal.decPy isTupleInstance (by simp [isTupleInstance]))

/-- Creates a Python {lit}`tuple` object from a Lean {name}`Array` of Python objects. -/
@[extern "nerodia_mk_py_tuple"]
public opaque mkPyTuple (xs : @& Array PyObject) : CPyIO PyTuple

namespace PyTuple

/--
Returns the elements of {lean}`self` as a Lean {lean}`Array`.

This directly reads the internal storage of the {lit}`tuple`.
-/
-- This function is pure because the tuple data of instances of `tuple` is immutable.
@[extern "nerodia_py_tuple_to_array"]
public opaque toArray (self : @& PyTuple) : Array PyObject

/--
Returns the length of the tuple data of {lean}`self` as a Lean {name}`USize`.

This is equivalent to the Python expression {lit}`tuple.__len__(self)`.
-/
-- This function is pure because the tuple data of instances of `tuple` is immutable.
@[extern "nerodia_py_tuple_usize"]
public def usize (self : @& PyTuple) : USize :=
  self.toArray.usize

@[simp, grind =]
public theorem usize_eq : usize xs = xs.toArray.usize := by rfl

@[inline] public def sizeImpl (self : @& PyTuple) : Nat :=
  self.usize.toNat

/--
Returns the length of the tuple data of {lean}`self` as a Lean {name}`Nat`.

This is equivalent to the Python expression {lit}`tuple.__len__(self)`.
-/
@[implemented_by sizeImpl]
public def size (self : @& PyTuple) : Nat :=
  self.toArray.size

@[simp, grind =]
public theorem size_eq : size xs = xs.toArray.size := by rfl
