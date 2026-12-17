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

-- This function is pure because the tuple data of instances of `tuple` is immutable.
@[extern "nerodia_py_tuple_to_array"]
opaque toArray' (self : @& PyTuple) : {xs : Array PyObject // xs.size < USize.size} :=
  ⟨#[], USize.size_pos⟩

/--
Returns the elements of {lean}`self` as a Lean {lean}`Array`.

This directly reads the internal storage of the {lit}`tuple`.
-/
@[inline] public def toArray (self : @& PyTuple) : Array PyObject :=
  self.toArray'.val

theorem size_toArray_lt : (toArray self).size < USize.size :=
  self.toArray'.property

/--
Returns the length of the tuple data of {lean}`self` as a Lean {name}`USize`.

This is equivalent to the Python expression {lit}`tuple.__len__(self)`.
-/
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

/--
Returns the element at {lean}`i` in the tuple data of {lean}`self`.

This is equivalent to the Python expression {lit}`tuple.__getitem__(self, i)`.
-/
@[extern "nerodia_py_tuple_uget"]
public def uget
  (self : @& PyTuple) (i : USize) (h : i.toNat < self.size := by get_elem_tactic)
: PyObject := self.toArray.uget i h

@[simp, grind =]
public theorem uget_eq {xs : PyTuple} {i : USize} (h : i.toNat < xs.size) :
  xs.uget i h = xs.toArray[i.toNat]'(size_eq ▸ h) := by rfl

public def get
  (self : @& PyTuple) (i : @& Nat) (h : i < self.size := by get_elem_tactic)
: PyObject := self.toArray[i]

@[simp, grind =]
public theorem get_eq {xs : PyTuple} {i : Nat} (h : i < xs.size) :
  xs.get i h = xs.toArray[i]'(size_eq ▸ h) := by rfl

end PyTuple

namespace Internal.Nerodia.PyTuple

@[inline] public def getImpl (self : @& PyTuple) (i : @& Nat) (h : i < self.size) : PyObject :=
  self.uget i.toUSize (Nat.lt_of_le_of_lt (Nat.mod_le ..) h)

@[csimp] public theorem get_eq_getImpl : @PyTuple.get = @getImpl := by
  funext self i h
  have h_lt : i < USize.size := Nat.lt_trans h PyTuple.size_toArray_lt
  have h_eq : i.toUSize.toNat = i := Nat.mod_eq_of_lt h_lt
  simp [getImpl, h_eq]

end Internal.Nerodia.PyTuple

namespace PyTuple

public instance : GetElem PyTuple Nat PyObject fun xs i => i < xs.size where
  getElem xs i h := xs.get i h

public instance : GetElem PyTuple USize PyObject fun xs i => i.toNat < xs.size where
  getElem xs i h := xs.uget i h

@[simp, grind =]
public theorem getElem_eq {xs : PyTuple} {i : Nat} (h : i < xs.size) :
  xs[i] = xs.toArray[i]'(size_eq ▸ h) := by rfl

@[simp, grind =]
public theorem ugetElem_eq {xs : PyTuple} {i : USize} (h : i.toNat < xs.size) :
  xs[i] = xs.toArray[i.toNat]'(size_eq ▸ h) := by rfl

/--
Returns the element at {lean}`i` in the tuple data of {lean}`self`.
Usually written as {lean}`self[i]`.

This is equivalent to the Python expression {lit}`tuple.__getitem__(self, i)`.
-/
add_decl_doc get
