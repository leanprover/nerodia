/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.PyList.Type
public import Nerodia.Control.CPyIO

namespace Nerodia

open Classical in
/-- Returns whether {lean}`self` is an instance of {lit}`list`. -/
@[extern "nerodia_py_object_is_list_instance"]
def PyObject.isListInstance (self : @& PyObject) : Bool :=
  self ⦂ list

open PyObject in
public instance : DecidablePy list := private_decl%
  (Internal.decPy isListInstance (by simp [isListInstance]))

/-- Creates a Python {lit}`list` object from a Lean {name}`Array` of Python objects. -/
@[extern "nerodia_mk_py_list"]
public opaque mkPyList (xs : @& Array PyObject) : CPyIO PyList

namespace Internal.Nerodia.PyList

/--
Returns a new, uninitialized Python {lit}`list` of {lean}`size` items.

**Safety:** Users must ensure all items have been set to a real object
before exposing the list to Python code.
-/
@[extern "nerodia_py_list_new"]
public opaque newUnsafe (size : USize) : CPyIO PyList

/--
Sets the item at {lean}`i` in the list data of {lean}`self` to {lean}`item`.
It consumes the reference of {lean}`item`.

**Safety:** Users must manually manage the references' lifetimes.
-/
@[extern "nerodia_py_list_set_item_unsafe"]
public opaque setListItemUnsafe
  (self : CPyArg list) (i : USize) (item : CPyBaseResult PyObject) : CPyUnitIO

end Internal.Nerodia.PyList

namespace PyList
open Internal.Nerodia.PyList

/--
Returns a new, empty Python {lit}`list`.

This is equivalent to the Python expression {lit}`list()`.
-/
@[inline]
public def new : CPyIO PyList :=
  newUnsafe 0

/--
Returns the current items in the list data of {lean}`self` as a Lean {lean}`Array`.

**Safety:** Users must ensure a Python context exists.
-/
@[extern "nerodia_py_list_get_array"]
opaque getArrayUnsafe (self : @& PyList) : BaseIO (Array PyObject)

/--
Returns the current items in the list data of {lean}`self` as a Lean {lean}`Array`.

This directly reads the internal storage of the {lit}`list`.
-/
@[inline]
public def getArray (self : PyList) : PyBaseIO (Array PyObject) := do
  let xs ← self.getArrayUnsafe
  Runtime.hold (← Internal.getPyThreadCtxUnsafe)
  return xs

/--
Returns the length of the list data of {lean}`self` as a Lean {name}`USize`.

**Safety:** Users must ensure a Python context exists.
-/
@[extern "nerodia_py_list_get_usize"]
opaque getUSizeUnsafe (self : @& PyList) : BaseIO USize

/--
Returns the length of the list data of {lean}`self` as a Lean {name}`USize`.

This is equivalent to the Python expression {lit}`list.__len__(self)`.
-/
@[inline]
public def getUSize (self : PyList) : PyBaseIO USize := do
  let n ← self.getUSizeUnsafe
  Runtime.hold (← Internal.getPyThreadCtxUnsafe)
  return n

/--
Returns the length of the list data of {lean}`self` as a Lean {name}`Nat`.

This is equivalent to the Python expression {lit}`list.__len__(self)`.
-/
@[inline]
public def getSize (self : PyList) : PyBaseIO Nat :=
  return (← self.getUSize).toNat

/--
Returns the item at {lean}`i` in the list data of {lean}`self`.

This is equivalent to the Python expression {lit}`list.__getitem__(self, i)`.
-/
@[extern "nerodia_py_list_get_item"]
public opaque getListItem (self : @& PyList) (i : USize) : CPyIO PyObject

/--
Sets the item at {lean}`i` in the list data of {lean}`self` to {lean}`item`.

This is equivalent to the Python expression {lit}`list.__setitem__(self, i, item)`.
-/
@[extern "nerodia_py_list_set_item"]
public opaque setListItem
  (self : @& PyList) (i : USize) (item : @& PyObject) : CPyUnitIO

/--
Appends {lean}`item` to the end of the list data of {lean}`self`.

This is equivalent to the Python expression {lit}`list.append(self, item)`.
-/
@[extern "nerodia_py_list_append"]
public opaque append (self : @& PyList) (item : @& PyObject) : CPyUnitIO

/--
Inserts {lean}`item` before {lean}`i` in the list data of {lean}`self`.

This is equivalent to the Python expression {lit}`list.insert(self, i, item)`.
-/
@[extern "nerodia_py_list_insert"]
public opaque insert
  (self : @& PyList) (i : ISize) (item : @& PyObject) : CPyUnitIO

/--
Sorts the list data of {lean}`self` in place.

This is equivalent to the Python expression {lit}`list.sort(self)`.
-/
@[extern "nerodia_py_list_sort"]
public opaque sort (self : @& PyList) : CPyUnitIO

/--
Reverses the list data of {lean}`self` in place.

This is equivalent to the Python expression {lit}`list.reverse(self)`.
-/
@[extern "nerodia_py_list_reverse"]
public opaque reverse (self : @& PyList) : CPyUnitIO
