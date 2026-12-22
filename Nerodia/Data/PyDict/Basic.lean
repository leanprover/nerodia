/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Nerodia.Data.PyDict.Type
public import Nerodia.Data.PyList.Type
public import Nerodia.Control.CPyIO

namespace Nerodia

open Classical in
/-- Returns whether {lean}`self` is an instance of {lit}`dict`. -/
@[extern "nerodia_py_object_is_dict_instance"]
def PyObject.isDictInstance (self : @& PyObject) : Bool :=
  self ⦂ dict

open PyObject in
public instance : DecidablePy dict := private_decl%
  (Internal.decPy isDictInstance (by simp [isDictInstance]))

namespace PyDict

/--
Returns a new, empty Python {lit}`dict`.

This is equivalent to the Python expression {lit}`dict()`.
-/
@[extern "nerodia_py_dict_new"]
public opaque new : CPyIO PyDict

/--
Returns a new Python {lit}`list` of the keys in the dictionary data of {lean}`self`.

This is equivalent to the Python expression {lit}`list(dict.keys(self))`.
-/
@[extern "nerodia_py_dict_get_keys"]
public opaque getKeys (self : @& PyDict) : CPyIO PyList

/--
Returns a new Python {lit}`list` of the values in the dictionary data of {lean}`self`.

This is equivalent to the Python expression {lit}`list(dict.values(self))`.
-/
@[extern "nerodia_py_dict_get_values"]
public opaque getValues (self : @& PyDict) : CPyIO PyList

/--
Returns a new Python {lit}`list` of the items in the dictionary data of {lean}`self`.
Each item is a {lit}`tuple` of a key and its value.

This is equivalent to the Python expression {lit}`list(dict.items(self))`.
-/
@[extern "nerodia_py_dict_get_items"]
public opaque getItems (self : @& PyDict) : CPyIO PyList

/-- Returns the number of items in the dictionary data of {lean}`self` as a Lean {name}`USize`. -/
@[extern "nerodia_py_dict_get_usize"]
opaque getUSizeCore (self : @& PyDict) : Internal.CPyCoreIO USize

/--
Returns the number of items in the dictionary data of {lean}`self` as a Lean {name}`USize`.

This is equivalent to the Python expression {lit}`dict.__len__(self)`.
-/
@[inline]
public def getUSize (self : PyDict) : PyBaseIO USize := do
  self.getUSizeCore

/--
Returns the number of items in the dictionary data of {lean}`self` as a Lean {name}`Nat`.

This is equivalent to the Python expression {lit}`dict.__len__(self)`.
-/
@[inline]
public def getSize (self : PyDict) : PyBaseIO Nat :=
  return (← self.getUSize).toNat

/--
Returns the value for {lean}`key` in the dictionary data of {lean}`self`,
{lit}`some none` if there is none, or {lit}`none` if an exception was raised.

**Safety:** Users must handle a raised exception.
-/
@[extern "nerodia_py_dict_get_item"]
opaque getDictItemUnsafe?
  (self : @& PyDict) (key : @& PyObject) : Internal.CPyCoreIO (Option (Option PyObject))

open Internal in
/--
Returns the value for {lean}`key` in the dictionary data of {lean}`self`,
or {lit}`none` if there is none.

This directly reads the internal storage of the {lit}`dict`.
-/
@[inline]
public def getDictItem?
  (self : PyDict) (key : PyObject)
: PyIO (Option PyObject) := .ofPyBaseIOUnsafe do
  self.getDictItemUnsafe? key

/--
Sets the value for {lean}`key` in the dictionary data of {lean}`self` to {lean}`val`.

This is equivalent to the Python expression {lit}`dict.__setitem__(self, key, val)`.
-/
@[extern "nerodia_py_dict_set_item"]
public opaque setDictItem
  (self : @& PyDict) (key : @& PyObject) (val : @& PyObject) : CPyUnitIO

/--
Removes {lean}`key` and its value from the dictionary data of {lean}`self`.
Raises a {lit}`KeyError` if there is none.

This is equivalent to the Python expression {lit}`dict.__delitem__(self, key)`.
-/
@[extern "nerodia_py_dict_del_item"]
public opaque delDictItem (self : @& PyDict) (key : @& PyObject) : CPyUnitIO

/-- Removes all items from the dictionary data of {lean}`self`. -/
@[extern "nerodia_py_dict_clear"]
opaque clearCore (self : @& PyDict) : Internal.CPyCoreIO Unit

/--
Removes all items from the dictionary data of {lean}`self`.

This is equivalent to the Python expression {lit}`dict.clear(self)`.
-/
@[inline]
public def clear (self : PyDict) : PyBaseIO Unit := do
  self.clearCore
