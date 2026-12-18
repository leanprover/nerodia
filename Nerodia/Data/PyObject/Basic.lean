/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.PyType.Type
public import Nerodia.Data.PyStr.Type
public import Nerodia.Data.PyBytes.Type
public import Nerodia.Data.PyInt.Type
public import Nerodia.Data.PyFloat.Type
public import Nerodia.Data.PyTuple.Type
public import Nerodia.Data.PyDict.Type
public import Nerodia.Data.PyIterator.Type
public import Nerodia.Data.PyAsyncIterator.Type
public import Nerodia.Control.CPyIO
meta import Nerodia.Internal.ViewMethod

/-!
# Object Basics

This module defines functions usable on all Python objects.
-/

namespace Nerodia.PyObject

/--
Returns the type of the object {lean}`self`.

This is equivalent to {lit}`type(self)` in Python.
-/
@[extern "nerodia_py_object_get_type", view_method]
public opaque getType (self : @& PyObject) : CPyBaseIO PyType

/--
Computes a string representation of the object {lean}`self`.

This is equivalent to the Python expression {lit}`repr(self)`.
-/
@[extern "nerodia_py_object_repr", view_method]
public opaque repr (self : @& PyObject) : CPyIO PyStr

/-! ## Conversions -/

/--
Computes a string representation of the object {lean}`self`.

This is equivalent to the Python expression {lit}`str(self)`.
-/
@[extern "nerodia_py_object_str", view_method]
public opaque str (self : @& PyObject) : CPyIO PyStr

/--
Computes a bytes representation of the object {lean}`self`.

This is similar to the Python expression {lit}`bytes(self)`, except,
for integers, it raises a {lean}`PyTypeError` instead of returning
a zero-initialized bytes objects.
-/
@[extern "nerodia_py_object_bytes", view_method]
public opaque bytes (self : @& PyObject) : CPyIO PyBytes

/--
Returns {lean}`self` converted to a float object.

This is equivalent to the Python expression {lit}`float(self)`.
-/
@[extern "nerodia_py_object_float", view_method]
public opaque float (self : @& PyObject) : CPyIO PyFloat

/--
Returns {lean}`self` converted to an integer object.

This is equivalent to the Python expression {lit}`int(self)`.
-/
@[extern "nerodia_py_object_int", view_method]
public opaque int (self : @& PyObject) : CPyIO PyInt
/--
Returns {lean}`self` interpreted as exactly an {lit}`int` (not one of its subclasses).

This is equivalent to the Python expression {lit}`operator.index(self)`.
-/
@[extern "nerodia_py_object_index", view_method]
public opaque index (self : @& PyObject) : CPyIO PyInt

/-! ## Attributes -/

/--
Returns the attribute {lean}`name` on {lean}`self`.

This is equivalent to the Python expression {lit}`getattr(self, name)`.
-/
@[extern "nerodia_py_object_get_attr", view_method]
public opaque getAttr
  (self : @& PyObject) (name : @& PyStr) : CPyIO PyObject

/--
Returns the attribute {lean}`name` on {lean}`self`.

This is equivalent to the Python expression {lit}`getattr(self, name)`.
-/
@[extern "nerodia_py_object_get_attr_by_string", view_method]
public opaque getAttrByString
  (self : @& PyObject) (name : @& String) : CPyIO PyObject

/--
Sets the attribute {lean}`name` on {lean}`self` to {lean}`val`.

This is equivalent to the Python expression {lit}`setattr(self, name, val)`.
-/
@[extern "nerodia_py_object_set_attr", view_method]
public opaque setAttr
  (self : @& PyObject) (name : @& PyStr) (val : @& PyObject) : CPyUnitIO

/--
Sets the attribute {lean}`name` on {lean}`self` to {lean}`val`.

This is equivalent to the Python expression {lit}`setattr(self, name, val)`.
-/
@[extern "nerodia_py_object_set_attr_by_string", view_method]
public opaque setAttrByString
  (self : @& PyObject) (name : @& String) (val : @& PyObject) : CPyUnitIO

/-! ## Containers -/

/--
Returns the length of {lean}`self`, or a negative value if an exception was raised.

**Safety:** Users must ensure a Python context exists and handle a raised exception.
-/
@[extern "nerodia_py_object_len"]
opaque lenUnsafe (self : @& PyObject) : BaseIO ISize

open Internal in
/--
Returns the length of {lean}`self` as a Lean {name}`USize`.

This is equivalent to the Python expression {lit}`len(self)`.
-/
@[inline, view_method]
public def ulen (self : PyObject) : PyIO USize := do
  let n ← self.lenUnsafe
  Runtime.hold (← getPyThreadCtxUnsafe)
  if n < 0 then .failureUnsafe else return n.toUSize

/--
Returns the length of {lean}`self` as a Lean {name}`Nat`.

This is equivalent to the Python expression {lit}`len(self)`.
-/
@[inline, view_method]
public def len (self : PyObject) : PyIO Nat :=
  return (← self.ulen).toNat

/--
Returns {lean}`1` if {lean}`self` contains {lean}`item`, {lean}`0` if it does not,
or a negative value if an exception was raised.

**Safety:** Users must ensure a Python context exists and handle a raised exception.
-/
@[extern "nerodia_py_object_contains"]
opaque containsUnsafe (self : @& PyObject) (item : @& PyObject) : BaseIO Int32

open Internal in
/--
Returns whether {lean}`self` contains {lean}`item`.

This is equivalent to the Python expression {lit}`item in self`.
-/
@[inline, view_method]
public def contains (self : PyObject) (item : PyObject) : PyIO Bool := do
  let r ← self.containsUnsafe item
  Runtime.hold (← getPyThreadCtxUnsafe)
  if r < 0 then .failureUnsafe else return r != 0

/--
Returns the item of {lean}`self` at {lean}`key`.

This is equivalent to the Python expression {lit}`self[key]`.
-/
@[extern "nerodia_py_object_get_item", view_method]
public opaque getItem
  (self : @& PyObject) (key : @& PyObject) : CPyIO PyObject

/--
Sets the item of {lean}`self` at {lean}`key` to {lean}`val`.

This is equivalent to the Python statement {lit}`self[key] = val`.
-/
@[extern "nerodia_py_object_set_item", view_method]
public opaque setItem
  (self : @& PyObject) (key : @& PyObject) (val : @& PyObject) : CPyUnitIO

/--
Deletes the item of {lean}`self` at {lean}`key`.

This is equivalent to the Python statement {lit}`del self[key]`.
-/
@[extern "nerodia_py_object_del_item", view_method]
public opaque delItem
  (self : @& PyObject) (key : @& PyObject) : CPyUnitIO

/-! ## Iterators -/

/--
Returns an iterator over {lean}`self`.

This is equivalent to the Python expression {lit}`iter(self)`.
-/
@[extern "nerodia_py_object_iter", view_method]
public opaque iter (self : @& PyObject) : CPyIO PyIterator

/--
Returns an asynchronous iterator over {lean}`self`.

This is equivalent to the Python expression {lit}`aiter(self)`.
-/
@[extern "nerodia_py_object_aiter", view_method]
public opaque aiter (self : @& PyObject) : CPyIO PyAsyncIterator

/-! ## Buffers -/

/--
Returns the bytes {lean}`self` exposes through the buffer interface
as a Lean {lean}`ByteArray`, or {lean}`none` if an exception was raised.

**Safety:** Users must ensure a Python context exists and handle a raised exception.
-/
@[extern "nerodia_py_object_get_buffer_as_byte_array"]
opaque getBufferAsByteArrayUnsafe (self : @& PyObject) : BaseIO (Option ByteArray)

open Internal in
/--
Returns the bytes {lean}`self` exposes through the buffer interface
as a Lean {lean}`ByteArray`.

Raises a {lean}`PyTypeError` if {lean}`self` does not support the buffer interface.
-/
@[view_method]
public opaque getBufferAsByteArray (self : @& PyObject) : PyIO ByteArray := .ofPyBaseIOUnsafe do
  let a? ← self.getBufferAsByteArrayUnsafe
  Runtime.hold (← Internal.getPyThreadCtxUnsafe)
  return a?

/-! ## Function Calls -/

/--
Calls {lean}`self` with the positional arguments {lean}`args`
and the keyword arguments {lean}`kwargs`.

This is equivalent to the Python expression {lit}`self(*args, **kwargs)`.
-/
@[extern "nerodia_py_object_call", view_method]
public opaque call
  (self : @& PyObject) (args : @& PyTuple) (kwargs : @& PyDict) : CPyIO PyObject

/--
Calls {lean}`self` with no arguments.

This is equivalent to the Python expression {lit}`self()`.
-/
@[extern "nerodia_py_object_call0", view_method]
public opaque call0 (self : @& PyObject) : CPyIO PyObject

/--
Calls {lean}`self` with a single argument, {lean}`arg`.

This is equivalent to the Python expression {lit}`self(arg)`.
-/
@[extern "nerodia_py_object_call1", view_method]
public opaque call1 (self : @& PyObject) (arg : @& PyObject) : CPyIO PyObject
