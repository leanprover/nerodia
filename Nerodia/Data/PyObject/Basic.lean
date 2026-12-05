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

/-! ## Function Calls -/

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
