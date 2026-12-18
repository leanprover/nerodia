/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.Codec
public import Nerodia.Data.PyStr.Type
public import Nerodia.Data.PyBytes.Type
public import Nerodia.Control.CPyIO
meta import Nerodia.Internal.ViewMethod

namespace Nerodia

open Classical in
/-- Returns whether {lean}`self` is an instance of {lit}`str`. -/
@[extern "nerodia_py_object_is_str_instance"]
def PyObject.isStrInstance (self : @& PyObject) : Bool :=
  self ⦂ str

open PyObject in
public instance : DecidablePy str := private_decl%
  (Internal.decPy isStrInstance (by simp [isStrInstance]))

/-- Creates a Python string from a Lean string. -/
@[extern "nerodia_mk_py_str"]
public opaque mkPyStr (s : @& String) : CPyIO PyStr

/-- Decodes a Lean {name}`ByteArray` into a Python string. -/
@[extern "nerodia_decode"]
public opaque decode (bytes : @& ByteArray)
  (encoding : @& CodecEncoding) (errors : @& CodecErrors := .strict) : CPyIO PyStr

namespace PyStr

/--
Returns the UTF8-encoded value of {lean}`self` as a Lean {lean}`String`.

If the string contains lone surrogates (and is thus not valid UTF-8),
they will be replaced with `�` (U+FFFD, the official Unicode replacement
character), following Lean's standard lossy encoding.
-/
-- This function is pure because the string data of instances of `str` is immutable.
@[extern "nerodia_py_str_to_string"]
public opaque toString (self : @& PyStr) : String

public instance : ToString PyStr := ⟨PyStr.toString⟩

/--
Returns the string encoded as bytes.

This is equivalent to the Python {lit}`str.encode(self, encoding, errors)`.
-/
@[extern "nerodia_py_str_encode"]
public opaque encode (self : @& PyStr)
  (encoding : @& CodecEncoding) (errors : @& CodecErrors := .strict) : CPyIO PyBytes

/--
Returns the UTF-8-encoded value of the string as bytes.

This is equivalent to {lean}`self.encode .utf8 .strict` but more efficient.
-/
@[extern "nerodia_py_str_encode_utf8"]
public def encodeUTF8 (self : @& PyStr) : CPyIO PyBytes :=
  self.encode .utf8 .strict

/--
Decodes the bytes-like object {lean}`obj` into a string.

This is equivalent to the Python {lit}`str(obj, encoding, errors)`.
-/
@[extern "nerodia_py_str_decode"]
public opaque decode (obj : @& PyObject)
  (encoding : @& CodecEncoding) (errors : @& CodecErrors := .strict) : CPyIO PyStr

/--
Decodes the bytes-like object {lean}`obj` as a UTF-8-encoded string.

This is equivalent to {lean}`PyStr.decode obj .utf8 .strict`.
-/
@[inline]
public def decodeUTF8 (obj : @& PyObject) : CPyIO PyStr :=
  decode obj .utf8 .strict

@[simp, grind =]
public theorem decodeUTF8_eq_decode :
  decodeUTF8 o = decode o .utf8 .strict
:= by rfl
