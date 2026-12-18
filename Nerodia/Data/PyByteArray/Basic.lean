/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Nerodia.Data.Codec
public import Nerodia.Data.PyByteArray.Type
public import Nerodia.Data.PyStr.Type
public import Nerodia.Control.CPyIO

namespace Nerodia

open Classical in
/-- Returns whether {lean}`self` is an instance of {lit}`bytearray`. -/
@[extern "nerodia_py_object_is_byte_array_instance"]
def PyObject.isByteArrayInstance (self : @& PyObject) : Bool :=
  self ⦂ bytearray

open PyObject in
public instance : DecidablePy bytearray := private_decl%
  (Internal.decPy isByteArrayInstance (by simp [isByteArrayInstance]))

/-- Creates a Python {lit}`bytearray` object from a Lean {name}`ByteArray`. -/
@[extern "nerodia_mk_py_byte_array"]
public opaque mkPyByteArray (s : @& ByteArray) : CPyIO PyByteArray

namespace PyByteArray

/--
Returns the current bytes of {lean}`self` as a Lean {lean}`ByteArray`.

**Safety:** Users must ensure a Python context exists.
-/
@[extern "nerodia_py_byte_array_get_byte_array"]
opaque getByteArrayUnsafe (self : @& PyByteArray) : BaseIO ByteArray

/--
Returns the current bytes of {lean}`self` as a Lean {lean}`ByteArray`.

This directly reads the internal storage of the {lit}`bytearray`.
-/
@[inline]
public def getByteArray (self : PyByteArray) : PyBaseIO ByteArray := do
  let bs ← self.getByteArrayUnsafe
  Runtime.hold (← Internal.getPyThreadCtxUnsafe)
  return bs

/--
Returns the length of the byte data of {lean}`self` as a Lean {name}`USize`.

**Safety:** Users must ensure a Python context exists.
-/
@[extern "nerodia_py_byte_array_get_usize"]
opaque getUSizeUnsafe (self : @& PyByteArray) : BaseIO USize

/--
Returns the length of the byte data of {lean}`self` as a Lean {name}`USize`.

This is equivalent to the Python expression {lit}`bytearray.__len__(self)`.
-/
@[inline]
public def getUSize (self : PyByteArray) : PyBaseIO USize := do
  let n ← self.getUSizeUnsafe
  Runtime.hold (← Internal.getPyThreadCtxUnsafe)
  return n

/--
Returns the length of the byte data of {lean}`self` as a Lean {name}`Nat`.

This is equivalent to the Python expression {lit}`bytearray.__len__(self)`.
-/
@[inline]
public def getSize (self : PyByteArray) : PyBaseIO Nat :=
  return (← self.getUSize).toNat

/--
Returns a new {lit}`bytearray` with the bytes of {lean}`self` followed by
those of {lean}`other`.

This is equivalent to the Python expression {lit}`bytearray.__add__(self, other)`.
-/
@[extern "nerodia_py_byte_array_concat"]
public opaque concat (self : @& PyByteArray) (other : @& PyByteArray) : CPyIO PyByteArray

/--
Decodes the current bytes of {lean}`self` into a string.

This is equivalent to the Python expression
{lit}`str(bytearray.__buffer__(self, 0), encoding, errors)`.
-/
@[extern "nerodia_py_byte_array_decode"]
public opaque decode (self : @& PyByteArray)
  (encoding : @& CodecEncoding) (errors : @& CodecErrors := .strict) : CPyIO PyStr

/--
Decodes the current bytes of {lean}`self` as a UTF-8-encoded string.

This is equivalent to {lean}`self.decode .utf8 .strict`.
-/
@[inline]
public def decodeUTF8 (self : @& PyByteArray) : CPyIO PyStr :=
  self.decode .utf8 .strict

@[simp, grind =]
public theorem decodeUTF8_eq_decode {bs : PyByteArray} :
  bs.decodeUTF8 = bs.decode .utf8 .strict
:= by rfl
