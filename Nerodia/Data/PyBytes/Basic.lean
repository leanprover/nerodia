/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.Codec
public import Nerodia.Data.PyBytes.Type
public import Nerodia.Data.PyStr.Type
public import Nerodia.Control.CPyIO

namespace Nerodia

open Classical in
/-- Returns whether {lean}`self` is an instance of {lit}`bytes`. -/
@[extern "nerodia_py_object_is_bytes_instance"]
def PyObject.isBytesInstance (self : @& PyObject) : Bool :=
  self ⦂ bytes

open PyObject in
public instance : DecidablePy bytes := private_decl%
  (Internal.decPy isBytesInstance (by simp [isBytesInstance]))

/-- Creates a Python {lit}`bytes` object from a Lean {name}`ByteArray`. -/
@[extern "nerodia_mk_py_bytes"]
public opaque mkPyBytes (s : @& ByteArray) : CPyIO PyBytes

namespace PyBytes

-- This function is pure because the bytes data of instances of `bytes` is immutable.
@[extern "nerodia_py_bytes_to_byte_array"]
opaque toByteArray' (self : @& PyBytes) : {bs : ByteArray // bs.size < USize.size} :=
  ⟨.empty, USize.size_pos⟩

/--
Returns the bytes of {lean}`self` as a Lean {lean}`ByteArray`.

This directly reads the internal storage of the {lit}`bytes`.
-/
@[inline] public def toByteArray (self : @& PyBytes) : ByteArray :=
  self.toByteArray'.val

theorem size_toByteArray_lt : (toByteArray self).size < USize.size :=
  self.toByteArray'.property

/--
Returns the length of the byte data of {lean}`self` as a Lean {name}`USize`.

This is equivalent to the Python expression {lit}`bytes.__len__(self)`.
-/
@[extern "nerodia_py_bytes_usize"]
public def usize (self : @& PyBytes) : USize :=
  self.toByteArray.usize

@[simp, grind =]
public theorem usize_eq : usize bs = bs.toByteArray.usize := by rfl

@[inline] public def sizeImpl (self : @& PyBytes) : Nat :=
  self.usize.toNat

/--
Returns the length of the byte data of {lean}`self` as a Lean {name}`Nat`.

This is equivalent to the Python expression {lit}`bytes.__len__(self)`.
-/
@[implemented_by sizeImpl]
public def size (self : @& PyBytes) : Nat :=
  self.toByteArray.size

@[simp, grind =]
public theorem size_eq : size bs = bs.toByteArray.size := by rfl

/--
Returns the byte at {lean}`i` in the byte data of {lean}`self`.

This is equivalent to the Python expression {lit}`bytes.__getitem__(self, i)`.
-/
@[extern "nerodia_py_bytes_uget"]
public def uget
  (self : @& PyBytes) (i : USize) (h : i.toNat < self.size := by get_elem_tactic)
: UInt8 := self.toByteArray.uget i h

@[simp, grind =]
public theorem uget_eq {bs : PyBytes} {i : USize} (h : i.toNat < bs.size) :
  bs.uget i h = bs.toByteArray[i.toNat]'(size_eq ▸ h) := by rfl

public def get
  (self : @& PyBytes) (i : @& Nat) (h : i < self.size := by get_elem_tactic)
: UInt8 := self.toByteArray[i]

@[simp, grind =]
public theorem get_eq {bs : PyBytes} {i : Nat} (h : i < bs.size) :
  bs.get i h = bs.toByteArray[i]'(size_eq ▸ h) := by rfl

end PyBytes

namespace Internal.Nerodia.PyBytes

@[inline] public def getImpl (self : @& PyBytes) (i : @& Nat) (h : i < self.size) : UInt8 :=
  self.uget i.toUSize (Nat.lt_of_le_of_lt (Nat.mod_le ..) h)

@[csimp] public theorem get_eq_getImpl : @PyBytes.get = @getImpl := by
  funext self i h
  have h_lt : i < USize.size := Nat.lt_trans h PyBytes.size_toByteArray_lt
  have h_eq : i.toUSize.toNat = i := Nat.mod_eq_of_lt h_lt
  simp [getImpl, h_eq]

end Internal.Nerodia.PyBytes

namespace PyBytes

public instance : GetElem PyBytes Nat UInt8 fun bs i => i < bs.size where
  getElem bs i h := bs.get i h

public instance : GetElem PyBytes USize UInt8 fun bs i => i.toNat < bs.size where
  getElem bs i h := bs.uget i h

@[simp, grind =]
public theorem getElem_eq {bs : PyBytes} {i : Nat} (h : i < bs.size) :
  bs[i] = bs.toByteArray[i]'(size_eq ▸ h) := by rfl

@[simp, grind =]
public theorem ugetElem_eq {bs : PyBytes} {i : USize} (h : i.toNat < bs.size) :
  bs[i] = bs.toByteArray[i.toNat]'(size_eq ▸ h) := by rfl

/--
Returns the byte at {lean}`i` in the byte data of {lean}`self`.
Usually written as {lean}`self[i]`.

This is equivalent to the Python expression {lit}`bytes.__getitem__(self, i)`.
-/
add_decl_doc get

/--
Decodes the byte data of {lean}`self` into a string.

This is equivalent to the Python {lit}`bytes.decode(self, encoding, errors)`.
-/
@[extern "nerodia_py_bytes_decode"]
public opaque decode (self : @& PyBytes)
  (encoding : @& CodecEncoding) (errors : @& CodecErrors := .strict) : CPyIO PyStr

/--
Decodes the byte data of {lean}`self` as a UTF-8-encoded string.

This is equivalent to {lean}`self.decode .utf8 .strict`.
-/
@[inline]
public def decodeUTF8 (self : @& PyBytes) : CPyIO PyStr :=
  self.decode .utf8 .strict

@[simp, grind =]
public theorem decodeUTF8_eq_decode {bs : PyBytes} :
  bs.decodeUTF8 = bs.decode .utf8 .strict
:= by rfl
