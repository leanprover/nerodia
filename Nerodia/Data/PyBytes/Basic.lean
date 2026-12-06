/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.PyBytes.Type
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

/--
Returns the bytes of {lean}`self` as a Lean {lean}`ByteArray`.

This directly reads the internal storage of the {lit}`bytes`.
-/
-- This function is pure because the bytes data of instances of `bytes` is immutable.
@[extern "nerodia_py_bytes_to_byte_array"]
public opaque toByteArray (self : @& PyBytes) : ByteArray

/--
Returns the length of the byte data of {lean}`self` as a Lean {name}`USize`.

This is equivalent to the Python expression {lit}`bytes.__len__(self)`.
-/
-- This function is pure because the bytes data of instances of `bytes` is immutable.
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
