/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
import Nerodia

open Nerodia

/-- A Lean-to-Python test module. -/
py_module "testmodule"

/-- Add two integers using Lean. -/
@[py_module_fn "my_add"]
def myAdd (a b : Int) : Int :=
  a + b

@[py_module_fn]
def addBit (a : Nat) (b : Fin 2) : Nat :=
  a + b

@[py_module_fn]
def alwaysRaise : IO Empty :=
  throw <| IO.userError "alwaysRaise() called"

@[py_module_fn]
def countbytes (bs : ByteArray) : USize :=
  bs.usize

@[py_module_fn]
def encodeUTF8 (s : String) : ByteArray :=
  s.toByteArray

@[py_module_fn]
def revDict (xs : PyDict) : PyIO PyDict := do
  let ys ← PyDict.new
  for k in (← (← xs.getKeys).getArray).reverse do
    if let some v ← xs.getDictItem? k then
      ys.setDictItem k v
  return ys

@[py_module_fn]
def revList (xs : PyList) : PyIO PyList := do
  mkPyList (← xs.getArray).reverse

@[py_module_fn]
def revTuple (xs : PyTuple) : PyIO PyTuple :=
  mkPyTuple xs.toArray.reverse

@[py_module_fn]
def revInts (xs : List Int) : List Int :=
  xs.reverse

@[py_module_fn]
def rowSums (xss : Array (Array Nat)) : Array Nat :=
  xss.map (·.foldl (· + ·) 0)

@[py_module_fn]
def revVec (n : Nat) (xs : Vector String n) : Vector String n :=
  xs.reverse

@[py_module_attr]
def primes : List Nat := [2, 3, 5]

@[py_module_fn]
def tripleAdd (u8 : UInt8) (i32 : Int32) (usize : USize) : Int64 :=
  u8.toInt8.toInt64 + i32.toInt64 + usize.toUInt64.toInt64

@[py_module_fn]
def bnot (b : Bool) : Bool :=
  !b

@[py_module_fn]
def optToNat (s : Option String) : Option Nat :=
  s.bind (·.toNat?)

@[py_module_fn]
def scale (x : Float) (k : Float32) : Float :=
  x * k.toFloat

@[py_module_fn]
def narrow (x : Float) : Float32 :=
  x.toFloat32

/-- Return a standard greeting ("Olá!"). -/
@[py_module_fn]
def greet : String :=
  s!"Olá!"

/-- Return a greeting. -/
@[py_module_fn "greeting_for"]
def greetingFor (s : String) : String :=
  s!"Hello, {s}!"

/-- Return a greeting for two entities. -/
@[py_module_fn]
def greet2 (a b : String) : String :=
  s!"Hello, {a} and {b}!"

/-- The standard greeting. -/
@[py_module_attr]
def greeting : String := "Hello!"

initialize userRef : IO.Ref String ← IO.mkRef "anonymous"

/-- Sets the current user. -/
@[py_module_fn]
unsafe def setUser (s : String := "default") : BaseIO Unit := do
  userRef.set s

/-- Returns a greeting for the current user. -/
@[py_module_fn]
def greetUser : BaseIO String := do
  return s!"Hello, {← userRef.get}!"
