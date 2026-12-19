/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Control.CPyIO

/-!
# Python-to-Lean Arguments

This module defines the type class used
to convert Python arguments to Lean objects.

This class is used by the Nerodia compiler attribute
{lit}`@[py_module_fn]`.
-/

namespace Nerodia.Internal

/-- Type class used to construct a Lean object from Python function arguments. -/
public class OfPyArg (α : Type) (T : outParam Typing) where
  /--
  Constructs a Lean object from {lean}`arg` described as {lean}`what`
  (e.g., either a function argument itself or one of its subobjects).
  -/
  ofPyArg (what : String) (arg : PyObject) : PyIO α

/-- Constructs a Lean object from a Python function argument. -/
@[inline]
public def ofPyFnArg [OfPyArg α T] (fn : String) (i : Nat) (arg : PyObject) : PyIO α :=
  OfPyArg.ofPyArg s!"{fn} argument {i}" arg
