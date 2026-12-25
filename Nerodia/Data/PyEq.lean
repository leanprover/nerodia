/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.Typing.Promotable

namespace Nerodia

/-- The type of Python objects propositionally equal to {lean}`x`. -/
public def Typing.eq (x : PyObject) : Typing :=
  .ofFn (· = x)

@[simp, grind =] public theorem Typing.eq_iff : x ⦂ eq y ↔ x = y := by
  simp [eq]

public instance : NonemptyPy (.eq x) :=
  ⟨.ofPyObject x.toPyObject (by simp)⟩

public instance (x : Py T) : PromotableRtl T (.eq x) :=
  ⟨by grind⟩

/-- A Python instance propositionally equal to {lean}`x`. -/
public abbrev PyEq (x : PyObject) := Py (.eq x)

@[simp] public theorem PyEq.toPyObject_eq (x : PyEq y) : x.toPyObject = y := by
  rw [Typing.ofFn_iff.mp x.toPyObject_hasTyping]
