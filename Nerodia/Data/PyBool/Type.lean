/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.PyInt.Type
public import Nerodia.Data.Typing.Promotable
import Nerodia.Data.Typing.KindHint

/-! # Boolean Type Definitions -/

namespace Nerodia

public abbrev PyBoolView (α : Type u) := α

/-! ## False -/

/--
The Python boolean literal, [{lit}`False`][1].

[1]: https://docs.python.org/3/builtins/constants.html#False
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.false : TypeExpr :=
  ⟨"Literal[False]"⟩

public instance : CoeDep Bool false TypeExpr := ⟨.false⟩

noncomputable opaque PyEnvironment.falseAddr (env : PyEnvironment) : Addr

open Internal in
noncomputable def PyEnvironment.falseObj (env : @& PyEnvironment) : PyObject :=
  .ofModel {env, addr := env.falseAddr, kind := .int, hint := .false}

open Internal in
@[inherit_doc TypeExpr.false]
public protected def Typing.false : Typing :=
  ofFn fun o => o.toModel.toInnerModel = o.toModel.env.falseObj.toModel.toInnerModel

public instance : CoeDep Bool false Typing := ⟨.false⟩
public instance : ToTypeExpr false := ⟨false⟩

theorem PyEnvironment.falseObj_hasTyping {env} : falseObj env ⦂ false := by
  simp [PyEnvironment.falseObj, Typing.false]

/-- A Python {lit}`False` constant. -/
public abbrev PyFalse := PyBoolView <| Py false

public instance : ViewPy false PyFalse := ⟨rfl⟩

public noncomputable def Internal.Nerodia.PyEnvironment.falseCore (env : @& PyEnvironment) : PyFalse :=
  .ofPyObject env.falseObj env.falseObj_hasTyping

public instance : NonemptyPy false :=
  ⟨Internal.Nerodia.PyEnvironment.falseCore Classical.ofNonempty⟩

/-! ## True -/

/--
The Python boolean literal, [{lit}`True`][1].

[1]: https://docs.python.org/3/builtins/constants.html#True
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.true : TypeExpr :=
  ⟨"Literal[True]"⟩

public instance : CoeDep Bool true TypeExpr := ⟨.true⟩

noncomputable opaque PyEnvironment.trueAddr (env : PyEnvironment) : Addr

open Internal in
noncomputable def PyEnvironment.trueObj (env : @& PyEnvironment) : PyObject :=
  .ofModel {env, addr := env.trueAddr, kind := .int, hint := .true}

open Internal in
@[inherit_doc TypeExpr.true]
public protected def Typing.true : Typing :=
  ofFn fun o => o.toModel.toInnerModel = o.toModel.env.trueObj.toModel.toInnerModel

public instance : CoeDep Bool true Typing := ⟨.true⟩
public instance : ToTypeExpr true := ⟨true⟩

theorem PyEnvironment.trueObj_hasTyping {env} : trueObj env ⦂ true := by
  simp [PyEnvironment.trueObj, Typing.true]

/-- A Python {lit}`True` constant. -/
public abbrev PyTrue := PyBoolView <| Py true

public instance : ViewPy true PyTrue := ⟨rfl⟩

public noncomputable def Internal.Nerodia.PyEnvironment.trueCore (env : @& PyEnvironment) : PyTrue :=
  .ofPyObject env.trueObj env.trueObj_hasTyping

public instance : NonemptyPy true :=
  ⟨Internal.Nerodia.PyEnvironment.trueCore Classical.ofNonempty⟩

/-! ## bool -/

/--
The Python boolean type, [{lit}`bool`][1].

[1]: https://docs.python.org/3/library/functions.html#bool
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.bool : TypeExpr :=
  ⟨"bool"⟩

open Internal in
@[inherit_doc TypeExpr.bool]
public def Typing.bool : Typing :=
  false ∪ true
  deriving NonemptyPy

export Typing (bool)

public instance : CoeDep Typing bool TypeExpr := ⟨.bool⟩
public instance : ToTypeExpr bool := ⟨bool⟩

namespace Typing

@[grind _=_] public theorem bool_eq_false_union_true :
  Typing.bool = .false ∪ .true := by rfl

theorem false_subset_bool : Typing.false ⊆ bool := by
  simp [bool_eq_false_union_true, Subset.union_left]

public instance : PromotableB bool false := ⟨false_subset_bool⟩

theorem true_subset_bool : Typing.true ⊆ bool := by
  simp [bool_eq_false_union_true, Subset.union_right]

public instance : PromotableB bool true := ⟨true_subset_bool⟩

open Typing PyEnvironment Internal Nerodia in
theorem bool_subset_int : Typing.bool ⊆ int := by
  simp only [bool_eq_false_union_true, subset_iff_forall, union_iff_or]
  intro o
  simp only [Typing.int_eq_kind, PyObject.hasTyping_kind_iff, Typing.false, Typing.true, ofFn_iff]
  simp only [falseObj, trueObj, PyObject.toModel_ofModel]
  rintro (h | h) <;> rw [h]

public instance : PromotableB int bool := ⟨bool_subset_int⟩

end Typing

/-- A Python boolean object. That is, an instance of {lit}`bool`. -/
public abbrev PyBool := Py bool

public instance : ViewPy bool PyBool := ⟨rfl⟩

/-- Equips {lean}`α` with the dot notation methods of a {lean}`PyBool`. -/
add_decl_doc PyBoolView

/-- Shorthand for {lean}`ToPy bool α` -/
public abbrev ToPyBool := ToPy bool

namespace PyBoolView

@[inline] public def toPyBool
  [ToPyBool α] (self : PyBoolView α)
: PyBool := toPy self

@[simp, grind =]
public theorem toPyBool_eq_toPy
  [ToPyBool α] (self : PyBoolView α)
: self.toPyBool = toPy (α := α) self := by rfl

public instance [ToPyBool α] :
  CoeOut (PyBoolView α) PyBool := ⟨toPyBool⟩

end PyBoolView
