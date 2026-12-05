/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.Typing.Promotable

namespace Nerodia

/--
The Python constant, [{lit}`None`][1].

[1]: https://docs.python.org/3/builtins/constants.html#None
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.none : TypeExpr :=
  ⟨"None"⟩

public instance : CoeDep (Option α) none TypeExpr := ⟨.none⟩

noncomputable opaque PyEnvironment.noneAddr (env : PyEnvironment) : Addr

open Internal in
noncomputable def PyEnvironment.noneObj (env : @& PyEnvironment) : PyObject :=
  .ofModel {env, addr := env.noneAddr, hint := .none}

open Internal in
@[inherit_doc TypeExpr.none]
public protected def Typing.none : Typing :=
  ofFn fun o => o.toModel.toInnerModel = o.toModel.env.noneObj.toModel.toInnerModel

public instance : CoeDep (Option α) none Typing := ⟨.none⟩
public instance : ToTypeExpr none := ⟨none⟩

theorem PyEnvironment.noneObj_hasTyping {env} : noneObj env ⦂ none := by
  simp [PyEnvironment.noneObj, Typing.none]

/-- A Python {lit}`None` constant. -/
public abbrev PyNone := Py none

public instance : ViewPy none PyNone := ⟨rfl⟩

public noncomputable def Internal.Nerodia.PyEnvironment.noneCore (env : @& PyEnvironment) : PyNone :=
  .ofPyObject env.noneObj env.noneObj_hasTyping

public instance : NonemptyPy none :=
  ⟨Internal.Nerodia.PyEnvironment.noneCore Classical.ofNonempty⟩

public def Typing.optional (T : Typing) : Typing :=
  T ∪ none
  deriving NonemptyPy

@[simp, grind _=_] public theorem Typing.optional_eq_union_none :
  optional T = T ∪ none := by rfl

public instance : PromotableRtl (T ∪ none) (.optional T) := ⟨by rfl⟩
public instance : PromotableLtr (.optional T) (T ∪ none) := ⟨by rfl⟩

public instance [ToTypeExpr T] : ToTypeExpr (.optional T) where
  toTypeExpr := .optional (ToTypeExpr.toTypeExpr T)
