/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Nerodia.Data.Py.Basic

namespace Nerodia

/--
The Python type of the {lit}`Ellipsis` constant, [{lit}`types.EllipsisType`][1].

[1]: https://docs.python.org/3/library/types.html#types.EllipsisType
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.ellipsisType : TypeExpr :=
  ⟨"EllipsisType"⟩

noncomputable opaque PyEnvironment.ellipsisAddr (env : PyEnvironment) : Addr

open Internal in
noncomputable def PyEnvironment.ellipsisObj (env : @& PyEnvironment) : PyObject :=
  .ofModel {env, addr := env.ellipsisAddr, hint := .ellipsisType}

open Internal in
@[inherit_doc TypeExpr.ellipsisType]
public def Typing.ellipsisType : Typing :=
  ofFn fun o => o.toModel.toInnerModel = o.toModel.env.ellipsisObj.toModel.toInnerModel

export Typing (ellipsisType)

public instance : CoeDep Typing ellipsisType TypeExpr := ⟨.ellipsisType⟩
public instance : ToTypeExpr ellipsisType := ⟨ellipsisType⟩

theorem PyEnvironment.ellipsisObj_hasTyping {env} : ellipsisObj env ⦂ ellipsisType := by
  simp [PyEnvironment.ellipsisObj, Typing.ellipsisType]

/-- A Python {lit}`Ellipsis` constant. That is, the instance of {lit}`types.EllipsisType`. -/
public abbrev PyEllipsis := Py ellipsisType

public instance : ViewPy ellipsisType PyEllipsis := ⟨rfl⟩

public noncomputable def Internal.Nerodia.PyEnvironment.ellipsisCore (env : @& PyEnvironment) : PyEllipsis :=
  .ofPyObject env.ellipsisObj env.ellipsisObj_hasTyping

public instance : NonemptyPy ellipsisType :=
  ⟨Internal.Nerodia.PyEnvironment.ellipsisCore Classical.ofNonempty⟩
