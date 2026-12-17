/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Nerodia.Data.Py.Basic

namespace Nerodia

/--
The Python type of the {lit}`NotImplemented` constant, [{lit}`types.NotImplementedType`][1].

[1]: https://docs.python.org/3/library/types.html#types.NotImplementedType
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.notImplementedType : TypeExpr :=
  ⟨"NotImplementedType"⟩

noncomputable opaque PyEnvironment.notImplementedAddr (env : PyEnvironment) : Addr

open Internal in
noncomputable def PyEnvironment.notImplementedObj (env : @& PyEnvironment) : PyObject :=
  .ofModel {env, addr := env.notImplementedAddr, hint := .notImplementedType}

open Internal in
@[inherit_doc TypeExpr.notImplementedType]
public def Typing.notImplementedType : Typing :=
  ofFn fun o => o.toModel.toInnerModel = o.toModel.env.notImplementedObj.toModel.toInnerModel

export Typing (notImplementedType)

public instance : CoeDep Typing notImplementedType TypeExpr := ⟨.notImplementedType⟩
public instance : ToTypeExpr notImplementedType := ⟨notImplementedType⟩

theorem PyEnvironment.notImplementedObj_hasTyping {env} : notImplementedObj env ⦂ notImplementedType := by
  simp [PyEnvironment.notImplementedObj, Typing.notImplementedType]

/-- A Python {lit}`NotImplemented` constant. That is, the instance of {lit}`types.NotImplementedType`. -/
public abbrev PyNotImplemented := Py notImplementedType

public instance : ViewPy notImplementedType PyNotImplemented := ⟨rfl⟩

public noncomputable def Internal.Nerodia.PyEnvironment.notImplementedCore (env : @& PyEnvironment) : PyNotImplemented :=
  .ofPyObject env.notImplementedObj env.notImplementedObj_hasTyping

public instance : NonemptyPy notImplementedType :=
  ⟨Internal.Nerodia.PyEnvironment.notImplementedCore Classical.ofNonempty⟩
