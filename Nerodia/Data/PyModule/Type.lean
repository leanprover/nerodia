/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.Py.Basic
import Nerodia.Data.Typing.KindHint

namespace Nerodia

open Internal in
/--
The ultimate base class of Python modules, [{lit}`types.ModuleType`][1].

[1]: https://docs.python.org/3/library/types.html#types.ModuleType
-/
public def Typing.moduleType : Typing :=
  .kind .module
  deriving NonemptyPy

export Typing (moduleType)

@[inherit_doc Typing.moduleType, inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.moduleType : TypeExpr :=
  ⟨"ModuleType"⟩

public instance : CoeDep Typing moduleType TypeExpr := ⟨.moduleType⟩
public instance : ToTypeExpr moduleType := ⟨moduleType⟩

/-- A Python module object. That is, an instance of {lit}`types.ModuleType`. -/
public abbrev PyModule := Py moduleType

public instance : ViewPy moduleType PyModule := ⟨rfl⟩
