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
The Python string type, [{lit}`str`][1].

[1]: https://docs.python.org/3/library/stdtypes.html#str
-/
public def Typing.str : Typing :=
  .kind .str
  deriving NonemptyPy

export Typing (str)

@[inherit_doc Typing.str, inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.str : TypeExpr :=
  ⟨"str"⟩

public instance : CoeDep Typing str TypeExpr := ⟨.str⟩
public instance : ToTypeExpr str := ⟨str⟩

/-- A Python unicode object. That is, an instance of {lit}`str`. -/
public abbrev PyStr := Py str

public instance : ViewPy str PyStr := ⟨rfl⟩
