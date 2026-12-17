/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Nerodia.Data.Py.Basic
import Nerodia.Data.Typing.KindHint

namespace Nerodia

open Internal in
/--
The Python type of mutable key-value mappings, [{lit}`dict`][1].

[1]: https://docs.python.org/3/library/stdtypes.html#mapping-types-dict
-/
public def Typing.dict : Typing :=
  .kind .dict
  deriving NonemptyPy

export Typing (dict)

@[inherit_doc Typing.dict, inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.dict : TypeExpr :=
  ⟨"dict"⟩

public instance : CoeDep Typing dict TypeExpr := ⟨.dict⟩
public instance : ToTypeExpr dict := ⟨dict⟩

/-- A Python dictionary object. That is, an instance of {lit}`dict`. -/
public abbrev PyDict := Py dict

public instance : ViewPy dict PyDict := ⟨rfl⟩
