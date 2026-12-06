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
The Python type of mutable sequences, [{lit}`list`][1].

[1]: https://docs.python.org/3/library/stdtypes.html#lists
-/
public def Typing.list : Typing :=
  .kind .list
  deriving NonemptyPy

export Typing (list)

@[inherit_doc Typing.list, inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.list : TypeExpr :=
  ⟨"list"⟩

public instance : CoeDep Typing list TypeExpr := ⟨.list⟩
public instance : ToTypeExpr list := ⟨list⟩

/-- A Python list object. That is, an instance of {lit}`list`. -/
public abbrev PyList := Py list

public instance : ViewPy list PyList := ⟨rfl⟩
