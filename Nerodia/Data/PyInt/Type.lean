/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.Typing.KindHint

namespace Nerodia

open Internal in
/--
The Python integer type, [{lit}`int`][1].

[1]: https://docs.python.org/3/library/functions.html#int
-/
public def Typing.int : Typing :=
  .kind .int
  deriving NonemptyPy

export Typing (int)

open Internal in
public theorem Internal.Nerodia.Typing.int_eq_kind :
  Typing.int = .kind .int := by rfl

@[inherit_doc Typing.int, inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.int : TypeExpr :=
  ⟨"int"⟩

public instance : CoeDep Typing int TypeExpr := ⟨.int⟩
public instance : ToTypeExpr int := ⟨int⟩

/-- A Python long object. That is, an instance of {lit}`int`. -/
public abbrev PyInt := Py int

public instance : ViewPy int PyInt := ⟨rfl⟩
