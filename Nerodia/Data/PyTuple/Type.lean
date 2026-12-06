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
The Python type of immutable sequences, [{lit}`tuple`][1].

[1]: https://docs.python.org/3/library/stdtypes.html#tuples
-/
public def Typing.tuple : Typing :=
  .kind .tuple
  deriving NonemptyPy

export Typing (tuple)

@[inherit_doc Typing.tuple, inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.tuple : TypeExpr :=
  ⟨"tuple"⟩

public instance : CoeDep Typing tuple TypeExpr := ⟨.tuple⟩
public instance : ToTypeExpr tuple := ⟨tuple⟩

/-- A Python tuple object. That is, an instance of {lit}`tuple`. -/
public abbrev PyTuple := Py tuple

public instance : ViewPy tuple PyTuple := ⟨rfl⟩
