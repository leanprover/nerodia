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
The Python floating-point type, [{lit}`float`][1].

[1]: https://docs.python.org/3/library/functions.html#float
-/
public def Typing.float : Typing :=
  .kind .float
  deriving NonemptyPy

export Typing (float)

/--
The {lit}`float` type expression.

In Python, this is [a special case][1] which accepts instances of
both {lit}`int` and {lit}`float`. Thus, it is semantically equivalent
to {lit}`int | float`. Stylistically, Nerodia prefers to use {lit}`int | float`
for argument types and {lit}`float` for return types to clarify what is
accepted or returned.

[1]: https://typing.python.org/en/latest/spec/special-types.html#special-cases-for-float-and-complex
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.float : TypeExpr :=
  ⟨"float"⟩

public instance : CoeDep Typing float TypeExpr := ⟨.float⟩
public instance : ToTypeExpr float := ⟨float⟩

/-- A Python float object. That is, an instance of {lit}`float`. -/
public abbrev PyFloat := Py float

public instance : ViewPy float PyFloat := ⟨rfl⟩
