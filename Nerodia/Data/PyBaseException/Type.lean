/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.IsPy
public import Nerodia.Data.Typing.KindHint

namespace Nerodia

open Internal in
/--
The ultimate base class of Python exceptions, [{lit}`BaseException`][1].

[1]: https://docs.python.org/3/library/exceptions.html#BaseException
-/
public def Typing.baseException : Typing :=
  .kind .baseException
  deriving NonemptyPy

export Typing (baseException)

open Internal in
public theorem Internal.Nerodia.Typing.baseException_eq_kind :
  Typing.baseException = .kind .baseException := by rfl

@[inherit_doc Typing.baseException, inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.baseException : TypeExpr :=
  ⟨"BaseException"⟩

public instance : CoeDep Typing baseException TypeExpr := ⟨.baseException⟩
public instance : ToTypeExpr baseException := ⟨baseException⟩

/-- A Python base exception object. That is, an instance of {lit}`BaseException`. -/
public abbrev PyBaseException := Py baseException

public instance : ViewPy baseException PyBaseException := ⟨rfl⟩

/--
{lean}`IsPyBaseException α` holds if {lean}`α` is a
managed typed Python exception pointer.

{given -show}`T : Typing`
That is, {lean}`α` is {lean}`Py T` for some typing {lean}`T` such that
{lean}`T ⊆ baseException`.
-/
public abbrev IsPyBaseException := Internal.IsPy baseException

public instance [h : IsPyBaseException α] : IsPyObject α :=
  Internal.isPy_of_isPy (h := h)

/-- Shorthand for {lean}`ToPy baseException α` -/
public abbrev ToPyBaseException := ToPy baseException

/-- Equips {lean}`α` with the dot notation methods of a {lean}`PyBaseException`. -/
public abbrev PyBaseExceptionView (α : Type u) := α

namespace PyBaseExceptionView

@[inline] public def toPyBaseException
  [ToPyBaseException α] (self : PyBaseExceptionView α)
: PyBaseException := toPy self

@[simp, grind =]
public theorem toPyBaseException_eq_toPy
  [ToPyBaseException α] (self : PyBaseExceptionView α)
: self.toPyBaseException = toPy (α := α) self := by rfl

public instance [ToPyBaseException α] :
  CoeOut (PyBaseExceptionView α) PyBaseException := ⟨toPyBaseException⟩

end PyBaseExceptionView
