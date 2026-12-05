/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.Py.Basic
import Nerodia.Data.Typing.KindHint

namespace Nerodia

/--
The ultimate base class of Python types, [{lit}`type`][1].

[1]: https://docs.python.org/3/library/functions.html#type
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.type : TypeExpr :=
  ⟨"type"⟩

open Internal in
@[inherit_doc TypeExpr.type]
public def Typing.type : Typing :=
  .kind .type
  deriving NonemptyPy

export Typing (type)

public instance : CoeDep Typing type TypeExpr := ⟨.type⟩
public instance : ToTypeExpr type := ⟨type⟩

/--
A Python type object.

An instance of {lit}`type` or one of its subclasses.
Equivalently, a [{lit}`PyTypeObject`][1] pointer managed by Lean.

[1]: https://docs.python.org/3/c-api/type.html#c.PyTypeObject
-/
public abbrev PyType := Py type

public instance : ViewPy type PyType := ⟨rfl⟩
