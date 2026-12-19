/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.Py.Basic
public import Nerodia.Data.Typing.Promotable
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

namespace Internal.Nerodia

open Internal

@[inline, irreducible]  -- for Nerodia compiler reduction
public def TypeExpr.listOf (expr : TypeExpr) : TypeExpr :=
  ⟨s!"list[{expr}]"⟩

instance : NonemptyPy (list ∩ typeHint ty) :=
  .intro (.withTypeHint ty (.ofKind .list)) <| by
    simp [Typing.inter_iff_and, list]

public def Typing.listOf (expr : TypeExpr) : Typing :=
  list ∩ typeHint (.listOf expr)
  deriving NonemptyPy, PromotableRtl list, PromotableRtl (typeHint (.listOf expr))

public instance : ToTypeExpr (.listOf T) := ⟨.listOf T⟩
