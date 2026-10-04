/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.TypeExpr
public import Nerodia.Data.Py.Raw.Type

/-! # Typings -/

namespace Nerodia

/--
A typing predicate for Python objects.

This is the propositional equivalent of a Python type expression.
However, it can express more complex types (e.g., intersections) than Python's
base type system and is thus closer in power to the type system of Python's
more advanced type checkers (e.g., [{lit}`ty`][1]).

[1]: https://github.com/astral-sh/ty
-/
@[irreducible, expose] -- for codegen
public def Typing : Type :=
  Internal.Py.Raw → Prop

/--
Associates a Python type expression with a Nerodia type predicate.

This class is used by the Nerodia compiler to generate Python type annotations.
For this to work, all instances must be publicly reducible to {lean}`String`.
Thus, definitions they use must be marked {attr}`@[expose]`.
-/
public class ToTypeExpr (T : Typing) where
  toTypeExpr : TypeExpr

namespace Typing
export ToTypeExpr (toTypeExpr)
end Typing

public class ToTypeExprs (Ts : List Typing) where
  toTypeExprs (init : Array TypeExpr) : Array TypeExpr

public instance : ToTypeExprs [] := ⟨(·)⟩

public instance [ToTypeExpr T] [ToTypeExprs Ts] : ToTypeExprs (T :: Ts) where
  toTypeExprs init := ToTypeExprs.toTypeExprs Ts (init.push T.toTypeExpr)

set_option linter.deprecated false in
/--
Auxiliary type used for values representing a static Python constant.

Similar to {lean}`Lean.Parser.Category`, definitions of this type have no
content, they simply reserve names that can be coerced into other types (e.g.,
{lean}`TypeExpr` or {lean}`Typing`) via {lean}`CoeDep`.

**Users of Nerodia should not define values of this type themselves.**
-/
@[deprecated "Deprecated without replacement." (since := "2026-12-04")]
public structure Constant where
  private mk ::
    private val : NonScalar
    deriving Inhabited

unseal Typing in
public def Internal.Py.Raw.HasTyping (T : Typing) (o : Py.Raw) : Prop :=
  T o

unseal Typing in
public theorem Internal.Py.Raw.HasTyping.ext
  {T U : Typing} (h : ∀ o, HasTyping T o ↔ HasTyping U o) : T = U
:= funext fun o => propext (h o)

unseal Typing in
public def Internal.Nerodia.Typing.ofRawFn (p : Py.Raw → Prop) : Typing :=
  p

unseal Typing in
open Internal in
public theorem Internal.Py.Raw.HasTyping.ofRawFn_iff :
  HasTyping (.ofRawFn p) o ↔ p o
:= Iff.intro id id

/-! ## object -/

open Internal in
/--
The ultimate Python base class, [{lit}`object`][1].

This is the top (⊤) element of the set of typings.

[1]: https://docs.python.org/3/library/functions.html#object
-/
public def Typing.object : Typing :=
  .ofRawFn fun _ => True

export Typing (object)

@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.object : TypeExpr :=
  ⟨"object"⟩

public instance : CoeDep Typing object TypeExpr := ⟨.object⟩
public instance : ToTypeExpr object := ⟨object⟩

open Internal Nerodia in
public theorem Internal.Py.Raw.HasTyping.object : HasTyping .object o := by
  simp [Typing.object, Typing.ofRawFn, HasTyping]
