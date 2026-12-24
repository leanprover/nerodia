/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.Typing.Promotable

/-! # IsPy -/

namespace Nerodia

/--
{lean}`IsPy α` holds if {lean}`α` is a type represented at runtime
by a managed Python object pointer.
-/
public class inductive IsPy : (α : Type) → Prop
| private of_py {T} : IsPy (Py T)
| private of_raw : IsPy Internal.Py.Raw

public instance : IsPy (Py T) := .of_py

namespace Internal

public instance : IsPy Py.Raw := .of_raw

/--
{given -show}`U : Typing`
{lean}`Internal.IsPy T α` holds if {lean}`α` is {lean}`Py U` for
some typing {lean}`U` such that {lean}`U ⊆ T`.
-/
public protected class IsPy (T : Typing) (α : Type) : Prop where
  private of_exists_eq ::
    private exists_eq : ∃ A, α = Py A ∧ A ⊆ T

public instance [Promotable T U] : Internal.IsPy T (Py U) where
  exists_eq := ⟨U, rfl, Promotable.infer⟩

public theorem isPy_of_isPy
  [Promotable T U] [h : Internal.IsPy U α]
: Internal.IsPy T α :=
  have ⟨A, h_eq, h_subset⟩ := h.exists_eq
  ⟨⟨A, h_eq, h_subset.trans Promotable.infer⟩⟩

end Internal

/--
{given -show}`T : Typing`
{lean}`IsPyObject α` holds if {lean}`α` is a managed typed Python object pointer.
That is, {lean}`α` is {lean}`Py T` for some typing {lean}`T`.
-/
public abbrev IsPyObject := Internal.IsPy object

attribute [deprecated IsPyObject (since := "2026-12-24")] IsPy
