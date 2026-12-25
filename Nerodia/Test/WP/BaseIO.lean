/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Std.WP.Monad
public import Std.WP.Triple
import all Init.System.ST

/-! # Weakest Preconditions for {name}`BaseIO` -/

namespace Nerodia.Internal

open Lean.Order Std.WP

/-! ## ST -/

public scoped instance ST.wpInst
    : WP (ST σ α) α (ST.Internal.Void σ → Prop) EStack⟨⟩ where
  trans x := PredTrans.mk (fun post _ s => match x s with | ⟨a, s'⟩ => post a s')
    fun hpost _ s => by cases hxs : x s with | mk a s' => simpa [hxs] using hpost a s'

public scoped instance : MonadicWP (ST σ) (ST.Internal.Void σ → Prop) EStack⟨⟩ :=
  ⟨fun _ => ST.wpInst⟩

public theorem ST.wp_apply_eq
  (x : ST σ α) (post : α → ST.Internal.Void σ → Prop)
  (eposts : EStack⟨⟩) (s : ST.Internal.Void σ)
: wp x post eposts s = match x s with | ⟨a, s'⟩ => post a s' := by
  simp only [WP.wp, WP.trans, PredTrans.apply_mk]

public scoped instance : LawfulMonad (ST σ) := LawfulMonad.mk'
  (id_map := fun x => by
    funext s
    simp only [Functor.map, ST.bind]
    cases x s
    rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun _ _ _ => by
    funext s
    simp only [Bind.bind, ST.bind])

public scoped instance : MonadicWP.IsDistrib (ST σ) where
  trans_pure _ := by rfl
  trans_bind x f := PredTrans.ext fun post eposts => funext fun s => by
    simp only [WP.trans_apply_eq, PredTrans.apply_Bind_bind, ST.wp_apply_eq]
    simp only [bind, ST.bind]

/-! ## BaseIO -/

public scoped instance :
  MonadicWP BaseIO (ST.Internal.Void IO.RealWorld → Prop) EStack⟨⟩
:= inferInstanceAs (MonadicWP (ST IO.RealWorld) _ _)

public theorem BaseIO.wp_apply_eq
  (x : BaseIO α) (post : α → ST.Internal.Void IO.RealWorld → Prop)
  (eposts : EStack⟨⟩) (s : ST.Internal.Void IO.RealWorld)
: wp x post eposts s = match (x : ST IO.RealWorld α) s with | ⟨a, s'⟩ => post a s' :=
  ST.wp_apply_eq (x : ST IO.RealWorld α) post eposts s

public theorem BaseIO.wp_of_forall
  {x : BaseIO α} {post : α → ST.Internal.Void IO.RealWorld → Prop}
  {eposts : EStack⟨⟩} {s : ST.Internal.Void IO.RealWorld} (h : ∀ a s', post a s')
: wp x post eposts s := by
  rw [BaseIO.wp_apply_eq]
  split
  apply h

public scoped instance : LawfulMonad BaseIO :=
  inferInstanceAs (LawfulMonad (ST IO.RealWorld))

public scoped instance : MonadicWP.IsDistrib BaseIO :=
  inferInstanceAs (MonadicWP.IsDistrib (ST IO.RealWorld))

/-! ## LawfulMonadIO -/

/--
A monad {lean}`m` whose assertions are over an environment {lean}`ρ` and the
{name}`IO.RealWorld` token, in which a lifted {name}`BaseIO` action runs in
the token and keeps the environment.
-/
public class LawfulMonadIO
  (m : Type → Type) (ρ : outParam Type) {EPosts : outParam Type}
  [Monad m] [MonadLiftT BaseIO m] [PartialOrder EPosts]
  [MonadicWP m (ρ → ST.Internal.Void IO.RealWorld → Prop) EPosts] : Prop where
  /-- A lifted {name}`BaseIO` action runs in the token and keeps the environment. -/
  wp_liftM
    {x : BaseIO β} {Q : β → ρ → ST.Internal.Void IO.RealWorld → Prop} {E : EPosts}
    {r : ρ} {s : ST.Internal.Void IO.RealWorld}
    (h : wp x (fun b s' => Q b r s') () s)
  : wp (liftM x : m β) Q E r s

/-- A lifted {name}`BaseIO` action runs in the token and keeps the environment. -/
@[spec]
public theorem LawfulMonadIO.monadLift_spec
  [Monad m] [MonadLiftT BaseIO m] [PartialOrder EPosts]
  [MonadicWP m (ρ → ST.Internal.Void IO.RealWorld → Prop) EPosts] [LawfulMonadIO m ρ]
  (x : BaseIO β) {Q : β → ρ → ST.Internal.Void IO.RealWorld → Prop} {E : EPosts}
: ⦃ fun r s => wp x (fun b s' => Q b r s') () s ⦄ (MonadLiftT.monadLift x : m β) ⦃ Q; E ⦄
:= ⟨fun _ _ h => LawfulMonadIO.wp_liftM h⟩
