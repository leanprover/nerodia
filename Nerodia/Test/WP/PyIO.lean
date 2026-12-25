/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Nerodia.Control.PyIO.Basic
public import Nerodia.Test.WP.BaseIO
public import Std.WP.Triple
import all Nerodia.Control.MonadPy
import all Nerodia.Control.PyIO.Basic

/-! # Weakest Preconditions for Python Monads -/

namespace Nerodia.Internal

open Internal Lean.Order Std.WP

/-! ## PyThreadCtxT -/

public scoped instance
  [PartialOrder Pred] [PartialOrder EPosts] [MonadicWP m Pred EPosts]
: MonadicWP (PyThreadCtxT m) (PyThreadCtx → Pred) EPosts :=
  inferInstanceAs (MonadicWP (ReaderT PyThreadCtx m) (PyThreadCtx → Pred) EPosts)

public scoped instance
  [Monad m] [PartialOrder Pred] [PartialOrder EPosts]
  [MonadicWP m Pred EPosts] [MonadicWP.IsDistrib m]
: MonadicWP.IsDistrib (PyThreadCtxT m) :=
  inferInstanceAs (MonadicWP.IsDistrib (ReaderT PyThreadCtx m))

/-! ## LawfulMonadPy -/

/--
A Python monad {lean}`m` whose assertions are over an environment {lean}`ρ` and
the {name}`IO.RealWorld` token, in which reading the context behaves as in
{name}`PyBaseIO`.
-/
public class LawfulMonadPy
  (m : Type → Type) (ρ : outParam Type) {EPosts : outParam Type}
  [Monad m] [MonadPy m] [PartialOrder EPosts]
  [MonadicWP m (ρ → ST.Internal.Void IO.RealWorld → Prop) EPosts] : Prop where
  /-- Reading the context establishes {lean}`Q` if {lean}`Q` holds for every context. -/
  wp_getPyThreadCtxUnsafe
    {Q : PyThreadCtx → ρ → ST.Internal.Void IO.RealWorld → Prop} {E : EPosts}
    {r : ρ} {s : ST.Internal.Void IO.RealWorld}
    (h : ∀ ctx, Q ctx r s)
  : wp (getPyThreadCtxUnsafe : m PyThreadCtx) Q E r s

/-- Reading the context establishes {lean}`Q` if it holds for every context. -/
@[spec]
public theorem LawfulMonadPy.getPyThreadCtxUnsafe_spec
  [Monad m] [MonadPy m] [PartialOrder EPosts]
  [MonadicWP m (ρ → ST.Internal.Void IO.RealWorld → Prop) EPosts] [LawfulMonadPy m ρ]
  {Q : PyThreadCtx → ρ → ST.Internal.Void IO.RealWorld → Prop} {E : EPosts}
: ⦃ fun r s => ∀ ctx, Q ctx r s ⦄ (getPyThreadCtxUnsafe : m PyThreadCtx) ⦃ Q; E ⦄
:= ⟨fun _ _ h => LawfulMonadPy.wp_getPyThreadCtxUnsafe h⟩

/-! ## PyBaseIO -/

public scoped instance :
  MonadicWP PyBaseIO (PyThreadCtx → ST.Internal.Void IO.RealWorld → Prop) EStack⟨⟩
:= inferInstanceAs (MonadicWP (PyThreadCtxT BaseIO)
  (PyThreadCtx → ST.Internal.Void IO.RealWorld → Prop) EStack⟨⟩)

public scoped instance : MonadicWP.IsDistrib PyBaseIO :=
  inferInstanceAs (MonadicWP.IsDistrib (PyThreadCtxT BaseIO))

namespace BaseIO

/-- Lifting {lean}`x` into {name}`PyBaseIO` is {name}`BaseIO.toPyBaseIO`. -/
@[spec]
public theorem monadLift_eq_toPyBaseIO (x : BaseIO β)
: (MonadLift.monadLift x : PyBaseIO β) = BaseIO.toPyBaseIO x
:= rfl

@[spec]
public theorem toPyBaseIO_spec
  (x : BaseIO β) {post : β → PyThreadCtx → ST.Internal.Void IO.RealWorld → Prop} {eposts : EStack⟨⟩}
: ⦃ fun ctx s => wp x (fun b => post b ctx) () s ⦄
    BaseIO.toPyBaseIO x
  ⦃ post; eposts ⦄
:= by with_unfolding_all exact Spec.monadLift_ReaderT (m := BaseIO) x post

end BaseIO

public scoped instance : LawfulMonadPy PyBaseIO PyThreadCtx where
  wp_getPyThreadCtxUnsafe {Q _ _ _} h := by
    with_unfolding_all exact (Spec.read_ReaderT (m := BaseIO) Q).le_wp _ _ (h _)

public scoped instance : LawfulMonadIO PyBaseIO PyThreadCtx where
  wp_liftM h := (BaseIO.toPyBaseIO_spec _).le_wp _ _ h

/-! ## PyIO -/

public scoped instance :
  MonadicWP PyIO (PyThreadCtx → ST.Internal.Void IO.RealWorld → Prop)
    ((Unit → PyThreadCtx → ST.Internal.Void IO.RealWorld → Prop) × EStack⟨⟩)
:= inferInstanceAs (MonadicWP (OptionT PyBaseIO)
    (PyThreadCtx → ST.Internal.Void IO.RealWorld → Prop)
    ((Unit → PyThreadCtx → ST.Internal.Void IO.RealWorld → Prop) × EStack⟨⟩))

public scoped instance : MonadicWP.IsDistrib PyIO :=
  inferInstanceAs (MonadicWP.IsDistrib (OptionT PyBaseIO))

namespace BaseIO

/-- Lifting {lean}`x` into {name}`PyIO` is {name}`BaseIO.toPyIO`. -/
@[spec]
public theorem monadLift_eq_toPyIO (x : BaseIO β)
: (MonadLift.monadLift x : PyIO β) = BaseIO.toPyIO x
:= rfl

@[spec]
public theorem toPyIO_spec
  (x : BaseIO β) {post : β → PyThreadCtx → ST.Internal.Void IO.RealWorld → Prop}
  {eposts : (Unit → PyThreadCtx → ST.Internal.Void IO.RealWorld → Prop) × EStack⟨⟩}
: ⦃ fun ctx s => wp x (fun b => post b ctx) () s ⦄
    BaseIO.toPyIO x
  ⦃ post; eposts ⦄
:= by
  have h := Spec.monadLift_OptionT (m := PyBaseIO) (BaseIO.toPyBaseIO x) post eposts
  with_unfolding_all exact ⟨PartialOrder.rel_trans (toPyBaseIO_spec x).le_wp h.le_wp⟩

end BaseIO

public scoped instance : LawfulMonadPy PyIO PyThreadCtx where
  wp_getPyThreadCtxUnsafe {Q E _ _} h := by
    have h := LawfulMonadPy.wp_getPyThreadCtxUnsafe (m := PyBaseIO) (E := E.2) h
    have := (Spec.monadLift_OptionT (m := PyBaseIO) getPyThreadCtxUnsafe Q E).le_wp _ _ h
    with_unfolding_all exact this

public scoped instance : LawfulMonadIO PyIO PyThreadCtx where
  wp_liftM h := (BaseIO.toPyIO_spec _).le_wp _ _ h
