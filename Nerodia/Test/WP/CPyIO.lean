/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Nerodia.Control.CPyIO.Basic
public import Nerodia.Test.WP.PyIO
public import Std.WP.Triple
import all Init.System.ST
import all Nerodia.Control.CPyIO.Basic

/-! # Weakest Preconditions for C Python Returns -/

namespace Nerodia.Internal

open Internal Lean.Order Std.WP

/-! ## CPyCoreIO -/

public scoped instance : LawfulMonad CPyCoreIO :=
  inferInstanceAs (LawfulMonad BaseIO)

public scoped instance : MonadicWP CPyCoreIO (ST.Internal.Void IO.RealWorld → Prop) EStack⟨⟩ :=
  inferInstanceAs (MonadicWP BaseIO (ST.Internal.Void IO.RealWorld → Prop) EStack⟨⟩)

public scoped instance : MonadicWP.IsDistrib CPyCoreIO :=
  inferInstanceAs (MonadicWP.IsDistrib BaseIO)

namespace CPyCoreIO

public theorem wp_runUnsafe
  (ctx : PyThreadCtx) (x : CPyCoreIO α)
  (post : α → ST.Internal.Void IO.RealWorld → Prop) (eposts : EStack⟨⟩)
  (s : ST.Internal.Void IO.RealWorld)
: wp (x.runUnsafe ctx) post eposts s = wp x post eposts s := by
  with_unfolding_all rfl

/-- Any {name}`CPyCoreIO` action establishes a postcondition that holds for every result. -/
public theorem wp_of_forall
  {x : CPyCoreIO α}
  {post : α → ST.Internal.Void IO.RealWorld → Prop} {eposts : EStack⟨⟩}
  {s : ST.Internal.Void IO.RealWorld} (h : ∀ a s', post a s')
: wp x post eposts s := by
  with_unfolding_all exact BaseIO.wp_of_forall (x := (x : BaseIO α)) h

end CPyCoreIO

/-! ## CPyBaseIO -/

namespace Nerodia.CPyBaseIO

/--
Running {lean}`x` in a supporting monad establishes {lean}`post` if it holds
for every result.
-/
@[spec]
public theorem toM_spec
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m] [PartialOrder EPosts]
  [MonadicWP m (ρ → ST.Internal.Void IO.RealWorld → Prop) EPosts]
  [MonadicWP.IsDistrib m] [LawfulMonadPy m ρ] [LawfulMonadIO m ρ]
  (x : CPyBaseIO α)
  {post : α → ρ → ST.Internal.Void IO.RealWorld → Prop} {eposts : EPosts}
: ⦃ fun r _ => ∀ a s', post a r s' ⦄
    CPyBaseIO.toM (m := m) x
  ⦃ post; eposts ⦄
:= by
  constructor
  intro r s h
  simp only [CPyBaseIO.toM, CPyBaseIO.bindM]
  rw [MonadicWP.wp_bind_eq]
  apply LawfulMonadPy.wp_getPyThreadCtxUnsafe (m := m)
  intro ctx
  rw [MonadicWP.wp_bind_eq]
  apply LawfulMonadIO.wp_liftM (m := m)
  rw [CPyCoreIO.wp_runUnsafe]
  apply CPyCoreIO.wp_of_forall
  intro _ s'
  rw [MonadicWP.wp_pure_eq]
  exact h _ s'

@[spec]
public theorem monadLift_eq (x : CPyBaseIO α) :
  (MonadLift.monadLift x : PyBaseIO α) = CPyBaseIO.toM x
:= by with_unfolding_all rfl

end Nerodia.CPyBaseIO

/-! ## CPyEResultT -/

namespace Nerodia.CPyEResultT

public theorem toMUnsafe_ofMUnsafe
  {m : Type → Type u} (x : m (CPyEResult ε α)) : (ofMUnsafe x).toMUnsafe = x
:= by with_unfolding_all rfl

public theorem toMUnsafe_failureUnsafe
  [Pure m] {_ : IsPyBaseException ε} {_ : Nonempty ε} :
  (failureUnsafe : CPyEResultT ε m α).toMUnsafe = pure .failureUnsafe
:= toMUnsafe_ofMUnsafe _

end Nerodia.CPyEResultT

/-! ## CPyEIO -/

namespace Nerodia.CPyEIO

/-- {lean}`CPyEIO.raise'` always produces a failed result. -/
@[spec]
public theorem raise'_spec
  [Promotable baseException T] (e : Py T)
: ⦃ fun _ => True ⦄
    (CPyEIO.raise' (α := α) e).toMUnsafe
  ⦃ fun r _ => r.IsFailure ⦄
:= by
  constructor
  intro s _
  rw [CPyEIO.raise', CPyEResultT.ofBind, CPyEResultT.toMUnsafe_ofMUnsafe, MonadicWP.wp_bind_eq]
  apply CPyCoreIO.wp_of_forall
  intro _ _
  rw [CPyEResultT.toMUnsafe_failureUnsafe, MonadicWP.wp_pure_eq]
  exact NullableCPtr.isNull_null

/--
{lean}`x.tryCatchM f` establishes {lean}`post` if {lean}`f` does for every exception
when {lean}`x` fails, and {lean}`post` holds for every result when it succeeds.
-/
@[spec]
public theorem tryCatchM_spec
  [Monad m] [MonadPy m] [MonadLiftT BaseIO m] [PartialOrder EPosts]
  [MonadicWP m (ρ → ST.Internal.Void IO.RealWorld → Prop) EPosts]
  [MonadicWP.IsDistrib m] [LawfulMonadPy m ρ] [LawfulMonadIO m ρ]
  (x : CPyEIO ε α) (f : ε → m α)
  {post : α → ρ → ST.Internal.Void IO.RealWorld → Prop} {eposts : EPosts}
: ⦃ fun r s => wp x.toMUnsafe (fun res s' =>
      (res.IsFailure → ∀ (e : ε) s'', wp (f e) post eposts r s'') ∧
      (¬ res.IsFailure → ∀ a, post a r s')) ⊥ s ⦄
    x.tryCatchM f
  ⦃ post; eposts ⦄
:= by
  constructor
  intro r s hpre
  simp only [tryCatchM, orElseUnsafe']
  rw [MonadicWP.wp_bind_eq]
  apply LawfulMonadPy.wp_getPyThreadCtxUnsafe (m := m)
  intro ctx
  rw [MonadicWP.wp_bind_eq]
  apply LawfulMonadIO.wp_liftM (m := m)
  rw [CPyCoreIO.wp_runUnsafe]
  refine WP.wp_mono (x := x.toMUnsafe) ?_ (Lean.Order.bot_le _) s hpre
  intro res s' ⟨hfail, hok⟩
  by_cases hr : res.IsFailure
  · rw [dite_eq_left_of_eq_true (eq_true hr), MonadicWP.wp_bind_eq]
    exact (CPyBaseIO.toM_spec (m := m) _).le_wp r s' fun e s'' => hfail hr e s''
  · rw [dite_eq_right_of_eq_false (eq_false hr), MonadicWP.wp_pure_eq]
    exact hok hr _

end Nerodia.CPyEIO
