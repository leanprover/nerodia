/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
import Nerodia
import Nerodia.Test.WP
import Std.WP

open Std.WP
open Nerodia Internal Nerodia

set_option experimental.vcgen true

def onlyPure : PyBaseIO Nat :=
  pure 1

example : ⦃ fun _ _ => True ⦄ onlyPure ⦃ fun r _ _ => r = 1 ⦄ := by
  vcgen [onlyPure]

-- Tests `getPyThreadCtxUnsafe_spec` and `toPyIO_spec`
def ctxThenLift : PyIO Nat := do
  let _ ← getPyThreadCtxUnsafe
  pure (f := BaseIO) 1

example : ⦃ fun _ _ => True ⦄ ctxThenLift ⦃ fun r _ _ => r = 1 ⦄ := by
  vcgen [ctxThenLift] with finish

def liftPure (a : PyObject) : PyBaseIO PyObject :=
  CPyEIO.pure' (ε := PyNever) a

example (a : PyObject) :
  ⦃ fun _ _ => True ⦄ liftPure a ⦃ fun r _ _ => r = a ⦄
:= by vcgen [liftPure] with finish

def catchRaise (e : PyBaseException) : PyBaseIO PyBaseException :=
  CPyEIO.raise' e |>.tryCatchM (pure ·.promote)

example (e : PyBaseException) :
  ⦃ fun _ _ => True ⦄ catchRaise e ⦃ fun r _ _ => r = e ⦄
:= by vcgen [catchRaise] with finish
