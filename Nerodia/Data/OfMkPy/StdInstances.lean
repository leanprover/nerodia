/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
-- classes
public import Nerodia.Data.OfMkPy.OfPyArg
public import Nerodia.Data.OfMkPy.MkPyResult
-- utilities
public import Nerodia.Data.PyObject.Basic
public import Nerodia.Data.Exceptions
public import Nerodia.Data.PyType.Basic
-- interface types
public import Nerodia.Data.PyAny
public import Nerodia.Data.PyNone.Basic
public import Nerodia.Data.PyBool.Basic
public import Nerodia.Data.PyAsyncIterator.Basic
public import Nerodia.Data.PyBuffer.Basic
public import Nerodia.Data.PyBytes.Basic
public import Nerodia.Data.PyFloat.Basic
public import Nerodia.Data.PyList.Basic
public import Nerodia.Data.PyStr.Basic
public import Nerodia.Data.PyInt.Basic
public import Nerodia.Data.PyIterator.Basic

/-!
# Lean ↔ Python Instances

These modules define the standard Nerodia instances used to convert Python
arguments to Lean objects and Lean returns to Python objects.
-/

namespace Nerodia.Internal

open OfPyArg (ofPyArg)

@[inline] def raiseArgTypeMismatch
  (what : String) (arg : PyObject) (expected : String)
: PyIO α := do
  let actual ← (← arg.getType).getQualName
  raisePyTypeError s!"{what} must be {expected}, got {actual}"

@[inline] def ofPyArgDecidable
  [DecidablePy T] [ToTypeExpr T]
  (what : String) (arg : PyObject)
: PyIO (Py T) := do
  if h : arg ⦂ T then
    return arg.attachType h
  else raiseArgTypeMismatch what arg T.toTypeExpr.toString

/-! ## Py  -/

public instance (priority := low) [DecidablePy T] [ToTypeExpr T] : OfPyArg (Py T) T where
  ofPyArg what arg := private ofPyArgDecidable what arg

public instance : OfPyArg PyObject object where
  ofPyArg _ arg := private return arg

public instance : OfPyArg PyAny any where
  ofPyArg _ arg := private return .ofPyObject arg (by simp)

public instance : OfPyArg PyBuffer buffer where
  ofPyArg what arg := private do (← arg.getPyBuffer?).getDM do
    raiseArgTypeMismatch what arg "Buffer"

public instance : OfPyArg PyIterator iterator where
  ofPyArg what arg := private do (← arg.getPyIterator?).getDM do
    raiseArgTypeMismatch what arg "Iterator"

public instance : OfPyArg PyAsyncIterator asyncIterator where
  ofPyArg what arg := private do (← arg.getPyAsyncIterator?).getDM do
    raiseArgTypeMismatch what arg "AsyncIterator"

open Internal Nerodia in
public instance : MkCPyResult (Py T) T where
  mkCPyResult o := private CPyEIO.pure o

open Internal Nerodia in
public instance : MkPyResult (Py T) T where
  mkPyResult o := private PyCResultIO.pure o

/-! ## IO -/

open Internal Nerodia in
public instance [MkCPyResult α T] : MkCPyResult (BaseIO α) T where
  mkCPyResult x := private CPyEResultT.ofBind x MkCPyResult.mkCPyResult

open Internal Nerodia in
public instance [MkCPyResult α T] : MkCPyResult (IO α) T where
  mkCPyResult x := private
    CPyEResultT.ofBind x.toBaseIO fun
    | .ok a => MkCPyResult.mkCPyResult a
    | .error e => raiseIOError e

open Internal in
public instance [MkCPyResult α T] : MkCPyResult (PyBaseIO α) T where
  mkCPyResult x := private x.bindCPyEIO MkCPyResult.mkCPyResult

open Internal in
public instance [MkCPyResult α T] : MkCPyResult (PyIO α) T where
  mkCPyResult x := private x.bindCPyEIOUnsafe MkCPyResult.mkCPyResult

open Nerodia in
public instance [MkPyResult α T] : MkPyResult (BaseIO α) T where
  mkPyResult x := private PyBaseIO.bindPyCResultIO x MkPyResult.mkPyResult

open Nerodia in
public instance [MkPyResult α T] : MkPyResult (IO α) T where
  mkPyResult x := private PyIO.bindPyCResultIO x MkPyResult.mkPyResult

open Internal in
public instance [MkPyResult α T] : MkPyResult (PyBaseIO α) T where
  mkPyResult x := private x.bindPyCResultIO MkPyResult.mkPyResult

open Internal in
public instance [MkPyResult α T] : MkPyResult (PyIO α) T where
  mkPyResult x := private x.bindPyCResultIO MkPyResult.mkPyResult

/-! ## Unit -/

public instance : MkCPyResult PUnit none where
  mkCPyResult _ := getPyNone

/-! ## Empty -/

public instance : MkCPyResult Empty never where
  mkCPyResult := Empty.elim

public instance : MkCPyResult PEmpty never where
  mkCPyResult := PEmpty.elim

/-! ## Option -/

public instance [OfPyArg α T] : OfPyArg (Option α) (.optional T) where
  ofPyArg what arg := private
    if arg ⦂ none then return none
    else return some (← ofPyArg what arg)

open Internal in
public instance [MkCPyResult α T] : MkCPyResult (Option α) (.optional T) where
  mkCPyResult a? := private match a? with
    | none => getPyNone.toCPyIO.promote
    | some a => MkCPyResult.mkCPyResult a |>.promote

open Internal in
public instance [MkPyResult α T] : MkPyResult (Option α) (.optional T) where
  mkPyResult a? := private match a? with
    | none => getPyNone.toCPyIO.toPyCResultIO.promote
    | some a => MkPyResult.mkPyResult a |>.promote

/-! ## List/Array/Vector -/

namespace Nerodia

open Internal

@[inline, irreducible]
public def TypeExpr.iterableOf (expr : TypeExpr) : TypeExpr :=
  ⟨s!"Iterable[{expr}]"⟩

public def Typing.iterableOf (expr : TypeExpr) : Typing :=
  typeHint (.iterableOf expr)
  deriving NonemptyPy

public instance : ToTypeExpr (.iterableOf T) := ⟨.iterableOf T⟩

end Nerodia

@[extern "nerodia_py_thread_ctx_has_type_error"]
opaque PyThreadCtx.hasTypeErrorUnsafe (ctx : @& PyThreadCtx) : BaseIO Bool

open Internal Nerodia in
@[inline] def Nerodia.PyObject.iter? (self : PyObject) : PyIO (Option PyIterator) := do
  let ctx ← Internal.getPyThreadCtxUnsafe
  if let some iter ← self.iter.toPyIO.runUnsafe? ctx then
    return some iter
  else if (← ctx.hasTypeErrorUnsafe) then
    ctx.clearError
    return none
  else
    PyIO.failureUnsafe

open Internal in
public instance [OfPyArg α T] [ToTypeExpr T] : OfPyArg (List α) (.iterableOf T.toTypeExpr) where
  ofPyArg what arg := private do
    let some iter ← arg.iter?
      | raiseArgTypeMismatch what arg "Iterable"
    let mut i := 0
    let mut as := []
    repeat do
      let some item ← iter.next?
        | break
      let a ← ofPyArg s!"{what} item {i}" item
      as := a :: as
      i := i + 1
    return as.reverse

open Internal in
public instance [OfPyArg α T] [ToTypeExpr T] : OfPyArg (Array α) (.iterableOf T.toTypeExpr) where
  ofPyArg what arg := private do
    let some iter ← arg.iter?
      | raiseArgTypeMismatch what arg "Iterable"
    let mut as := #[]
    repeat do
      let some item ← iter.next?
        | break
      as := as.push (← ofPyArg s!"{what} item {as.size}" item)
    return as

open Internal in
public instance [OfPyArg α T] [ToTypeExpr T] : OfPyArg (Vector α n) (.iterableOf T.toTypeExpr) where
  ofPyArg what arg := private do
    let some iter ← arg.iter?
      | raiseArgTypeMismatch what arg "Iterable"
    let mut as := #[]
    repeat do
      if let some item ← iter.next? then
        if as.size < n then
          as := as.push (← ofPyArg s!"{what} item {as.size}" item)
        else
          raisePyValueError s!"{what} has too many values (expected {n})"
      else if h : as.size = n then
        return ⟨as, h⟩
      else
        raisePyValueError s!"{what} has not enough values (expected {n}, got {as.size})"

open Internal Nerodia in
public instance [MkPyResult α T] [ToTypeExpr T] : MkPyResult (List α) (.listOf T.toTypeExpr) where
  mkPyResult as := private .ofMUnsafe do
    let ctx ← getPyThreadCtxUnsafe
    let result ← PyList.newUnsafe as.length.toUSize |>.toMUnsafe.runUnsafe ctx
    if h : ¬ result.IsFailure then
      let listRef := result.toCPyBaseResultUnsafe h
      let list := listRef.toCPyArgUnsafe
      let mut i := 0
      for a in as do
        let result ← mkPyResult a |>.toMUnsafe
        if h : result.IsFailure then
          listRef.releaseUnsafe
          return .failureUnsafe
        else
          let item := result.toCPyBaseResultUnsafe h
          -- Safety: `PyList_SetItem` cannot fail on a fresh list
          discard <| PyList.setListItemUnsafe list i item |>.toCPyCoreIOUnsafe.runUnsafe ctx
          i := i + 1
    Runtime.hold ctx
    return result.castUnsafe

open Internal Nerodia in
def mkPyListOfArray
  [MkPyResult α T] [ToTypeExpr T] (as : Array α)
: PyCResultIO (Py (.listOf T.toTypeExpr)) := .ofMUnsafe do
  let ctx ← getPyThreadCtxUnsafe
  let result ← PyList.newUnsafe as.usize |>.toMUnsafe.runUnsafe ctx
  if h : ¬ result.IsFailure then
    let listRef := result.toCPyBaseResultUnsafe h
    let list := listRef.toCPyArgUnsafe
    for h : i in 0...<as.usize do
      let a := as.uget i <| Nat.lt_of_lt_of_le
        (Std.Rco.mem_iff.mp h |>.2) (by simp [Nat.mod_le])
      let result ← mkPyResult a |>.toMUnsafe
      if h : result.IsFailure then
        listRef.releaseUnsafe
        return .failureUnsafe
      else
        let item := result.toCPyBaseResultUnsafe h
        -- Safety: `PyList_SetItem` cannot fail on a fresh list
        discard <| PyList.setListItemUnsafe list i item |>.toCPyCoreIOUnsafe.runUnsafe ctx
  Runtime.hold ctx
  return result.castUnsafe

open Internal in
public instance [MkPyResult α T] [ToTypeExpr T] : MkPyResult (Array α) (.listOf T.toTypeExpr) where
  mkPyResult as := private mkPyListOfArray as

open Internal in
public instance [MkPyResult α T] [ToTypeExpr T] : MkPyResult (Vector α n) (.listOf T.toTypeExpr) where
  mkPyResult as := private mkPyListOfArray as.toArray

/-! ## Bool -/

public instance : OfPyArg Bool bool where
  ofPyArg what arg := private PyBool.toBool <$> ofPyArg what arg

public instance : MkCPyResult Bool bool := ⟨(mkPyBool ·)⟩

/-! ## String -/

public instance : OfPyArg String str where
  ofPyArg what arg := private PyStr.toString <$> ofPyArg what arg

public instance : MkCPyResult String str := ⟨mkPyStr⟩

/-! ## ByteArray -/

public instance : OfPyArg ByteArray buffer where
  ofPyArg what arg := private PyBuffer.getByteArray =<< ofPyArg what arg

public instance : MkCPyResult ByteArray bytes := ⟨mkPyBytes⟩

/-! ## Float -/

-- Python accepts an `int` instance as well for a `float` type hint.
public instance : OfPyArg Float (int ∪ float) where
  ofPyArg what arg := private do
    if arg ⦂ int then
      return PyFloat.toFloat (← arg.float)
    else if h : arg ⦂ float then
      return PyFloat.toFloat (arg.attachType h)
    else
      raiseArgTypeMismatch what arg "int or float"

public instance : MkCPyResult Float float := ⟨mkPyFloat⟩

/-! ## Float32 -/

public instance : OfPyArg Float32 (int ∪ float) where
  ofPyArg what arg := private Float.toFloat32 <$> ofPyArg what arg

public instance : MkCPyResult Float32 float := ⟨mkPyFloat32⟩

/-! ## Int -/

public instance : OfPyArg Int int where
  ofPyArg what arg := private PyInt.toInt <$> ofPyArg what arg

public instance : MkCPyResult Int int := ⟨mkPyInt⟩

/-! ## Nat -/

public instance : OfPyArg Nat int where
  ofPyArg what arg := private do
    let n ← ofPyArg (α := PyInt) what arg
    n.toNat?.getDM do
      raisePyValueError s!"{what} must be a nonnegative integer, got {n}"

public instance : MkCPyResult Nat int := ⟨mkPyNat⟩

/-! ## Fin -/

public instance : OfPyArg (Fin n) int where
  ofPyArg what arg := private do
    let m ← ofPyArg (α := Nat) what arg
    if h : m < n then
      return Fin.mk m h
    else
      raisePyValueError s!"{what} must be less than {n}, got {m}"

public instance : MkCPyResult (Fin n) int := ⟨mkPyFin⟩

/-! ## Fixed-Width Integers -/

@[inline] def ofPyArgInt?
  (whatArg : String) (arg : PyObject)
  (whatInt : String) (f : PyInt → Option α)
: PyIO α := do
  let n ← ofPyArg (α := PyInt) whatArg arg
  (f n).getDM <| raisePyValueError s!"\
    {whatArg} must fit within {whatInt}, got {n}"

public instance : OfPyArg ISize int where
  ofPyArg what arg := private ofPyArgInt? what arg "a signed word" (·.toISize?)

public instance : MkCPyResult ISize int := ⟨mkPyISize⟩

public instance : OfPyArg USize int where
  ofPyArg what arg := private ofPyArgInt? what arg "an unsigned word" (·.toUSize?)

public instance : MkCPyResult USize int := ⟨mkPyUSize⟩

public instance : OfPyArg Int64 int where
  ofPyArg what arg := private ofPyArgInt? what arg "a 64-bit signed integer" (·.toInt64?)

public instance : MkCPyResult Int64 int := ⟨mkPyInt64⟩

public instance : OfPyArg UInt64 int where
  ofPyArg what arg := private ofPyArgInt? what arg "a 64-bit unsigned integer" (·.toUInt64?)

public instance : MkCPyResult UInt64 int := ⟨mkPyUInt64⟩

public instance : OfPyArg Int32 int where
  ofPyArg what arg := private ofPyArgInt? what arg "a 32-bit signed integer" (·.toInt32?)

public instance : MkCPyResult Int32 int := ⟨mkPyInt32⟩

public instance : OfPyArg UInt32 int where
  ofPyArg what arg := private ofPyArgInt? what arg "a 32-bit unsigned integer" (·.toUInt32?)

public instance : MkCPyResult UInt32 int := ⟨mkPyUInt32⟩

public instance : OfPyArg Int16 int where
  ofPyArg what arg := private ofPyArgInt? what arg "a 16-bit signed integer" (·.toInt16?)

public instance : MkCPyResult Int16 int := ⟨mkPyInt16⟩

public instance : OfPyArg UInt16 int where
  ofPyArg what arg := private ofPyArgInt? what arg "a 16-bit unsigned integer" (·.toUInt16?)

public instance : MkCPyResult UInt16 int := ⟨mkPyUInt16⟩

public instance : OfPyArg Int8 int where
  ofPyArg what arg := private ofPyArgInt? what arg "an 8-bit signed integer" (·.toInt8?)

public instance : MkCPyResult Int8 int := ⟨mkPyInt8⟩

public instance : OfPyArg UInt8 int where
  ofPyArg what arg := private ofPyArgInt? what arg "an 8-bit unsigned integer" (·.toUInt8?)

public instance : MkCPyResult UInt8 int := ⟨mkPyUInt8⟩
