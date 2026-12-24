/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
import Nerodia

open Nerodia

/-- info: "hello" -/
#guard_msgs in
#eval PyIO.toIO do
  return (← mkPyStr "hello").toString

/-- info: some "hello"  -/
#guard_msgs in
#eval PyIO.toIO do
  let bytes ← (← mkPyStr "hello").encodeUTF8
  return String.fromUTF8? bytes.toByteArray

/--
info: 3
3
[119, 111, 119]
[119, 111, 119]
wow
wow
wow
-/
#guard_msgs in
#eval PyIO.toIO do
  let bytes ← mkPyBytes (.mk #[119, 111, 119])
  IO.println bytes.size
  IO.println bytes.usize
  IO.println bytes.toByteArray
  IO.println (← bytes.getBufferAsByteArray)
  let str ← bytes.decodeUTF8
  IO.println str
  IO.println (← PyStr.decodeUTF8 bytes)
  IO.println (← bytes.toPyBuffer.decodeUTF8)

/--
info: ('a', 2)
2
2
2
'a'
2
()
-/
#guard_msgs in
#eval PyIO.toIO do
  let tup ← mkPyTuple #[← mkPyStr "a", ← mkPyInt 2]
  IO.println (← tup.repr)
  IO.println tup.size
  IO.println tup.usize
  IO.println tup.toArray.size
  for x in tup.toArray do
    IO.println (← x.repr)
  IO.println (← (← mkPyTuple #[]).repr)

/--
info: 119
255
255
(some 255)
true
-/
#guard_msgs in
#eval PyIO.toIO do
  let bytes ← mkPyBytes (.mk #[119, 255])
  for h : i in 0...bytes.size do
    IO.println bytes[i]
  IO.println bytes[1]!
  IO.println bytes[(1 : USize)]?
  IO.println bytes[2]?.isNone

/--
info: bytearray(b'wow')
3
3
[119, 111, 119]
[119, 111, 119]
[1, 111, 119]
wow
bytearray(b'\x01owwow')
a bytes-like object is required, not 'int'
bytearray(b'')
-/
#guard_msgs in
#eval PyIO.toIO do
  let bytes ← mkPyByteArray (.mk #[119, 111, 119])
  IO.println (← bytes.repr)
  IO.println (← bytes.getSize)
  IO.println (← bytes.getUSize)
  IO.println (← bytes.getByteArray)
  IO.println (← bytes.getBufferAsByteArray)
  let str ← bytes.decodeUTF8
  bytes.setItem (← mkPyInt 0) (← mkPyInt 1)
  IO.println (← bytes.getByteArray)
  IO.println str
  IO.println (← (← bytes.concat (← mkPyByteArray str.toString.toUTF8)).repr)
  try
    discard <| (← mkPyInt 0).getBufferAsByteArray
  catch e =>
    IO.println (← e.str)
  -- resizing raises if `decodeUTF8` did not release its export
  discard <| (← bytes.getAttrByString "clear").call0
  IO.println (← bytes.repr)

/--
info: 'a'
2
2
true
-/
#guard_msgs in
#eval PyIO.toIO do
  let tup ← mkPyTuple #[← mkPyStr "a", ← mkPyInt 2]
  for h : i in 0...tup.size do
    IO.println (← tup[i].repr)
  if let some x := tup[(1 : USize)]? then
    IO.println (← x.repr)
  IO.println tup[2]?.isNone

/--
info: ['a', 2]
2
2
2
'a'
2
[]
-/
#guard_msgs in
#eval PyIO.toIO do
  let list ← mkPyList #[← mkPyStr "a", ← mkPyInt 2]
  IO.println (← list.repr)
  IO.println (← list.getSize)
  IO.println (← list.getUSize)
  let xs ← list.getArray
  IO.println xs.size
  for x in xs do
    IO.println (← x.repr)
  IO.println (← (← mkPyList #[]).repr)

/--
info: ['a']
[]
['b', 'c', 'a']
'c'
['b', 'd', 'a']
['a', 'b', 'd']
['d', 'b', 'a']
list index out of range
list assignment index out of range
-/
#guard_msgs in
#eval PyIO.toIO do
  let xs ← PyList.new
  let ys ← PyList.new
  xs.append (← mkPyStr "a")
  IO.println (← xs.repr)
  IO.println (← ys.repr)
  xs.insert 0 (← mkPyStr "b")
  xs.insert (-1) (← mkPyStr "c")
  IO.println (← xs.repr)
  IO.println (← (← xs.getListItem 1).repr)
  xs.setListItem 1 (← mkPyStr "d")
  IO.println (← xs.repr)
  xs.sort
  IO.println (← xs.repr)
  xs.reverse
  IO.println (← xs.repr)
  try
    discard <| xs.getListItem 3
  catch e =>
    IO.println (← e.str)
  try
    xs.setListItem 3 (← mkPyStr "e")
  catch e =>
    IO.println (← e.str)

/--
info: {'a': 1, 'b': None}
2
2
['a', 'b']
[1, None]
[('a', 1), ('b', None)]
-/
#guard_msgs in
#eval PyIO.toIO do
  let dict ← PyDict.new
  dict.setDictItem (← mkPyStr "a") (← mkPyInt 1)
  dict.setDictItem (← mkPyStr "b") (← getPyNone)
  IO.println (← dict.repr)
  IO.println (← dict.getSize)
  IO.println (← dict.getUSize)
  IO.println (← (← dict.getKeys).repr)
  IO.println (← (← dict.getValues).repr)
  IO.println (← (← dict.getItems).repr)

/--
info: {'a': 1}
{}
some 1
none
{}
KeyError('a')
unhashable
unhashable
{'a': 1}
{}
-/
#guard_msgs in
#eval PyIO.toIO do
  let a ← mkPyStr "a"
  let one ← mkPyInt 1
  let xs ← PyDict.new
  let ys ← PyDict.new
  xs.setDictItem a one
  IO.println (← xs.repr)
  IO.println (← ys.repr)
  let printItem (key : PyObject) : PyIO Unit := do
    if let some val ← xs.getDictItem? key then
      IO.println s!"some {← val.repr}"
    else
      IO.println "none"
  printItem a
  printItem one
  xs.delDictItem a
  IO.println (← xs.repr)
  try
    xs.delDictItem a
  catch e =>
    IO.println (← e.repr)
  -- the message of the `TypeError` varies across Python versions
  let list ← PyList.new
  try
    discard <| xs.getDictItem? list
  catch _ =>
    IO.println "unhashable"
  try
    xs.setDictItem list one
  catch _ =>
    IO.println "unhashable"
  xs.setDictItem a one
  IO.println (← xs.repr)
  xs.clear
  IO.println (← xs.repr)

/--
info: 2
2
true
false
'a'
['b', 2]
['b']
list index out of range
object of type 'int' has no len()
argument of type 'int' is not a container or iterable
-/
#guard_msgs in
#eval PyIO.toIO do
  let a ← mkPyStr "a"
  let b ← mkPyStr "b"
  let list ← mkPyList #[a, ← mkPyInt 2]
  IO.println (← list.len)
  IO.println (← list.ulen)
  IO.println (← list.contains a)
  IO.println (← list.contains b)
  let i ← mkPyInt 0
  IO.println (← (← list.getItem i).repr)
  list.setItem i b
  IO.println (← list.repr)
  list.delItem (← mkPyInt 1)
  IO.println (← list.repr)
  try
    discard <| list.getItem (← mkPyInt 1)
  catch e =>
    IO.println (← e.str)
  try
    discard <| i.len
  catch e =>
    IO.println (← e.str)
  try
    discard <| i.contains a
  catch e =>
    IO.println (← e.str)

/-- info: b"\xed\xa0\x80" -/
#guard_msgs in
#eval PyIO.toIO do
  let bytes ← mkPyBytes (.mk #[0xED, 0xA0, 0x80])
  let str ← bytes.decode .utf8 .surrogatePass
  let roundtrip ← str.encode .utf8 .surrogatePass
  return roundtrip.toByteArray

/-- info: "�" -/
#guard_msgs in
#eval PyIO.toIO do
  let bytes ← mkPyBytes (.mk #[0xED, 0xA0, 0x80])
  let str ← bytes.decode .utf8 .surrogatePass
  -- Test that `toString` handles lone surrogates
  return str.toString

/-- info: "��" -/
#guard_msgs in
#eval PyIO.toIO do
  let bytes ← mkPyBytes (.mk #[0xED, 0xA0, 0x80, 0xED, 0xA0, 0xBD])
  let str ← bytes.decode .utf8 .surrogatePass
  -- Adjacent lone surrogates must not merge: one `�` per surrogate keeps
  -- Lean and Python string lengths in agreement.
  return str.toString

/-- info: b'\x00' -/
#guard_msgs in
#eval PyIO.toIO do (← (← mkPyBytes <| .mk #[0]).bytes).repr

/-- error: TypeError: cannot convert 'int' object to bytes -/
#guard_msgs in
#eval PyIO.toIO do (← (← mkPyInt 0).bytes).repr

/-- info: 10 -/
#guard_msgs in
#eval PyIO.toIO do (← (← mkPyStr "10").int).repr

/-- error: TypeError: 'str' object cannot be interpreted as an integer -/
#guard_msgs in
#eval PyIO.toIO do (← (← mkPyStr "10").index).repr

/-- info: 0 -/
#guard_msgs in
#eval PyIO.toIO do (← (← mkPyInt 0).index).repr

/-- info: hello; <not a str> -/
#guard_msgs in
#eval PyIO.toIO do
  let fn (o : PyObject) : PyIO String := do
    if h : o ⦂ str then
      let o := o.attachType h
      return o.toString
    else
      return "<not a str>"
  IO.print <| ← fn (← mkPyStr "hello")
  IO.print "; "
  IO.print <| ← fn (← mkPyInt 3)

/-- info: None -/
#guard_msgs in
#eval PyIO.toIO do (← getPyNone).repr

/-- info: Ellipsis -/
#guard_msgs in
#eval PyIO.toIO do (← getPyEllipsis).repr

/-- info: NotImplemented -/
#guard_msgs in
#eval PyIO.toIO do (← getPyNotImplemented).repr

/--
info: 'a'
2
true
-/
#guard_msgs in
#eval PyIO.toIO do
  let it ← (← mkPyTuple #[← mkPyStr "a", ← mkPyInt 2]).iter
  repeat do
    let some x ← it.next? | break
    IO.println (← x.repr)
  IO.println (← it.next?).isNone

/-- error: TypeError: 'int' object is not iterable -/
#guard_msgs in
#eval PyIO.toIO do discard <| (← mkPyInt 0).iter

/-- error: TypeError: 'int' object is not an async iterable -/
#guard_msgs in
#eval PyIO.toIO do discard <| (← mkPyInt 0).aiter

open Internal Nerodia in
/-- error: SystemError: no exception was set -/
#guard_msgs in
#eval PyIO.failureUnsafe (α := Empty)

set_option linter.deprecated false in
-- Verify `CPyUnitIO.ok` error check (previously broken)
#guard_msgs in #eval CPyUnitIO.ok.toPyIO

/-- error: AttributeError: module 'sys' has no attribute 'bogus' -/
#guard_msgs in
#eval PyIO.toIO do
  let sys ← Nerodia.import "sys"
  let val ← sys.getAttrByString "bogus"
  val.str

def mkNamespace : PyIO PyObject := do
  let types ← Nerodia.import "types"
  (← types.getAttrByString "SimpleNamespace").call0

/-- info: 42 -/
#guard_msgs in
#eval PyIO.toIO do
  let ns ← mkNamespace
  ns.setAttrByString "x" (← mkPyInt 42)
  (← ns.getAttrByString "x").repr

/-- info: 'hi' -/
#guard_msgs in
#eval PyIO.toIO do
  let ns ← mkNamespace
  let name ← mkPyStr "y"
  ns.setAttr name (← mkPyStr "hi")
  (← ns.getAttr name).repr

-- a `str` subclass (`http.HTTPMethod`) works too
/-- info: 1 -/
#guard_msgs in
#eval PyIO.toIO do
  let http ← Nerodia.import "http"
  let name ← (← http.getAttrByString "HTTPMethod").getAttrByString "GET"
  if h : name ⦂ str then
    let ns ← mkNamespace
    ns.setAttr (name.attachType h) (← mkPyInt 1)
    (← ns.getAttrByString "GET").repr
  else
    mkPyStr "not a str"

/-- error: AttributeError: 'NoneType' object has no attribute 'x' and no __dict__ for setting new attributes -/
#guard_msgs in
#eval PyIO.toIO (α := Unit) do
  let none ← getPyNone
  none.setAttrByString "x" (← mkPyInt 0)

/-- info: 5 -/
#guard_msgs in
#eval PyIO.toIO do
  let builtins ← Nerodia.import "builtins"
  let int ← builtins.getAttrByString "int"
  let kwargs ← PyDict.new
  kwargs.setDictItem (← mkPyStr "base") (← mkPyInt 2)
  IO.println (← (← int.call (← mkPyTuple #[← mkPyStr "101"]) kwargs).repr)

/-- error: TypeError: abs() takes no keyword arguments -/
#guard_msgs in
#eval PyIO.toIO do
  let builtins ← Nerodia.import "builtins"
  let abs ← builtins.getAttrByString "abs"
  let kwargs ← PyDict.new
  kwargs.setDictItem (← mkPyStr "x") (← mkPyInt 2)
  IO.println (← (← abs.call (← mkPyTuple #[]) kwargs).repr)

/-- info: None -/
#guard_msgs in
#eval PyIO.toIO do
  let sys ← Nerodia.import "builtins"
  let globals ← sys.getAttrByString "globals"
  (← globals.call0).repr

/-- error: TypeError: abs() takes exactly one argument (0 given) -/
#guard_msgs in
#eval PyIO.toIO do
  let sys ← Nerodia.import "builtins"
  let abs ← sys.getAttrByString "abs"
  discard <| abs.call0
  return ()

/-- info: 1 -/
#guard_msgs in
#eval PyIO.toIO do
  let sys ← Nerodia.import "builtins"
  let abs ← sys.getAttrByString "abs"
  IO.println (← (← abs.call1 (← mkPyInt (-1))).repr)

/-- error: TypeError: bad operand type for abs(): 'NoneType' -/
#guard_msgs in
#eval PyIO.toIO do
  let sys ← Nerodia.import "builtins"
  let abs ← sys.getAttrByString "abs"
  IO.println (← (← abs.call1 (← getPyNone)).repr)

/-- error: EOFError -/
#guard_msgs in
#eval raisePyEOFError (α := Empty)

/-- error: RuntimeError: my error -/
#guard_msgs in
#eval PyIO.toIO (α := Empty) <| IO.toPyIO do throw (IO.userError "my error")
