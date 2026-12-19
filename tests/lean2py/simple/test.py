# Copyright (c) 2026 Lean FRO. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Mac Malone

import testmodule

# TODO: Generate `__all__` automatically from Nerodia and check it
exports = [x for x in dir(testmodule) if not x.startswith('__')]
expected = [
  "addBit", "alwaysRaise", "bnot", "countbytes", "encodeUTF8", "greet", "greet2",
  "greetUser", "greeting", "greeting_for", "my_add", "narrow", "optToNat",
  "primes", "revDict", "revInts", "revList", "revTuple", "revVec",
  "rowSums", "scale", "setUser", "tripleAdd"
]
assert exports == expected, exports

assert testmodule.__doc__ == "A Lean-to-Python test module."

assert testmodule.my_add.__doc__ == "Add two integers using Lean."

assert testmodule.my_add(-13, 42) == 29

assert testmodule.addBit.__doc__ is None
assert testmodule.addBit(42, 1) == 43

assert testmodule.countbytes(b'ab') == 2
assert testmodule.encodeUTF8('ab') == b'ab'

assert testmodule.revTuple((1, 'a', None)) == (None, 'a', 1)
assert testmodule.revTuple(()) == ()

assert testmodule.revList([1, 'a', None]) == [None, 'a', 1]

assert list(testmodule.revDict({'a': 1, 2: None}).items()) == [(2, None), ('a', 1)]

assert testmodule.tripleAdd(1, -1, 1) == 1

assert testmodule.primes == [2, 3, 5]

assert testmodule.revInts([1, 2, 3]) == [3, 2, 1]
assert testmodule.revInts(range(3)) == [2, 1, 0] # any iterable is accepted
assert testmodule.revInts([]) == []

assert testmodule.rowSums([[1, 2], (), (3,)]) == [3, 0, 3]

assert testmodule.revVec(2, ("a", "b")) == ["b", "a"]

assert testmodule.bnot(True) is False
assert testmodule.bnot(False) is True

assert testmodule.optToNat(None) is None
assert testmodule.optToNat("1") == 1
assert testmodule.optToNat("hi") is None

assert testmodule.scale(1.5, 2.0) == 3.0
assert testmodule.scale(3, 2) == 6.0 # `int` is accepted as a `float`

assert testmodule.narrow(1.5) == 1.5

assert testmodule.greet() == "Olá!"

assert testmodule.greet.__doc__ == 'Return a standard greeting ("Olá!").'

assert testmodule.greeting == "Hello!"

assert testmodule.greeting_for("Bob") == "Hello, Bob!"

assert testmodule.greeting_for.__doc__ == "Return a greeting."

assert testmodule.greet2("Bob", "Bill") == "Hello, Bob and Bill!"

assert testmodule.greet2.__doc__ == "Return a greeting for two entities."

assert testmodule.greetUser() == "Hello, anonymous!"
assert testmodule.setUser("Bob") is None
assert testmodule.greetUser() == "Hello, Bob!"

assert testmodule.setUser.__doc__ == "Sets the current user."
assert testmodule.greetUser.__doc__ == "Returns a greeting for the current user."

try:
  x = testmodule.alwaysRaise()
  print(x)
  raise AssertionError('expected RuntimeError')
except RuntimeError as e:
  assert str(e) == "alwaysRaise() called"

try:
  testmodule.addBit(-1, 0)
  raise AssertionError('expected ValueError')
except ValueError as e:
  assert str(e) == "testmodule.addBit() argument 1 must be a nonnegative integer, got -1"

try:
  testmodule.addBit(0, 2)
  raise AssertionError('expected ValueError')
except ValueError as e:
  assert str(e) == "testmodule.addBit() argument 2 must be less than 2, got 2"

try:
  testmodule.addBit(0, 3)
  raise AssertionError('expected ValueError')
except ValueError as e:
  assert str(e) == "testmodule.addBit() argument 2 must be less than 2, got 3"

try:
  testmodule.bnot(0) # type: ignore[ty:invalid-argument-type]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.bnot() argument 1 must be bool, got int"

try:
  testmodule.optToNat(0) # type: ignore[ty:invalid-argument-type]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.optToNat() argument 1 must be str, got int"

try:
  testmodule.tripleAdd(-1, 1, -1)
  raise AssertionError('expected ValueError')
except ValueError as e:
  assert str(e) == "testmodule.tripleAdd() argument 1 must fit within an 8-bit unsigned integer, got -1"

try:
  testmodule.tripleAdd(0, -2**32, 0)
  raise AssertionError('expected ValueError')
except ValueError as e:
  assert str(e) == "testmodule.tripleAdd() argument 2 must fit within a 32-bit signed integer, got -4294967296"

try:
  testmodule.tripleAdd(0, 0, 2**64)
  raise AssertionError('expected ValueError')
except ValueError as e:
  assert str(e) == "testmodule.tripleAdd() argument 3 must fit within an unsigned word, got 18446744073709551616"

try:
  testmodule.revInts(0) # type: ignore[ty:invalid-argument-type]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.revInts() argument 1 must be Iterable, got int"

try:
  testmodule.revInts([1, "a"]) # type: ignore[ty:invalid-argument-type]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.revInts() argument 1 item 1 must be int, got str"

class BadIter:
  def __iter__(self):
    raise RuntimeError("BadIter.__iter__() called")

try:
  # an error other than `TypeError` from `iter()` is not reported as a type mismatch
  testmodule.revInts(BadIter())
  raise AssertionError('expected RuntimeError')
except RuntimeError as e:
  assert str(e) == "BadIter.__iter__() called"

try:
  testmodule.rowSums([[0], [1, -1]])
  raise AssertionError('expected ValueError')
except ValueError as e:
  assert str(e) == "testmodule.rowSums() argument 1 item 1 item 1 must be a nonnegative integer, got -1"

try:
  testmodule.revVec(2, ["a"])
  raise AssertionError('expected ValueError')
except ValueError as e:
  assert str(e) == "testmodule.revVec() argument 2 has not enough values (expected 2, got 1)"

try:
  testmodule.revVec(2, ["a", "b", 0]) # type: ignore[ty:invalid-argument-type]
  raise AssertionError('expected ValueError')
except ValueError as e:
  assert str(e) == "testmodule.revVec() argument 2 has too many values (expected 2)"

try:
  testmodule.scale("1.5", 1.0) # type: ignore[ty:invalid-argument-type]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.scale() argument 1 must be int or float, got str"

try:
  testmodule.scale(1.0, None) # type: ignore[ty:invalid-argument-type]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.scale() argument 2 must be int or float, got NoneType"

try:
  testmodule.scale(10**400, 1.0)
  raise AssertionError('expected OverflowError')
except OverflowError as e:
  assert str(e) == "int too large to convert to float"

try:
  testmodule.countbytes(0) # type: ignore[ty:invalid-argument-type]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.countbytes() argument 1 must be Buffer, got int"

try:
  testmodule.revTuple([1]) # type: ignore[ty:invalid-argument-type]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.revTuple() argument 1 must be tuple, got list"

try:
  testmodule.revList((1,)) # type: ignore[ty:invalid-argument-type]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.revList() argument 1 must be list, got tuple"

try:
  testmodule.greet("a") # type: ignore[ty:too-many-positional-arguments]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.greet() takes no arguments (1 given)"

try:
  testmodule.greeting_for(0) # type: ignore[ty:invalid-argument-type]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.greeting_for() argument 1 must be str, got int"

try:
  testmodule.greeting_for() # type: ignore[ty:missing-argument]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.greeting_for() takes exactly one argument (0 given)"

try:
  testmodule.greeting_for("a", "b") # type: ignore[ty:too-many-positional-arguments]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.greeting_for() takes exactly one argument (2 given)"

try:
  testmodule.greeting_for(s="a") # type: ignore[ty:positional-only-parameter-as-kwarg]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.greeting_for() takes no keyword arguments"

try:
  testmodule.greet2("a") # type: ignore[ty:missing-argument]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.greet2() takes exactly 2 arguments (1 given)"

try:
  testmodule.greet2("a", "b", "c") # type: ignore[ty:too-many-positional-arguments]
  raise AssertionError('expected TypeError')
except TypeError as e:
  assert str(e) == "testmodule.greet2() takes exactly 2 arguments (3 given)"
