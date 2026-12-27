package value

import (
	"cmp"
	"math"
	"math/big"
	"math/bits"
)

// Add returns a + b.
func Add(a, b Value) Value {
	if x, ok := a.(Int); ok {
		if y, ok := b.(Int); ok {
			if s := x + y; (s > x) == (y > 0) {
				return s
			}
		}
	}
	return FromBig(new(big.Int).Add(toBig(a), toBig(b)))
}

// Sub returns a - b.
func Sub(a, b Value) Value {
	if x, ok := a.(Int); ok {
		if y, ok := b.(Int); ok {
			if d := x - y; (d < x) == (y > 0) {
				return d
			}
		}
	}
	return FromBig(new(big.Int).Sub(toBig(a), toBig(b)))
}

// maxBits limits the size of an integer, so that a spec cannot use up the memory.
const maxBits = 1 << 26

func checkBits(n int64) {
	if n > maxBits {
		Fail("QNT503", "An integer with more than %d bits is too large", maxBits)
	}
}

// Mul returns a * b.
func Mul(a, b Value) Value {
	if x, ok := a.(Int); ok {
		if y, ok := b.(Int); ok && x != math.MinInt64 && y != math.MinInt64 {
			hi, lo := bits.Mul64(uint64(max(x, -x)), uint64(max(y, -y)))
			if hi == 0 && lo <= math.MaxInt64 {
				return x * y
			}
		}
	}
	x, y := toBig(a), toBig(b)
	checkBits(int64(x.BitLen()) + int64(y.BitLen()))
	return FromBig(new(big.Int).Mul(x, y))
}

// Div returns a / b, rounded down as TLC does. The evaluators of Quint round towards zero.
func Div(a, b Value) Value {
	if b == Value(Int(0)) {
		Fail("QNT503", "Division by zero")
	}
	if x, ok := a.(Int); ok {
		if y, ok := b.(Int); ok && y > 0 {
			q := x / y
			if x%y < 0 {
				q--
			}
			return q
		}
	}
	x, y := toBig(a), toBig(b)
	q, r := new(big.Int).QuoRem(x, y, new(big.Int))
	if r.Sign() != 0 && r.Sign() != y.Sign() {
		q.Sub(q, big.NewInt(1))
	}
	return FromBig(q)
}

// Mod returns the remainder of Div. As in TLC, b must be positive, so the result is never negative.
func Mod(a, b Value) Value {
	if b == Value(Int(0)) {
		Fail("QNT503", "Division by zero")
	}
	if x, ok := a.(Int); ok {
		if y, ok := b.(Int); ok && y > 0 {
			r := x % y
			if r < 0 {
				r += y
			}
			return r
		}
	}
	y := toBig(b)
	if y.Sign() < 0 {
		Fail("QNT503", "The right side of %% is %v, but it must be positive", b)
	}
	return FromBig(new(big.Int).Mod(toBig(a), y))
}

// Pow returns a to the power of b.
func Pow(a, b Value) Value {
	base, exp := toBig(a), toBig(b)
	small := base.IsInt64() && -1 <= base.Int64() && base.Int64() <= 1
	switch {
	case exp.Sign() < 0:
		Fail("QNT503", "i^j is undefined for j < 0")
	case base.Sign() == 0 && exp.Sign() == 0:
		Fail("QNT503", "0^0 is undefined")
	case small && exp.Sign() > 0:
		// The result is as small, whatever the exponent is.
		return FromBig(new(big.Int).Exp(base, big.NewInt(2-int64(exp.Bit(0))), nil))
	case !exp.IsInt64() || exp.Int64() > 1<<20:
		Fail("QNT503", "The exponent %v is too large", b)
	}
	checkBits(int64(base.BitLen()) * exp.Int64())
	return FromBig(new(big.Int).Exp(base, exp, nil))
}

// Neg returns -a.
func Neg(a Value) Value { return Sub(Int(0), a) }

// CompareInt orders two integers.
func CompareInt(a, b Value) int {
	if x, ok := a.(Int); ok {
		if y, ok := b.(Int); ok {
			// Compare would need memory for both.
			return cmp.Compare(x, y)
		}
	}
	return toBig(a).Cmp(toBig(b))
}

// Count returns an integer that says how many elements to list. It fails if there are too
// many.
func Count(v Value, what string) int {
	if i, ok := v.(Int); ok {
		checkSize(int64(i), what)
		return Index(v)
	}
	if CompareInt(v, Int(maxSize)) > 0 {
		tooLarge(what)
	}
	return Index(v)
}

// checkSize fails if there are too many of something.
func checkSize(n int64, what string) {
	if n > int64(maxSize) {
		tooLarge(what)
	}
}

// Index returns an integer that counts or numbers something in memory. If it is too large
// for that, the result is still larger than any place in memory, or smaller.
func Index(v Value) int {
	if i, ok := v.(Int); ok {
		return int(max(math.MinInt32, min(math.MaxInt32, i)))
	}
	if CompareInt(v, Int(math.MaxInt32)) > 0 {
		return math.MaxInt32
	}
	if CompareInt(v, Int(math.MinInt32)) < 0 {
		return math.MinInt32
	}
	return int(v.(Int))
}
