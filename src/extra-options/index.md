# Extra: Options
Options are a way to communicate some special configuration to both
your meta programs and the Lean compiler itself. Basically it's just
a [`KVMap`](https://github.com/leanprover/lean4/blob/master/src/Lean/Data/KVMap.lean)
which is a simple map from `Name` to a `Lean.DataValue`. Right now there
are 6 kinds of data values:
- `String`
- `Bool`
- `Name`
- `Nat`
- `Int`
- `Syntax`

Setting an option to tell the Lean compiler to do something different
with your program is quite simple with the `set_option` command:

```lean
import Lean
open Lean

/- info: 1 + 1 : Nat -/
#check 1 + 1

-- No custom syntax in pretty printing
set_option pp.explicit true

/-
info: @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) : Nat
-/
#check 1 + 1

set_option pp.explicit false
```

You can furthermore limit an option value to just the next command or term:

```lean
set_option pp.explicit true in
/-
info: @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) : Nat
-/
#check 1 + 1

/- info: 1 + 1 : Nat -/
#check 1 + 1

#check
  -- the trace of the type class synthesis for `OfNat` and `HAdd`
  set_option trace.Meta.synthInstance true in
  1 + 1
```

If you want to know which options are available out of the Box right now
you can simply write out the `set_option` command and move your cursor
to where the name is written, it should give you a list of them as auto
completion suggestions. The most useful group of options when you are
debugging some meta thing is the `trace.` one.
