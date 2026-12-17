import OrderA.Model
namespace OrderA
open Letter

inductive Kind | ea | ec | oa | oc deriving DecidableEq, Repr
open Kind
structure Block where
  k : Kind
  n : ℕ
  g : ℕ
deriving Repr, DecidableEq

def Block.first (x : Block) : Letter := match x.k with
  | ea | oa => a
  | ec | oc => c

def Block.last (x : Block) : Letter := match x.k with
  | ec | oa => a
  | ea | oc => c

def Block.core (x : Block) : Word := match x.k with
  | ea => ac (x.n+1)
  | ec => ca (x.n+1)
  | oa => ac x.n ++ [a]
  | oc => ca x.n ++ [c]

def Block.word (x : Block) : Word := x.core ++ run x.g
def flat (xs : List Block) : Word := xs.flatMap Block.word
def Link (x y : Block) : Prop := x.g = 0 → x.last = y.first
def ChainTo (y : Block) : Block → List Block → Prop
  | x, [] => Link x y
  | x, z::zs => Link x z ∧ ChainTo y z zs
end OrderA
