import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 123157785346106) (lf 155659) (lf 155659)) (lf 8265006124671624773784) (lf 113813212455051) (lf 132506990739664)) (node (lf 43432789811215) (lf 26941189349391) (lf 8855378520966094717072) (lf 139104664527037)) (node (lf 47830836371475) (lf 101717107957911) (lf 66526963769369) (lf 3227973)) (node (lf 8043618172539877081226) (lf 1581243) (lf 9298167940976811278492) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 119860592590926) (lf 11208351879) (lf 11208351879)) (lf 127004935774343) (lf 14832771277) (lf 134156727763122)) (node (lf 113810124955783) (lf 106114751783085) (lf 133605361344659) (lf 3547567)) (node (lf 7895918115861830975622) (lf 136902151184567) (lf 136903761928345) (lf 3359067)) (node (lf 8117414155484147122316) (lf 12953526449) (lf 1013430876934635680) (lf 1245208))) (node (node (node (lf 756688309946753158) (lf 123159932829786) (lf 756688309946753158) (lf 756688309946753158)) (lf 12416589993) (lf 114363102478478) (lf 991347)) (node (lf 114910844690577) (lf 8855301943827497287824) (lf 14832836821) (lf 3490079)) (node (lf 119309428007061) (lf 103916399648923) (lf 1810525) (lf 3309933)) (node (lf 18144022437905) (lf 127008023109831) (lf 1908841) (lf 138548935098396))) (node (node (node (lf 13624500363) (lf 1966192) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 114912858316945) (lf 8120901689)) (node (lf 12013723795) (lf 12148170901) (lf 119311441649815) (lf 3211577)) (node (lf 50031738740763) (lf 103916399665309) (lf 123709890977949) (lf 3375485)) (node (lf 88521357631633) (lf 14027399367) (lf 1639371844329504812) (lf 102266795671606)))) (node (node (node (node (lf 1204363) (lf 136351925076026) (lf 1204363) (lf 1204363)) (lf 434221) (lf 113263389532298) (lf 1085497268139327664)) (node (lf 25840603750407) (lf 11879702695) (lf 1728595) (lf 139104597409980)) (node (lf 100615582834835) (lf 12282388631) (lf 123709622509769) (lf 3211591)) (node (lf 121506840682651) (lf 1532087) (lf 1585320401323098192) (lf 136349106503696))) (node (node (node (lf 13356032135) (lf 131955220676686) (lf 13356032135) (lf 13356032135)) (lf 1035923583082487942) (lf 14832738445) (lf 13724918087124272185396)) (node (lf 7600842271574581174410) (lf 132503030849681) (lf 1089990970819895442) (lf 3162383)) (node (lf 48929945346057) (lf 136902151184565) (lf 1794139) (lf 3318163)) (node (lf 1288047087694594062) (lf 1679561) (lf 7047274567) (lf 86871887822876))) (node (node (node (lf 1138699) (lf 136354072559706) (lf 1138699) (lf 1138699)) (lf 15637881001) (lf 53331750412365) (lf 942183)) (node (lf 7674638256168252850316) (lf 133603213615283) (lf 14832803989) (lf 3227941)) (node (lf 7969714099905612644488) (lf 1548349) (lf 53332555816989) (lf 3457393)) (node (lf 53328528793617) (lf 963883583378350214) (lf 132506789404841) (lf 113260301500446))) (node (node (node (lf 86321394720907) (lf 136355548954736) (lf 86321394720907) (lf 86321394720907)) (lf 7315234829) (lf 132506252353743) (lf 136905574121688)) (node (lf 14161436819) (lf 16443187381) (lf 118761685926038) (lf 3506491)) (node (lf 102814874558611) (lf 139100906021021) (lf 121510733389981) (lf 3506557)) (node (lf 123708011454623) (lf 14564335817) (lf 132507057627309) (lf 119858981978166)))) (node (node (node (node (lf 1543626759) (lf 119859653066816) (lf 1543626759) (lf 1543626759)) (lf 1482925) (lf 6241755211) (lf 64329148424243)) (node (lf 87420906365067) (lf 35737416622125) (lf 120410953392339) (lf 3162371)) (node (lf 118207768879239) (lf 35737953558553) (lf 119311441666201) (lf 3342667)) (node (lf 103914386137229) (lf 1499295) (lf 123709890961617) (lf 100065759117336))) (node (node (node (lf 22541666230281) (lf 119861129461846) (lf 22541666230281) (lf 22541666230281)) (lf 7046766631) (lf 44535523139599) (lf 139104664576213)) (node (lf 82209907429036952849072140) (lf 106114751733905) (lf 6241853525) (lf 3522833)) (node (lf 101715094462613) (lf 136902151184537) (lf 1558296054712582170) (lf 3490145)) (node (lf 10805829783) (lf 1630279) (lf 128108608643239) (lf 113260167282716))) (node (node (node (lf 9597722763) (lf 131956428636256) (lf 9597722763) (lf 9597722763)) (lf 1342104577746755594) (lf 53331750412305) (lf 843831)) (node (lf 1812127763) (lf 1089973376486105234) (lf 5973401683) (lf 3162407)) (node (lf 7969822190145161560200) (lf 68723839311931) (lf 68725987057749) (lf 3309941)) (node (lf 53328528777241) (lf 5973286983) (lf 136905372803241) (lf 126454441230366))) (node (node (lf 95118293082253) (lf 12685025453) (lf 123709085556881) (lf 136904768684216)) (node (lf 117108525703317) (lf 1499191) (lf 1777753) (lf 3375425)) (node (lf 120409073885339) (lf 139101174472877) (lf 139103322218701) (lf 85771570872336)) (node (lf 106113677893777) (lf 14564270217) (lf 138554371571884) (lf 131953610063926)))) (node (node (node (node (lf 10134560903) (lf 131954281152576) (lf 10134560903) (lf 10134560903)) (lf 10847144912192706764806) (lf 14027432139) (lf 134706483585203)) (node (lf 113810124972175) (lf 62125695688721) (lf 133604958691475) (lf 3326211)) (node (lf 118208171532423) (lf 35737953443865) (lf 136903762026649) (lf 3539279)) (node (lf 6936696433977169445004) (lf 1441187618913452080) (lf 1013430876934635680) (lf 117657945423896))) (node (node (node (lf 110511187370119) (lf 131955757547606) (lf 110511187370119) (lf 110511187370119)) (lf 11879653543) (lf 1504245711217672206) (lf 1135043461982863572)) (node (lf 97317584773263) (lf 7084346957107568115856) (lf 14564368595) (lf 3359007)) (node (lf 119307280507017) (lf 1531963) (lf 990912328639266970) (lf 3211625)) (node (lf 18144022470681) (lf 127007486189767) (lf 127558852821158) (lf 126454307012636))) (node (node (node (lf 10403045515) (lf 131956831289446) (lf 10403045515) (lf 10403045515)) (lf 102266259726474) (lf 62128917192777) (lf 8121131097)) (node (lf 10403094675) (lf 3825639445) (lf 5839052823) (lf 3506479)) (node (lf 50031738724379) (lf 68723839311901) (lf 68725987057693) (lf 3342711)) (node (lf 35736342700049) (lf 7047159881) (lf 1117024664621220008) (lf 138549069316126))) (node (node (lf 1171471) (lf 15906349229) (lf 132505178546321) (lf 1711436585663037500)) (node (lf 17044108140563) (lf 3691405351) (lf 48934106505241) (lf 3522881)) (node (lf 120409073868939) (lf 7084401006900703232156) (lf 139103053652125) (lf 102264245534736)) (node (lf 123705863905425) (lf 50033081294923) (lf 1657386792527724592) (lf 105565599039546))))) (node (node (node (node (node (lf 141838208024582) (lf 126456320278586) (lf 141838208024582) (lf 141838208024582)) (lf 8265006124671624773776) (lf 120410282221707) (lf 132506990739632)) (node (lf 43433863553039) (lf 1360113478899417126) (lf 8855446076609906966672) (lf 139104664395965)) (node (lf 47830836371463) (lf 12416639143) (lf 123709622509781) (lf 3293509)) (node (lf 85837127663781805736280084) (lf 1581239) (lf 9298154428528259072156) (lf 126453501706256))) (node (node (node (lf 13355835527) (lf 123159127523406) (lf 13355835527) (lf 13355835527)) (lf 127005875364007) (lf 15906513101) (lf 1099011914909499570)) (node (lf 113811198697607) (lf 132503030849709) (lf 1089990970954121427) (lf 3383707)) (node (lf 7896026202252887867526) (lf 136901614297257) (lf 8265118743802991411352) (lf 3391835)) (node (lf 8117414157133615890572) (lf 12953526433) (lf 1884387) (lf 131951596797976))) (node (node (node (lf 900812294115631238) (lf 126458467762266) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653513) (lf 114363102445710) (lf 991335)) (node (lf 6493974569610265067656) (lf 1466419) (lf 16443449557) (lf 3522847)) (node (lf 101715631349897) (lf 12550824107) (lf 53332555817045) (lf 3342701)) (node (lf 35736342749209) (lf 118211393151111) (lf 13282196222757367775272) (lf 100066161770526))) (node (node (node (lf 7453250302387237781643) (lf 1982578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288702989) (lf 123709085573321) (lf 136905641238745)) (node (lf 14161207443) (lf 16443154611) (lf 118211661586583) (lf 3359035)) (node (lf 87421711769747) (lf 139100906021045) (lf 139103053766869) (lf 3391869)) (node (lf 123705863954589) (lf 14564270279) (lf 1639378441399271468) (lf 105565330604086)))) (node (node (node (node (lf 9799024774) (lf 138550948364346) (lf 9799024774) (lf 9799024774)) (lf 160532187676712) (lf 119860459298954) (lf 1990771)) (node (lf 43432789794823) (lf 11879702671) (lf 63228026200147) (lf 139104597278908)) (node (lf 118207768879251) (lf 12282290327) (lf 136904298930391) (lf 3408201)) (node (lf 103914386186389) (lf 1532079) (lf 1585320401323098144) (lf 138548129792016))) (node (node (node (lf 7305658333200028598407) (lf 133054732320846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1035927981531652230) (lf 15906480269) (lf 139104933028083)) (node (lf 7600842271574581174406) (lf 106114751766673) (lf 1089990970954113170) (lf 3375377)) (node (lf 48932092846103) (lf 136901614280857) (lf 51133398212635) (lf 3375457)) (node (lf 1288047087694561294) (lf 1745097) (lf 7047274535) (lf 100066027552796))) (node (node (node (lf 1812045835) (lf 138553095848026) (lf 1812045835) (lf 1812045835)) (lf 15637749897) (lf 62127843434573) (lf 942167)) (node (lf 7674638256168252850312) (lf 133602945163411) (lf 16443416725) (lf 3260709)) (node (lf 7969822190145161576596) (lf 35738222026805) (lf 68725718605909) (lf 3482023)) (node (lf 53330676293663) (lf 1035941177416278150) (lf 136904835915977) (lf 117658348077086))) (node (node (node (lf 112709673787531) (lf 138554572243056) (lf 112709673787531) (lf 112709673787531)) (lf 11879686315) (lf 123709085573265) (lf 136905574121656)) (node (lf 86321931657363) (lf 12685058197) (lf 972895731106496662) (lf 3522875)) (node (lf 120407060603027) (lf 106115557138589) (lf 139103053766813) (lf 3539325)) (node (lf 88521223381137) (lf 15638077641) (lf 138554573168844) (lf 123157516910646)))) (node (node (node (node (lf 2617368583) (lf 123158187999296) (lf 2617368583) (lf 2617368583)) (lf 12081004712) (lf 7315529805) (lf 7718199347)) (node (lf 113809185431691) (lf 35737416622121) (lf 133605092925651) (lf 3187075)) (node (lf 118209782161559) (lf 66524816023607) (lf 136903762043033) (lf 3359055)) (node (lf 121506572181645) (lf 1433759) (lf 123709890896033) (lf 102264782405656))) (node (node (node (lf 40133852274697) (lf 123159664394326) (lf 40133852274697) (lf 40133852274697)) (lf 3825606697) (lf 1504246261309063238) (lf 139104664576181)) (node (lf 82209907429036952849072136) (lf 132504104607913) (lf 7852466261) (lf 3277079)) (node (lf 119307280507029) (lf 136901614182553) (lf 1558295504352788506) (lf 3514795)) (node (lf 10671579287) (lf 47834058006599) (lf 128108608413863) (lf 117658213859356))) (node (node (node (lf 10403029131) (lf 136354475212896) (lf 10403029131) (lf 10403029131)) (lf 102815948431499) (lf 62127843434513) (lf 712759)) (node (lf 5570224147) (lf 1089973376620322962) (lf 5973401671) (lf 3162411)) (node (lf 1269787) (lf 68723570860061) (lf 53332555767837) (lf 3342709)) (node (lf 35736342732817) (lf 7047028807) (lf 136904835670185) (lf 1294366))) (node (node (lf 112710479126669) (lf 11879686285) (lf 132505178579089) (lf 2072701)) (node (lf 954862087250813074) (lf 3825655859) (lf 53332287348809) (lf 3408193)) (node (lf 120407194820755) (lf 139101174472861) (lf 123709890863261) (lf 86871082516496)) (node (lf 123705863938193) (lf 15638012041) (lf 1974385) (lf 133053121708086)))) (node (node (node (node (lf 11208302727) (lf 133053792796736) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 14832738507) (lf 133605898215603)) (node (lf 113811198713999) (lf 62126769446957) (lf 133605361377491) (lf 3350935)) (node (lf 118209782210711) (lf 66524816023577) (lf 136904298930377) (lf 3277139)) (node (lf 8117288054694580748428) (lf 1441187618913452064) (lf 123709823844512) (lf 119856968712216))) (node (node (node (lf 92919001391241) (lf 133055269191766) (lf 92919001391241) (lf 92919001391241)) (lf 12416524455) (lf 114912858267791) (lf 1117027414004367540)) (node (lf 97316510998665) (lf 8855301943827497320616) (lf 14832804051) (lf 3408159)) (node (lf 119309428007063) (lf 1414163272303001626) (lf 120960977617050) (lf 3309929)) (node (lf 18144022470673) (lf 113812943986823) (lf 1044962122311188646) (lf 1277980))) (node (node (node (lf 11476787339) (lf 133056342933606) (lf 11476787339) (lf 11476787339)) (lf 1417261) (lf 62128917192721) (lf 8121131065)) (node (lf 12013707411) (lf 7852204085) (lf 12617969311018801217558) (lf 3522863)) (node (lf 32437673615379) (lf 95509714816837451367415836) (lf 123709890978005) (lf 3449251)) (node (lf 53328528744465) (lf 5973286921) (lf 1941613) (lf 105564793733166))) (node (node (lf 17043571204107) (lf 15906218125) (lf 132506252353681) (lf 1711436585662906428)) (node (lf 17044108140551) (lf 3691405335) (lf 53332287332377) (lf 3547567)) (node (lf 6862900449933387776138) (lf 9298023808194401697964) (lf 9298167940976811344076) (lf 105562780467216)) (node (lf 123708011454617) (lf 1486230763086635018) (lf 1657386792259289136) (lf 113262180548666))))) (node (node (node (node (node (lf 1138823) (lf 1523770) (lf 1138823) (lf 1138823)) (lf 8265006124671624741008) (lf 120410416439435) (lf 132506990543024)) (node (lf 25840603750411) (lf 1360113478899417102) (lf 8855446076609906933904) (lf 139104127525053)) (node (lf 47832447049751) (lf 12416639127) (lf 136903762043093) (lf 3342661)) (node (lf 85837127663781805736280076) (lf 1581231) (lf 9298167940976408625308) (lf 1179664))) (node (node (node (lf 11208417415) (lf 126457662455886) (lf 11208417415) (lf 11208417415)) (lf 127005875298439) (lf 14027432077) (lf 133605831098546)) (node (lf 6420178585566483398790) (lf 106114751783081) (lf 981902380739747986) (lf 3178761)) (node (lf 7896026205551422750854) (lf 136901614297241) (lf 9150562459341049888920) (lf 3490139)) (node (lf 1302559) (lf 869298094524989600) (lf 1982691) (lf 136349643374616))) (node (node (node (lf 900812294652502150) (lf 1785946) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637815465) (lf 113813011087502) (lf 991319)) (node (lf 7674566190327676371080) (lf 11289920813158069854226) (lf 14564368533) (lf 3178789)) (node (lf 119309428007049) (lf 12550824091) (lf 53332555817037) (lf 3285391)) (node (lf 53328528793625) (lf 127007486173319) (lf 136905372803303) (lf 102265185058846))) (node (node (node (lf 42333143965709) (lf 2031736) (lf 42333143965709) (lf 42333143965709)) (lf 4094009357) (lf 132505178595529) (lf 136905641238713)) (node (lf 12013756563) (lf 12685090997) (lf 118761685926086) (lf 3391803)) (node (lf 87421711769739) (lf 103916399599773) (lf 121510733455517) (lf 3416479)) (node (lf 123705863954585) (lf 15638012103) (lf 139104396091597) (lf 113261912113206)))) (node (node (node (node (lf 1105927) (lf 113262583201856) (lf 1105927) (lf 1105927)) (lf 1417385) (lf 119860593516682) (lf 7852679251)) (node (lf 43433863667727) (lf 11745419407) (lf 50033618214931) (lf 139104060407996)) (node (lf 118208171548823) (lf 828762948696850582) (lf 123709622509721) (lf 3162443)) (node (lf 121506840682645) (lf 1532063) (lf 1585320401323032608) (lf 85772107743256))) (node (node (node (lf 1122313) (lf 136353267253326) (lf 1122313) (lf 1122313)) (lf 3825541159) (lf 8707854109071898132620) (lf 136905641320661)) (node (lf 7600842271574514024582) (lf 132504104607917) (lf 1744981) (lf 3457297)) (node (lf 88520954929301) (lf 106115288604825) (lf 1558296054712647754) (lf 3408225)) (node (lf 1288046537603203086) (lf 1745101) (lf 6912794663) (lf 102265050841116))) (node (node (node (lf 5033287691) (lf 126458870415456) (lf 5033287691) (lf 5033287691)) (lf 1400875) (lf 53331750412361) (lf 942135)) (node (lf 7674638256168252833928) (lf 133603213598867) (lf 9003002018649834406036) (lf 3309861)) (node (lf 7969822186296669536392) (lf 35738222026797) (lf 68725718605901) (lf 3506545)) (node (lf 18143888220177) (lf 1035945575462789254) (lf 136904835915945) (lf 119857371365406))) (node (node (node (lf 95118293049483) (lf 136355683172466) (lf 95118293049483) (lf 95118293049483)) (lf 12684992683) (lf 132505178595473) (lf 136905573990584)) (node (lf 99516339626131) (lf 16443220149) (lf 118761685827734) (lf 3277117)) (node (lf 102814874558603) (lf 139101174472885) (lf 139103322218709) (lf 3383707)) (node (lf 106113677893785) (lf 14027399305) (lf 138554573168812) (lf 126456051843126)))) (node (node (node (node (lf 2617434119) (lf 126456722931776) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 5436448781) (lf 134706483716307)) (node (lf 87420906365063) (lf 35737416622097) (lf 118211795902611) (lf 3260675)) (node (lf 118208171532435) (lf 66524279136281) (lf 136904298930389) (lf 3457359)) (node (lf 121508719730837) (lf 864793395251757214) (lf 123709622460577) (lf 105563317338136))) (node (node (node (lf 9740205152083657170950) (lf 126458199326806) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046897705) (lf 1504246261309063182) (lf 139104933028053)) (node (lf 88520417992841) (lf 132503030800529) (lf 5973385237) (lf 3375389)) (node (lf 101715631349911) (lf 7084382990303170461848) (lf 121510733439131) (lf 3539297)) (node (lf 720663361889681550) (lf 12027736550504451858438) (lf 127008828350631) (lf 119857237147676))) (node (node (node (lf 11476770955) (lf 138553498501216) (lf 11476770955) (lf 11476770955)) (lf 102266259734699) (lf 62128917192781) (lf 13798705061769037660214)) (node (lf 5570453523) (lf 3825639475) (lf 5973401623) (lf 3359023)) (node (lf 32437673631771) (lf 68723839311925) (lf 68725987057741) (lf 3211639)) (node (lf 53328528777233) (lf 5973352521) (lf 1080992019110232232) (lf 131951999451166))) (node (node (lf 918820095555379338) (lf 15906250925) (lf 132506252353737) (lf 68726792364093)) (node (lf 954862087519248530) (lf 3825655847) (lf 66526963769431) (lf 3473729)) (node (lf 120407194820747) (lf 139100905971869) (lf 139103322218653) (lf 95667175669776)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 1657386792527921232) (lf 136351656640566)))) (node (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (lf 100616656707719) (lf 15906480331) (lf 134156727894226)) (node (lf 113810124955787) (lf 62126769446953) (lf 120410953375891) (lf 3482023)) (node (lf 118209782145159) (lf 94300641405253634983526424) (lf 123709622395033) (lf 3342675)) (node (lf 8117414157133615939732) (lf 1441187618913386528) (lf 123709823778976) (lf 123155503644696))) (node (node (node (lf 110511187435657) (lf 136353804124246) (lf 110511187435657) (lf 110511187435657)) (lf 11342766217) (lf 114363102478534) (lf 1135041812513849524)) (node (lf 114910844559501) (lf 8855234388183685070992) (lf 16443416787) (lf 3440927)) (node (lf 101715094446217) (lf 1414163272302936090) (lf 120960977551514) (lf 3342697)) (node (lf 35736342749213) (lf 127008023060679) (lf 127558852591782) (lf 131951865233436))) (node (node (node (lf 13624270987) (lf 136354877866086) (lf 13624270987) (lf 13624270987)) (lf 3288703019) (lf 123709085573325) (lf 8121032793)) (node (lf 14161191059) (lf 12416622771) (lf 119311441748167) (lf 3162419)) (node (lf 32437673615371) (lf 106115557187741) (lf 123709890977997) (lf 3187075)) (node (lf 53330676293657) (lf 7047028745) (lf 68727060930637) (lf 1425454))) (node (node (lf 43431850270727) (lf 8707709976289488486540) (lf 8855446076609906966728) (lf 1711436585126035516)) (node (lf 30238650343447) (lf 3691307031) (lf 66526963769417) (lf 3178821)) (node (lf 8043618172539944263826) (lf 9298023808194401697948) (lf 8265136760400524181660) (lf 113259361976336)) (node (lf 123708011454609) (lf 1486237360156401674) (lf 132507057856721) (lf 117660227125306))))) (node (node (node (node (node (lf 1204359) (lf 131953878499386) (lf 1204359) (lf 1204359)) (lf 434217) (lf 119860593524939) (lf 132506722107568)) (node (lf 43432789794827) (lf 1360113478899384334) (lf 8855446076609772716176) (lf 139104597410012)) (node (lf 84023517546404981246148614) (lf 101717107859607) (lf 119311441764505) (lf 3162439)) (node (lf 88521223397525) (lf 1581215) (lf 1843297) (lf 131951059927056))) (node (node (node (lf 13355901063) (lf 1687630) (lf 13355901063) (lf 13355901063)) (lf 819750800968704134) (lf 15906611405) (lf 2007157)) (node (lf 7600842263877932630150) (lf 132503030849705) (lf 1089988771796639890) (lf 3178765)) (node (lf 1253401) (lf 106115288703129) (lf 9150593986187708924056) (lf 3539291)) (node (lf 1288047087694594070) (lf 178126521466952) (lf 1892455) (lf 138548666662936))) (node (node (node (lf 900812294652559497) (lf 131956025983066) (lf 900812294652559497) (lf 900812294652559497)) (lf 12416524425) (lf 1712209) (lf 991287)) (node (lf 7674638247921714299016) (lf 133602945179827) (lf 16443482325) (lf 3195173)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 68725987057755) (lf 3375473)) (node (lf 35736342749201) (lf 127008023044231) (lf 132506789404873) (lf 105563719991326))) (node (node (node (lf 9887797121271134789642) (lf 2064508) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7315365933) (lf 114912858284177) (lf 136904835801273)) (node (lf 14161240211) (lf 12416622741) (lf 972895731106496662) (lf 3473723)) (node (lf 102815008792731) (lf 139100906021037) (lf 139103053766861) (lf 3473789)) (node (lf 123705863954577) (lf 13490512009) (lf 139104396091565) (lf 117659958689846)))) (node (node (node (node (lf 2617319431) (lf 117660629778496) (lf 2617319431) (lf 2617319431)) (lf 1482921) (lf 1679437) (lf 7852679219)) (node (lf 81605370723237347941498886) (lf 1450033) (lf 12470512451469814947858) (lf 1139544861982818492)) (node (lf 100615582834823) (lf 1515577) (lf 136903762043081) (lf 3195211)) (node (lf 121508719763613) (lf 1499311) (lf 1585320401054597152) (lf 86871619387416))) (node (node (node (lf 13745036271623) (lf 138552290541646) (lf 13745036271623) (lf 13745036271623)) (lf 2751782921) (lf 1695823) (lf 136905641320629)) (node (lf 1187857) (lf 132503030833297) (lf 7852433491) (lf 3490065)) (node (lf 84122774184073) (lf 136902151184553) (lf 1558296054712647706) (lf 3473761)) (node (lf 88521357582479) (lf 14228750536) (lf 128108608643271) (lf 105563585773596))) (node (node (node (lf 2885902347) (lf 1835104) (lf 2885902347) (lf 2885902347)) (lf 32438747504683) (lf 62128917192783) (lf 843863)) (node (lf 1543675923) (lf 837769598330101906) (lf 1761367) (lf 3326245)) (node (lf 7969822190145161576584) (lf 35738222026781) (lf 68725718605853) (lf 3539313)) (node (lf 35736342732825) (lf 1646665) (lf 136905372803273) (lf 123155906297886))) (node (node (node (lf 112710479093899) (lf 138555109113976) (lf 112710479093899) (lf 112710479093899)) (lf 15906218155) (lf 132506252353741) (lf 1121530463204868280)) (node (lf 99516339658901) (lf 9002857885867424759956) (lf 118211594469526) (lf 3350935)) (node (lf 120407060603019) (lf 106115557073053) (lf 123709890928797) (lf 83572547584016)) (node (lf 123705863938201) (lf 15638143177) (lf 131957301805228) (lf 1490998)))) (node (node (node (node (lf 9597689991) (lf 1572928) (lf 9597689991) (lf 9597689991)) (lf 56628540203047) (lf 7315628109) (lf 134706483716275)) (node (lf 113809185431687) (lf 62126769446959) (lf 133605361361107) (lf 3285391)) (node (lf 118209782145171) (lf 35737953542169) (lf 123709622493337) (lf 3490127)) (node (lf 121508719730829) (lf 1581121) (lf 123709823844560) (lf 113259898847256))) (node (node (node (lf 84122371432583) (lf 1753174) (lf 84122371432583) (lf 84122371432583)) (lf 7046766601) (lf 1504246261309030414) (lf 139104933028021)) (node (lf 97316511015049) (lf 132504104607889) (lf 7852433429) (lf 3391773)) (node (lf 101715094462601) (lf 9150449853405299277976) (lf 120960977617098) (lf 3178857)) (node (lf 1318945) (lf 118211393167559) (lf 127558852821190) (lf 123155772080156))) (node (node (node (lf 13624254603) (lf 1884262) (lf 13624254603) (lf 13624254603)) (lf 95669055742090) (lf 53331750395921) (lf 2039929)) (node (lf 10134659219) (lf 4094107701) (lf 5839151127) (lf 3457327)) (node (lf 50029859676187) (lf 68723839311917) (lf 53332555702301) (lf 3252619)) (node (lf 53330676293661) (lf 7047094345) (lf 1117020816129196200) (lf 136350046027806))) (node (node (lf 918828891648401546) (lf 12684992653) (lf 123709085524113) (lf 1711436585663037532)) (node (lf 1237015) (lf 3825655831) (lf 53332287348761) (lf 3506497)) (node (lf 120409073868947) (lf 139100905906333) (lf 139103053717661) (lf 100065222246416)) (node (lf 106113677861009) (lf 1663051) (lf 1657386792527921200) (lf 138550679928886)))) (node (node (node (node (lf 10134610055) (lf 138551351017536) (lf 10134610055) (lf 10134610055)) (lf 127005875314855) (lf 13758980237) (lf 134156727894194)) (node (lf 113811198697611) (lf 62126769446929) (lf 133605092909203) (lf 3514795)) (node (lf 6715326495144419672198) (lf 136901614297269) (lf 136904298930329) (lf 3424599)) (node (lf 8117414157133615939724) (lf 1441187618644951072) (lf 123709555343520) (lf 126454038577176))) (node (node (node (lf 110512261243017) (lf 138552827412566) (lf 110512261243017) (lf 110512261243017)) (lf 15637749927) (lf 936862535504150670) (lf 1135043461982617780)) (node (lf 114910844559497) (lf 8855301943827497320592) (lf 14295916693) (lf 3473695)) (node (lf 119307280490633) (lf 12685107379) (lf 120410617757850) (lf 3244397)) (node (lf 53328528793629) (lf 118210990497927) (lf 127008761233574) (lf 136349911810076))) (node (node (node (lf 13624369291) (lf 138553901154406) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 132505178595533) (lf 8121032761)) (node (lf 10403111059) (lf 12685058227) (lf 119311441748119) (lf 3195187)) (node (lf 50029859659787) (lf 139101174472891) (lf 139103322218715) (lf 3219847)) (node (lf 53330676293649) (lf 99135754527527676485877768) (lf 68727060930605) (lf 131953073193006))) (node (node (lf 25840603766799) (lf 1433647) (lf 8265082710607389065360) (lf 139104664527069)) (node (lf 47830836387863) (lf 12416639155) (lf 53332287234073) (lf 3195205)) (node (lf 8043618172539944263818) (lf 9298023808194401632412) (lf 9298167940976811344028) (lf 119856431841296)) (node (lf 7084274890716363292816) (lf 120410416455883) (lf 132507057856689) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f6e14c829f0fb5 0x1f6c3ba82970ef5 0x1f6e1f483ae8eeb 0x21c622283e10881) (w 0x1bc4439c76d0d71 0x1bc243bc1a710eb 0x21d41ce48798eda 0x214428087a290f7)) (q (w 0x5840d3487d90d2 0x1be635086f890ff 0x1b041cf869f0ded 0x220e0b088009103) (w 0x1b52442c511075d 0x72c2c748878eda 0x210c0b088029113 0x2236439872a9117))) (q (q (w 0x1db4371488f8356 0x216422d87828dc7 0x1f5422d87729123 0x22561f585d89127) (w 0x110a44bc23f0bb1 0x1740054899803e 0x227620c87da9137 0x1db43a3489f8886)) (q (w 0x118423383ae9143 0x229620083ae9147 0x1b0a453c05f0015 0x1d5c39f46c38d42) (w 0x1c061d385e30e02 0xe7a357c7330d5d 0x15243de48a9852e 0x1d2c35f48ab908e)))) (q (q (q (w 0xd3c3de48ad8dae 0xe6c1a787b4915f 0x22ce08884ec9163 0x22d632186451069) (w 0x22d442e864f1079 0x22de0b081a8916b 0x194c3fa48b98396 0x191c3f348bb8c8a)) (q (w 0x111245dc8bb107a 0x191c3f6489f913e 0x194442e48bd8c86 0x1e0242ec8bd0fea) (w 0x2a45ec1cb038e 0x1d7436e48bf859a 0x1b7610582c50d8a 0x18fa460c3510731))) (q (q (w 0x6c02248c385d2 0xf841f484ec918b 0x232645681a8918f 0x1a22465c2dd059d) (w 0x1bc2137c26d04de 0x1b2c10548cd8dc6 0x12e444e46978d2e 0x14ec2cd859d0d97)) (q (w 0x88c2dc489d8a7a 0x23462898670919f 0x6aa469c62b0c41 0x84a46ac39d10ea) (w 0x14742cf48d7864e 0x1d8c3b2872c91b3 0x2376399873091b7 0x23862c688df8dee))))) (q (q (q (q (w 0x167a38ac74b0e29 0x1ccc38b48e388ea 0xdb410947178db2 0x239e446858c91cb) (w 0x23a63b187650de5 0x23ae0b5816f0015 0x5a4476c16d0015 0x23c63b6872091df)) (q (w 0x1a7c37448f38e56 0x1b963b286e491eb 0x23d439248f78d76 0x23bc47587fe91eb) (w 0x23ee478876091f3 0x2a47ec8e10739 0x1c1247fc16302ca 0x240636783a70d36))) (q (q (w 0x15c42b68463075d 0x10f2481c59b0b3e 0x127400549058782 0x15c42b683ae920f) (w 0x235e19688d69213 0xfea442c5071109 0xe9c37e86930e1a 0x243624d84e49217)) (q (w 0xa1c36bc69d0dad 0x274005490f8dea 0x1a8c36a82869223 0x5fc004817c8d47) (w 0x5fe22e83ae82fb 0x166c2ce851d0a2e 0x244e0ba800a8dab 0xb0c19d491582e6)))) (q (q (q (w 0x1c7e3ad871e922f 0x1d3a35cc8a10d71 0x1f923adc5fb0d42 0x1f8a450c82d0c8e) (w 0x1f2a48cc80f0ca6 0x1b6a48dc7c30ca6 0x159c1d7491d8d42 0x1f9c27a87f4923f)) (q (w 0x1d943b149218fd6 0x1b0634f86c08ec7 0x214a491c5130cd9 0x24963f588130626) (w 0x82c370875f0d8d 0x20cc32288528d8f 0x1bf637e83a69067 0x249e3fe86451011))) (q (q (w 0x24a6286851f1175 0x24ae3e186470fad 0x1a6e105869b0d9d 0xb661d382d90e0a) (w 0xe72367c62b0cd9 0x106c204492d91be 0x1b1e363831c925f 0x24c640e86411035)) (q (w 0x24ce3f186471039 0x24d63f5864710a5 0x1a7e34f87310b1a 0x203e407864b1035) (w 0xe7240dc62b0c3d 0x1db43894937921e 0x1c8a3b6c72b0e27 0x18ac33449398eca)))))) (q (q (q (q (q (w 0x24f638a86be9277 0x1794302493f886e 0x86c2e485bc9283 0x13240ca80f48437) (w 0x174052419585d6 0xeba4a1c443087a 0x11742ce843d0836 0x251e2028536928b)) (q (w 0x1f02111c2230b79 0x1ee24a4c351069e 0x219a4a5c803069e 0x6aa4a6c7bb06b2) (w 0x15a40cd494f9102 0x1edc0ab884092a3 0xa1c45681aa92a7 0x255e24a84e892ab))) (q (q (w 0x256611c823f0c0d 0x256e32786491075 0x25761f483ef0c0d 0x11141f48419090d) (w 0x1a743a4495f8886 0x21542a7884092c3 0xeb424349638f6e 0xf1422149658756)) (q (w 0x25a614a839e92cf 0x102a4b5c90f073d 0x108c2f8496d8832 0x14fa4b7c6070c06) (w 0xae2497c53b125e 0x23a41cd49718482 0x25d612483f492e7 0x25de08c81150015)))) (q (q (q (w 0x244e06f81191225 0x1a424bcc2410425 0x82c00186c50eba 0x25f6147860492f7) (w 0x1a4634986910005 0x110a349c3e10799 0x1a4c220497f804e 0xc4c3d24693888a)) (q (w 0x233419e49818622 0x261623283ae9307 0x19f2350c6a10dd5 0x1b8c3b046eb8bb6) (w 0x1d2434e86f4930f 0x1d262b1891e8d3b 0x130c31d491f8a6e 0x5de0bb853a9313))) (q (q (w 0x262e34682ed0d0d 0x18024c6c4650885 0x1d74386498f8b8e 0x264623485968e1b) (w 0x1e1a4c9c6350d15 0xa5c3efc7df052a 0x1dd43ef499584fe 0xc5618a881c8fbf)) (q (w 0x13bc27483e30795 0x2666073800a932f 0x14244cdc3b709d9 0x267e24d853e933b) (w 0xeba4d0c3c10889 0x15741d749a3876e 0x9401484ee934b 0x26a626083ae934f))))) (q (q (q (q (w 0x26ae21088c709d2 0x13b24d6c3b70879 0x9142eb46cb8d96 0xeba2ebc6010c0a) (w 0x14241d749af8986 0x9c41bc49b18a06 0x26d61e184ee9367 0xeba4dbc51b075d)) (q (w 0x176c4be49b987c6 0xcde106833692fb 0x231c4ddc4bb075d 0x19c4174863c937b) (w 0x156c4d249bf8cd2 0x1a2c13c85ee9383 0xafa4e2c6871387 0x166a15fc2c1041a))) (q (q (w 0x189c33441b18362 0x170433842c18b82 0xb7419a49c7861e 0x19b412485d49393) (w 0x118c0bf49cb8cd2 0x2736234843c82ff 0x18fa36dc75b0db5 0x1a0e341875b85da)) (q (w 0x273e036836f0331 0xeba4e8c4bb0b35 0x10842cd49d388ea 0xeb429289d58b3e) (w 0x7c00545258752 0x2406480820a93af 0x27662ce83e90b35 0xf224edc4c30d0d)))) (q (q (q (w 0x24b42c549dd87c6 0x15fc1d6858093bf 0x160622d858e8aff 0x1d324f0c05f0889) (w 0x126c27449e38e66 0x22ce44288b293cb 0x14ea4f3c4c70c39 0x92433649e98ac2)) (q (w 0xf8c27449eb8cd2 0x10a406349ed89de 0x9a448049ef8842 0x27ce446858a93e3) (w 0x106c29d49f5834e 0xd040bd49f78a7e 0x3fc0d3434181ca 0x27ee3b286ba93f3))) (q (q (w 0x71c19d88f70351 0xf842de49fd86a2 0x142c27449ff87d6 0x280e13c86869403) (w 0x14ec29b805f0811 0x28161ac839a8813 0x165c2cd81f30901 0x17c2503c3ad0756)) (q (w 0xf9c0224a09884e 0x1714303401d803a 0x1c8e4fd87229417 0x27ee28e8517075d) (w 0x274a4dbc515136d 0x9d450449d388de 0xeba504c6070c02 0x28364ae86030bd2))))))) (q (q (q (q (q (q (w 0x6a4507c88d0b1d 0x284e04084511423 0x1e3250ac155034d 0x11250bc76f0376) (w 0x286606680c9002e 0x14c250dc3c109dd 0x844a14a1d8a8e 0x1642204a1f8886)) (q (w 0x23cc2c54a2180be 0x10a511c52f11e7 0x1bbc3884043848e 0x289600183fb0d32) (w 0x1882398c9e30e61 0x283c0d349e38586 0x28a622785f4944f 0x28ae10f85c90b71))) (q (q (w 0x8a2516c44d0b1d 0x1c141d34a2f8472 0x28c601b81468e0b 0x19a2519c8e90cf9) (w 0x22340d34a358bfa 0x139401384e8946f 0x1104011843c9473 0x28f61a9833a9477)) (q (w 0x28fe51c83cb09c9 0x290621e8a3b0799 0x272a521c44f0bf1 0x142c2cb4a458a16) (w 0x109c2118596948f 0x16e411d86709493 0x87c2dc4a4b8b9a 0xb1c30f4a4d8b9a)))) (q (q (q (w 0xa41e44a4f8c5e 0x16fa1e4c5b70b72 0x225c2df4a51878a 0x171433448978b6e) (w 0x2956010844294a7 0x175252bc62b0d0d 0xb1c3104a59847e 0xc942914a5b8c5e)) (q (w 0x297e0b0853094bb 0x139427781130a4d 0x1c0e38183a694c3 0x187431282e30c7d) (w 0x7a60f489d494c7 0x19b2532c50b147d 0x1ccc3924a678a32 0x1cce0bc853e8e4b))) (q (q (w 0x1a1a390c8790e41 0x242434348798ada 0x29ae1e084e494d3 0x6a2536c5c50c01) (w 0xc441cf4a6f8102 0x20449f81a894e3 0xc86190866c927f 0x1f7a462c23d1189)) (q (w 0x131c34147df872e 0x281e2b78a068d07 0xa4a2c3a91289 0x1a5400146998d32) (w 0x1a56362820a8007 0x82a362c6c90415 0x1bfc1d3420b8d9a 0xf7e38583de874f))))) (q (q (q (q (w 0x1952364c7550ca9 0x1d9435b46558eb2 0x1ab63a586ac8d6f 0x1c1a358c6fb0d61) (w 0x1d7435446cd8eba 0x1b463ae86d08d53 0x1b7a369c75d0da5 0x1d7c38746df8ebe)) (q (w 0xe9e3af83a68df7 0xa362c7570d89 0x1ca438140038e8a 0x1a6637786988dff) (w 0x28f2377c1c91425 0xc04465470382b2 0x1c2e00d82288e0f 0x1812387c34f0735))) (q (q (w 0xffc5204729884e 0x1d2e2f285d68e8b 0x18923aac4bb13cd 0x6a23abc61f097a) (w 0x1d7621c8759927a 0x10f43afc05d0815 0x9d42f847658886 0x21e24f3c6010c0e)) (q (w 0xd5c34d48799386 0x270e3168a5286af 0x284e1a8869d0739 0xe7251ec9610bf1) (w 0x3a42524a339466 0x11c40f9859c94e7 0xab41094a758ae6 0x29e6244862094ef)))) (q (q (q (w 0x1d6421a4a7b8586 0x29f604084530eb3 0x28ca53fc5c51411 0x180430385db051e) (w 0x9c415c4a338b8a 0x1804302868d0b92 0x4740054a818bca 0xf1c0054a83822e)) (q (w 0x126c20c8536950b 0x13ba543c55d148e 0x14544e14a89878e 0x2a3647d852e9517) (w 0x2a3e194832f0425 0x19ea548c7230a5d 0x2a361a98159151a 0x17400283cd0885))) (q (q (w 0x2a56520840b1527 0x13b254bc3690d15 0x1bfc3a04a9981ee 0x153c54645e18bc2) (w 0xdae1b582128e83 0x183438189870cf5 0x2712306c54f0c26 0x18d434346138c6a)) (q (w 0x27162e283c8930f 0x2a361cf869d0bf5 0x14ba160c2c10bf5 0x3ca54dc1570a9e) (w 0x2a760d1819f01b2 0x277a54fc02309dd 0x4342744aa183ae 0x15dc2bc83ae9547)))))) (q (q (q (q (q (w 0x276e26089da954b 0x2a9e15a82af0425 0x12a2554c1dd0735 0x2aae27684e501c6) (w 0x2ab61de85c70b6d 0x180a557c3bd0b6d 0x13b2558c60507d6 0x124c30e4ab3821a)) (q (w 0x2ade10f85bc956b 0x13b255ac6311569 0x171c4f34ab98226 0x38c0054abb8752) (w 0x10cc02683fc957b 0x47454443fd886e 0x1cf634d873c8867 0x162a544c3bd09c9))) (q (q (w 0x162a55fc67b11b6 0x2b0e1cd8ac191be 0x171c4f6830b0b79 0xf942dc4ac5877a) (w 0xd3c5504ac78b7e 0x2b261e384ec9543 0x2a565c8e7034d 0x129a566c1110216)) (q (w 0x1672253c53d01ce 0x140c2cd4acf93a6 0xf845554ad1959e 0xef45554ad38756) (w 0xd9c1094ad58756 0x2a4654881a695af 0xeba3a9c69b0ea5 0x19aa56cc5690aca)))) (q (q (q (w 0xe6c33d830f0c4e 0x1cd439686f90ec6 0x28ce51984470b1a 0x28ca56dc1191591) (w 0x1c3437e4a338b8a 0xa4113470d87fa 0x2b7e2f2868695bb 0x2b762dc8add0b6d)) (q (w 0x16e452586710606 0x2b8e2e783ae95c3 0x2b962878505075d 0x2aba573c5cb0b6d) (w 0x4745644aaf8b96 0x16dc1f183c895d3 0x148428c83ae95d7 0x2bbe07f8a2695db))) (q (q (w 0x294c578c4c7137d 0x10843ed4af38b8a 0x173c4df47db8982 0x129c29b4af58756) (w 0x2bde1728212894f 0x6aa57cc3310ce1 0xe6a094c0b30252 0x5ac29d4afb86a2)) (q (w 0x2bfe1a8839c95fb 0x9411d8307044d 0x2b82183c4ed0b76 0xc7c33545bb8b8a) (w 0xc1c3384b018c6e 0x26fa582c3bd1607 0x19b2583c3ab07d6 0xc8c1094b09863e))))) (q (q (q (q (w 0x2c3619186709617 0x18dc1094b0f8b9a 0x284e50985fa9623 0x2c4e2ea820f0c79) (w 0xdd458ac3770425 0x2c661a889de962f 0x19ea584c62f1611 0xd44519497392e6)) (q (w 0x2c761f48aba9637 0x2c7e213841d0a6d 0x2b92590c56714ad 0xeba591c49b163e) (w 0xc943364b258842 0x18bc1648620964f 0x2b945918b209653 0x2c8e03880c29643))) (q (q (w 0x295c34483690af9 0x179c3444b2b8c56 0xebc2f28a56965b 0x1874539861e965f) (w 0x2cc61e085b694e7 0x290621e83e31481 0x13b2253c3ff094d 0x272a44cc3c31132)) (q (w 0xeba599c3ab0c6a 0x24c0054b35897a 0xeba59cc097166f 0x184c1d74b3b8c6a) (w 0x129e1d684a68c27 0x261e3a48987075d 0x17e259ec89b0885 0x2b6429e4b3f8e62)))) (q (q (q (w 0xeac1db8aaa9683 0x2d1602d84409687 0x2392384c3a70e11 0xeac2be48e586e2) (w 0x2d2608281aa968f 0x18a25a5c021044d 0x26a23a8c6ff0ea2 0x1d4c3144b4d8836)) (q (w 0x127c08b84e88c53 0x2d3e316861c8ea7 0x24145a8c41d0c01 0x26125a9c45f0b8a) (w 0x173c4f3498588be 0x26b25aac3af08ca 0x127c27449ad88ca 0x2d6624b861c96af))) (q (q (w 0x1d525adc2410c0d 0x1d7c2214b5d8b46 0xb3a3afc3c1120a 0x2d444f34b5f85be) (w 0x2d8620d89ba96a3 0x163a5b1c2c30c3d 0x17d62fa8b658e62 0x2bf2528c22514a1)) (q (w 0xf142de4afd8942 0x12e42544b67844a 0x13b40718a6a96d3 0x37c50d4b6b8782) (w 0xfbc44b4b6d81ce 0x179c1094b6f8b6e 0x1734199867096e3 0x2b9e1dc8ae696e7)))))))) (q (q (q (q (q (q (q (w 0x19aa5bac423075d 0x17ea5bbc5cd0646 0x116c2c08b798e62 0x2df61dd844296f7) (w 0x6d2559c8851565 0xf8c3b24b7f82c6 0x19b25c1c3a91703 0x109c3444b858c6e)) (q (w 0x198c1d788e5170f 0x2e2626083ef0ba2 0x1a3434585e51675 0x2e2e2e785d111ca) (w 0x19a25c6c4c7075d 0x24225c7c6870fb6 0x2e462cf859d0a36 0x2e4e1d784270c01))) (q (q (w 0x26da5cac5e7151d 0xcbc3384b9788ba 0x2e6e24884089733 0x2e2a5cec6630c01) (w 0x130c31e4b899712 0x116c59f85809717 0x2e7e0ac852e967f 0x13b25d0c0251579)) (q (w 0x1b4c1284ba38786 0x24400542518d2a 0x2c662a38b188da7 0x2e9645d83c110b9) (w 0x98c20a84b505b1 0x98e0c281830466 0x1e4216cc31b0fe9 0x238457f4415821a)))) (q (q (q (w 0x140420a44b58a8e 0x10562c387f51242 0x248622284610815 0x227a5d3c3530cf9) (w 0x26d41e184ed0972 0x140418d8ac29753 0xe6c16d867a9757 0xa4c34a42db86aa)) (q (w 0x15bc1d74bad8522 0x2ec62cb8baf8ae6 0xe6a5d9c5491541 0x25025dac34b062e) (w 0xa4c105494188e6 0xb7c109420b8522 0x130c25c861c976f 0x77c14a84b49773))) (q (q (w 0x2ef604f84449777 0x1a2a5dfc4b90949 0x13044d24bc185be 0x14f40738536934b) (w 0x2f16235859c9787 0x68a1b5c36f06d5 0x286206cc19f01b2 0x2f1e066824b07e6)) (q (w 0x2f26164862f0c3d 0x1da5e5c2710c09 0x1de0cd819d04ee 0xeba5e6c1570351) (w 0x144c3ce4bcf8772 0x11a492c311124a 0x1ea2023c145048e 0x2942204bd183aa))))) (q (q (q (q (w 0xf0c04b844297a7 0x2f5e3a4853a97ab 0x272a578caf10cd1 0x13b24dfc9bf1626) (w 0x1892589c4e51742 0x1b6c1434bd98b46 0x2f6e20c847e8db7 0x2c924c1c9830739)) (q (w 0x2f7629f853d0976 0x189430e82e3059d 0x25b64b6844297bf 0x265a365c6cb0885) (w 0x126c3124be1893a 0x1874171862497c7 0x97c4bd4be58936 0x2f94167862492f7))) (q (q (w 0x25244024be58936 0x16fc11f822697cf 0x7743cd4be98b6e 0xd3c0e9839c97d7) (w 0x2fbe24f85a497db 0x13b2492c9250fd5 0x2fc61e189b50972 0xa54428846d0f01)) (q (w 0xfbc2de4bf3852e 0x14ec4fb89a897eb 0x16fa5fbc4e913da 0xf845ee4bf98782) (w 0x2ff6222844117f7 0x2fa25ffc3bd075d 0x109c2be4c018782 0x19aa601c68b0d12)))) (q (q (q (w 0x1f72602c2d105c6 0xe443f74c07852e 0x29c614b8a709813 0xf044d086cb1435) (w 0x302e1e085bc8d97 0x13b24cdc99b075d 0x962606c3ef07ca 0x8c2df4c0f80b6)) (q (w 0xef42764c118042 0x305614a8afe9827 0x305e00280090245 0x263260cc2171099) (w 0x17142dc498d8776 0x167c2b7817e9837 0x2844b34c1d8b36 0x30861dc8bf4983f))) (q (q (w 0x84a611c40b0889 0xee44844c2584f2 0x30a630585a4984f 0x84a615c3e50799) (w 0xf8c1e64c2d84fa 0x30c62e78600985f 0x30ce041808d0ee5 0x30cc3e4807f0ef9)) (q (w 0x30d622985fa9867 0x1faa2fac44f0be9 0xa5c4a74c199832 0x30e603980cc986f) (w 0x204c3e381c90ef5 0x1f240aa87b09877 0x5543de4c3d8ff6 0x162a61fc8070faa)))))) (q (q (q (q (q (w 0x3f44a74c418ab2 0x1fa432988309887 0xfa41f5866e988b 0x203404687c6988f) (w 0x312e1e2802a9893 0x522626c4bb0949 0x116c4144c4f8072 0x15243e04c5188a2)) (q (w 0x14043cd4c538a8e 0x274c3034c559092 0xac287804698af 0x15243d6404789da) (w 0x127c4cb4c599002 0x1ed42ac884a932f 0x27542c14c5398a6 0x18ac3444c5b8b36))) (q (q (w 0x1bae3b186ea98bb 0x1a2c34484270bdd 0x29e63138a788bdf 0x317e1d483ab0b05) (w 0x47a4b1cc5312c5 0xeba629c4e91472 0x84a630c47108ee 0x1d242be4c638546)) (q (w 0x131c55284211212 0x19b41f78a5898cb 0x3c01a4a598cd6 0xea4242400f87b6) (w 0xeb423f40358906 0x120e04b800a87b7 0x522242c44f0b19 0x31a60fb8c67807a)))) (q (q (q (w 0x31ae1d589d31575 0x31963448c650d19 0x1392636c5c50c05 0x17c0bd4c6f8b5e) (w 0x18dc1b1868898e3 0x31d6120860898e7 0x1a1a63bc9d30b2d 0x11e41d74c798c6e)) (q (w 0x31f62e287d098f7 0x12a455580070795 0xdd61ba868a8797 0x176263fcae5177d) (w 0x926333824907de 0xeba640c5470f99 0xc2c2764c838b96 0xdf4108837e990b))) (q (q (w 0xdfe20d876486fb 0x27542cd83eb1719 0x2e3633686710b3e 0xb8c30c80e905a1) (w 0xeac1d68480990f 0x157420185389913 0x13941f28a3e8a73 0xea44fd88e29917)) (q (w 0x24ac3288c7c991b 0x11ec6194c7d8f86 0x102c4384c8f88d2 0x17444b74c918752) (w 0x13941f286709927 0x1dcc0ef87ce992b 0x113c3f248bd917a 0x158444e4c978fe2))))) (q (q (q (q (w 0x1674281817e913b 0x326e4d8859e9933 0x26ba64ec0ef02a1 0x1f6c632868b0846) (w 0x75c47e49af87d2 0x14244d248fd869e 0x327e0f3859c934b 0x32861d483ad0a45)) (q (w 0x30ea651c3830fdd 0x8bc0074c3b917a 0x8be1f48ad2801f 0x2492569c3e91705) (w 0x143c64a4397872e 0x25161d68944924b 0x1d125c1c20d1925 0x286c49747458752))) (q (q (w 0x2a400280aa925f 0x2ae2878b428153 0x2eaa306c3530c19 0x7c54f4bab83ba) (w 0x324e3278802953f 0x1e2a64ac8dd0b15 0x2c2a652c82f08a2 0x7443d74b0b863e)) (q (w 0x16e456385d8994f 0x16744d4859e8bb3 0x12042cb49a98a4a 0x2b1e1d583ad0976) (w 0x170a03ec07d0165 0xbb4335473d8e7a 0x1e04229882285db 0x180421589e69953)))) (q (q (q (w 0x32b625e84e89957 0x26c247dc8fb0cf5 0x1d413e4caf8ae6 0x12f431e40758bd6) (w 0x1bb634b86ec8c7b 0x1872658c4c7137d 0x126c51c4cb38936 0x32de07d8698996b)) (q (w 0x19c265cc5c11869 0x2b5a65dc3eb07d2 0x29e433d4cbd86c6 0x2e2c3384a798a5e) (w 0x2dac0054b8b8cd6 0x32fe19a866c96d7 0x1a2a660c4d90355 0x1a043014a039406))) (q (q (w 0x26bc30346818cd6 0xacc2e88cc38ce2 0x17946328604998b 0x19b2663c635075e) (w 0x330c2e78cc71712 0x1a242ff866a9713 0x330e0aa87b48bff 0x2e22663c1a9116e)) (q (w 0x171456e45ff8bfe 0x331458885fe9993 0x23942ffcb89055a 0xcec0aa87ba9713) (w 0x331666386bb0dca 0x330a665c62b0cd5 0x17443404cc382c2 0x17fe2ff8b890566))))))) (q (q (q (q (q (q (w 0x24242cd4681972a 0x2a3e54785fe9713 0x2cb24ddc9bb1471 0x17fc3018b2d8cca) (w 0x1a045478371055a 0x1a06328885a8bff 0x1e6608280fd0f31 0x1dba547c2e90425)) (q (w 0x2e563dd81d503a2 0x33360ac81610f51 0x1ff2667c1570f59 0x33463c987c501fe) (w 0x1e643c880ff0fcd 0x7143c047998fa6 0x126c5fb4cd38382 0xf941f7890c99ab))) (q (q (w 0xf841f4890c99af 0x2c2028c8a99b3 0x243431085af01c2 0x2d342638755196a) (w 0x33544cf8cd7075e 0x336e24d853b13ee 0x223e242808d111d 0xe6a66ec2970739)) (q (w 0x170a66fc3110386 0x2a118c5ab0462 0x17345cc4ce18222 0xcac18f811e9733) (w 0x208a671c009000a 0x2344aa4ce5811a 0x1046208890a99cf 0x18e2674c7231535)))) (q (q (q (w 0x1cc2bd46398986 0x253a675c19d0332 0x2062676c29500fe 0x205a3bac9950eea) (w 0xaea677c8671182 0x15cc4fd4cf18482 0x23660f288d899e7 0x32219bc211066d)) (q (w 0x6a267ac27b04ea 0x1bfa67bc16100fe 0xd541ab4cf98aa2 0x15542a8870486ab) (w 0x2d8e3138b6286af 0x33e227ec4fd1459 0x8d439e4a2d8aaa 0xa1400982188e7b))) (q (q (w 0x1a40cc40138506 0x1a5436880128433 0x5de25081768027 0x1c02368c09712cd) (w 0x151c2c64701882e 0x33ee2028ba099f3 0x25cc3b486611929 0x196456147698cf6)) (q (w 0x110232cc7690cb6 0x1a4232dc093080a 0x1714335415d82ba 0x2b0e28f866c8ed3) (w 0x25f633e897d0739 0x84a64ac47b0c09 0x11ac2cf4cfd80e2 0x166c2b78c6099ff))))) (q (q (q (q (w 0x27ee53a89fb0b3e 0x1292680c29f1869 0x274a3abc6250eae 0x24e453c4d039516) (w 0x116c67c4a798ec6 0x3416630859e99f3 0x341e0b085471595 0x168a558cab10e91)) (q (w 0x5fc2cb4d098b9a 0x34362a48b9e9a17 0x166a687c5cf18ad 0x3182688cacf0a2a) (w 0x344e2cd859d0a2e 0xcea68ac62b0d15 0x29b268bc39b05e6 0x130c5064d19888e))) (q (q (w 0x257421383ae941b 0x56c0ae4d1b8c0a 0x57617d81ac82b7 0x238a68ec15b0d29) (w 0x26dc2cf4d1f936e 0x34862b7857302fe 0x16742cf8573136d 0x34962f283ae9a47)) (q (w 0xb3a693c6351309 0x18c43454d2981d2 0x346e2608d1a9a57 0xa12696c3311585) (w 0x58453c4d2f915a 0x34c60b089170a8e 0x2b8a5acc62d16b1 0x17a630286070bd2)))) (q (q (q (w 0x1782239c47318f5 0x104c25987510412 0xf543b1867d0cf6 0xe7425a8b190de6) (w 0x21fa104c54706a2 0x190441d441381ee 0x426084800a8ea3 0x332c68a83ef1549)) (q (w 0x113c2fd483b8d9e 0x11e43034ae392c2 0x14843384c7b8b8e 0x56a290c3250b96) (w 0x23445b4d33802a 0x34de4db859a9a6b 0x21b2689c1f91a25 0x212269cc6450c96))) (q (q (w 0x1aea69dc86f0a8e 0x135c51b4d3d94f2 0x2a4251bca230b16 0x134651b84d109aa) (w 0xd6a51bc6530fdd 0x151c33d435b8dda 0x2a4603f88d48ddb 0x31b269fc3590f61)) (q (w 0x2a426a0c27904e2 0x31443c24a91852a 0x350e2e8821298a3 0x1fb24fac15713e9) (w 0x20826a2c6530c9e 0x162c2c7854708a2 0x13041f785229a8f 0x181a6a4c66d0cd6)))))) (q (q (q (q (q (w 0x352e23685d1056a 0x1e426a6c08d186d 0x1e5216cc98105b2 0x1e8218ac981062a) (w 0xe3c3ee49818622 0x354604681aa9a9f 0x18ac4314d5381fe 0x18dc195866c9aab)) (q (w 0x35663158a729aaf 0x356e31589eb0425 0x27d256ec23915b9 0x113c41349f58a92) (w 0x357e2fc88189abb 0x1cbc37c8961073a 0x28f435f4d618e6a 0x290e14b8a42947b))) (q (q (w 0x358e52187310909 0x218424287311451 0x113c5bc84848e63 0x1e2c2a3877e9acb) (w 0x320664087d89acf 0x35a63de835910d5 0x22a26b5c1a90fa5 0x35be2428d6d91be)) (q (w 0x13426b8c35110cd 0xd3c3dd44d182c2 0x35d614a87849ae7 0x2402363c2d50d8d) (w 0x33dc3c24d778a86 0x35ee32288649af3 0x1ba41ce82810679 0x191c3df42818dee)))) (q (q (q (w 0x17143384d7d8f56 0x3606112800a9aff 0x43c04b82251895 0xaec0614c4b806e) (w 0x1400381809b07 0x361e1a4827c9b0b 0x218a6c4c6350cd9 0x15144804d8b8c96)) (q (w 0xbd417b8ce69203 0x1bc417e86a299cf 0x36362e486068d47 0x345a6c7c6411055) (w 0x1aec43986e50de2 0x364603480c49a2f 0x364e0eb81df0ee1 0x1d4669c87511079))) (q (q (w 0x19b241ecd810b45 0x218269cc32b0c5e 0x113c4304d81852e 0x20da6cbc8271b2b) (w 0x19443f34d99946e 0x21a23f3cd45106a 0x17343354d45890a 0x192c42d4d9b8666)) (q (w 0x1f424adc95b106a 0x1ec26cec7d70c86 0x8f43854d9f83ae 0x180c13c896e847b) (w 0x219c2a388448c07 0xdec13b819a8e17 0x187c07488ca9b43 0x2f6c5364da38c3a))))) (q (q (q (q (w 0x3696317866a97b7 0x1eba6d3c1bf0f5d 0x17945364da98a92 0x193432487ec9b57) (w 0x1fb434087f28fdb 0x36b632687ee8d03 0x35e64028d790fa5 0x33de3e48cf70ef9)) (q (w 0x36be2a488e71799 0x36c642486470fd1 0x36ce0df81c90ee1 0xdb6108836d0bdd) (w 0x36d643082990f09 0x36de3fb864710dd 0x2f466d98bd10ee5 0x36ce3fd808d0f89))) (q (q (w 0x28526dcc64910ad 0x1bac3024dbb837e 0x36f632387888dd7 0x36fe3f086471011) (w 0x21126e0c1bb0f6d 0x77440c4d799af2 0x7143ca4dc38f46 0x7743c74dc58396)) (q (w 0x191c4344dc78396 0x19443cf4dc98fe2 0x6fc3c64dcb8f22 0x7443d44dcd838a) (w 0x20b26e6cdcd0f1e 0x1dba6e7c7970a02 0x373c22887890a02 0x4a26e8c58b0b1a)))) (q (q (q (w 0x2e12094c6c30d62 0x20c3c24b85863e 0x1e9c280886e9ba7 0x1e5c61e89f88a03) (w 0x162c2a38ca49bab 0x151c2804ca58b1e 0x13dc41f45019ba2 0x1404652483f8f4e)) (q (w 0x32962d688568a03 0x16346e7844f10f9 0x1e3a43ec5870b16 0x1dba6e7c1c903b6) (w 0x373e6e78773038a 0x21946ebc645106d 0x20c432788429bb3 0x377627b879e9bb7))) (q (q (w 0x20c642486451061 0x377e3df86450f65 0x378641c864510d1 0x378e3d181d10f79) (w 0x6640cf84c901e5 0x7c415583a49bcb 0x2ee42e985229bcf 0x30f22e9cccb0d9e)) (q (w 0x30f60d581a7011a 0x359c4258c551a8d 0xe92280cdd10a02 0xdbc6f34c5586d6) (w 0x37462da84ee9a8f 0x379e40581611095 0x24146f4c41d0c09 0x2dbc2764deb8ebe))))))))) (q (q (q (q (q (q (q (q (w 0x37be0a981a09bdb 0x35e26f8c4210af5 0x190c42b4df38d86 0x127c0054df590ca) (w 0x1dfc0b087789bef 0x37e60d581a700fe 0x216a6fdc3ad0a4d 0x216e43286410c86)) (q (w 0x33de3fd8cf71041 0x37f640388b7108d 0x24126f6c3c11bd9 0x22545358ad519f6) (w 0xf045988b6f112e 0x190443445d98bb2 0x33ee6c7882c912f 0x20aa6c7c64910b1))) (q (q (w 0x2fe2415c8250c92 0xf042764dff8b4a 0x36cc0b088209c03 0x380e0d581a7011a) (w 0x13a427783e30a4d 0x29663158a589c0b 0x1ffa703c3c1113d 0x32b431d4c5998b2)) (q (w 0xec4530463b9312 0x32b62e4896e9313 0x2772704c20d0566 0x3152705c02709c2) (w 0x55c3ff4c5583da 0x16b421b4e0d8f5a 0x247438982870b5b 0x30d4707c74f0e8e)))) (q (q (q (w 0xa41144e118532 0x385614c8b7a9c27 0x385e50a887f0f69 0x386610f82450b71) (w 0xe92464c8c90509 0x20da70dc35d03da 0x387e42b8e1d8c9e 0x38863d184f71071)) (q (w 0x388e3b8845b0f79 0x389642c864f1071 0x1ece3dc864f0f65 0x389e3c984f70ff9) (w 0x17b42f5842319e9 0x210c32188488bd7 0x5d60ba8cd48bdb 0x21e23bac27f0ee9))) (q (q (w 0x12e456348798ada 0x343e1d58d0e958f 0x2a424fdc1eb13f5 0x71c6764a91838e) (w 0x4a60e0812899db 0x2c1a43cc63110f1 0x6fc4fa4b0787d2 0x36be0df8dae93eb)) (q (w 0x1dc21edc3ab07b5 0x1eea714c77f0a92 0x3fc50a4e2b82b2 0x38be0e087709c5b) (w 0x38ba50bca170f1d 0x2b3a717ca170372 0x26a228bc59b0a2e 0x1496292859f1702))))) (q (q (q (q (w 0x20025c0c55f0b39 0x331a3fec7fd09ea 0x37043e74e318d86 0x1f425e8cbd10f02) (w 0x200c3cf87b91c5a 0x6e43db4835906a 0x38b60e087889b83 0x359a54cc3b11531)) (q (w 0x29ec5cf4e3388b6 0x38d637188f10676 0x2fe46f6823f0bb1 0x126c29b45d99662) (w 0x38de0aa833a9bdb 0x6e43d04e3986a6 0x304e60983ae9c77 0x38f649c852f1089))) (q (q (w 0x2ffa544ca89075d 0x104a71fc4ed13aa 0x31ac1d744138d86 0x1de403f8bcc98d7) (w 0x1dca720c7ff0f5a 0x38bc50b87a9039a 0x37566ea87c8942f 0x214a3fec7fd1011)) (q (w 0x1f32717c84d0c86 0x1f12721cccd1986 0x371c3e34e419c82 0x76c3bd4e459b8a) (w 0x391e321881483b7 0x39263fc81dd0f25 0x229e29d88a70a6d 0x2d02725c3910fa1)))) (q (q (q (w 0xe0c40b4b4182de 0x393e0df87d29c9b 0x17ea728c6f91151 0x197c7284b6596ca) (w 0xa5c2c78b650e6a 0x17ec34e88a89ca3 0x394e14b865d0cc2 0x1f4a0edc1db0f29)) (q (w 0x7ac0a34e558722 0x369c3e34e5781d6 0x13d427488369b4f 0x12bc48544f589e2) (w 0x3812485c5310a5e 0x123c08384ad024e 0x1a64001871d0d66 0x21fc45b801101a6))) (q (q (w 0x288c39a84890d86 0xe0b085870b16 0x4404786a90d29 0xa7c14e829b0696) (w 0xe6c43f88b7090a 0x1be4361872b073e 0x584297872711e2 0xe7c32f85fa811f)) (q (w 0x49e2498620820f 0x204232fc1eb0331 0x72c3d446959b52 0x205a354cda703ae) (w 0x72c3e446b38396 0x15ac29d471d901a 0x36a601e80c49b4f 0x682702c34f1755)))))) (q (q (q (q (q (w 0x128431242e185c2 0x1845a24e598596 0x1d2e3a583ae968b 0x151c72dc3510cb1) (w 0xc20987349cbb 0x125400544138b16 0xea420e85d6892b 0x2ac272fc765087a)) (q (w 0xb8c5e04ab18d0a 0x39861478afe9783 0x1022731c9850879 0x39c3124e65928e) (w 0x69c3e94e6781ca 0x77c0ee876e9cd3 0x39b625c83ae9cd7 0x364c3d781d50ef5))) (q (q (w 0x196e236865a83ab 0x364e37283511a61 0x1a2a03ac37d00e9 0x26da1beca0306f2) (w 0x71c3c24e6f87fe 0x70c3cb4e718fa6 0x2fc425489b49ce7 0x9241864e75800e)) (q (w 0x39de5fc861b0b7a 0x110a093c631024d 0x18b45224e7980ba 0x39f648485969cf7) (w 0x2d0a73fc4030a6d 0x12fc0a44b438a12 0x2c1e58384809d03 0x14f25f0c11717c1)))) (q (q (q (w 0x243a741c4051442 0x1022487c8a9052e 0x32142de4e7f9cfe 0x5fa742c5c7077a) (w 0x124c5354e878922 0x3a2e1ff89b09d13 0x5fa746c0fd0f41 0x3a3e234845d10f2)) (q (w 0x2564144801b044d 0x171c30385bd07ea 0x241420d875e9d23 0x32c665889ca9d27) (w 0x7bc09a86cf18bd 0x3a5e0e9876e9d2b 0x102274cc9c10b2d 0x1dc274dc3ad092e))) (q (q (w 0x6d274ec1cf03b2 0x4545ab4e9f813a 0x3a5e74b878c96af 0x3a863c381d90f45) (w 0x139a751c0050815 0x2ffc48644e7877e 0x27ac4e4861e9d4b 0x17145754ea78cda)) (q (w 0x16e411c8b829d53 0x166a5c1ccc90b8a 0x124c5324eab83ca 0x166a756c50b1386) (w 0xe4c6004eaf975e 0x3ace1c987dc9d63 0x3d275ac3e109c9 0x3ade0a4814f05ce))))) (q (q (q (q (w 0xeba75cc64710c9 0x3a7474b4ebb918e 0x3a7632387ee9d2f 0xc543f14ebd90ca) (w 0x101e20d8406862b 0x97438d82330d2d 0x12bc2478aff05b6 0x13b2247c39b0cf6)) (q (w 0x209a011c023003e 0x1bc443988451a6a 0xd4c3dd44af873a 0xcec06a848e8d2f) (w 0x25f206ac33d1c7a 0x1bc435d87631292 0x6f43b8471b90e6 0x38ec3e94771838e))) (q (q (w 0x14ba71dc7bb12fb 0x190c4124ebf82c2 0x1c8c75f4ec1905a 0x1f4c2f68ec390fe) (w 0x171c27280f70912 0x2ebc1f28c0d0b9e 0x15040db85931412 0x164e2b789d30b3e)) (q (w 0x24d22f6ca6f0f09 0x2bfc37b88dd0a02 0xa3c37586f28a03 0xd4416c85010736) (w 0x114425a45019266 0x1bae42788170f0a 0x1f3a762c3db1be1 0x334e6e7879d19a6)))) (q (q (q (w 0x1fbc6e7c65110ad 0x3b26683884e9d8f 0x213a38ec71d1045 0x72c40846b38d66) (w 0x3b3635987d29d97 0x1f32767c1df0f09 0x73c3dd4ecb9d96 0x6f43da4ed18f42)) (q (w 0x6e43e34ed38f9a 0x1eea0dcc7af0f2a 0x6e476ac7d3037a 0x1f4c0e1878c8373) (w 0x2fac4084ed792fa 0x3b660ee87a097d7 0x34c2474edb902e 0x21fc75f8351067a))) (q (q (w 0x1d8c3e9881702c2 0x1be436186a111e2 0x162c39a872b0e5a 0x34e2c388451d9a) (w 0x162a247c3831d79 0x78c4714edd8eda 0xe4475e48e3975e 0x2e7c3908c149dbf)) (q (w 0x211440b87bb0f0a 0x6dc0f38a3f0912 0x3ab44e98c5b14fe 0xe4c3ee85411dbe) (w 0xe1c471886718be 0x1bc43138e3491c7 0xc4c1a98afb12e6 0x1eec43287ef037a))))))) (q (q (q (q (q (q (w 0x3b86666838f0fa6 0x331469a82c31a79 0x1f4c3dd808d037a 0x31f269ec351199a) (w 0x1c6c30282a90bda 0x160c50481b71492 0x3ab41c789d318b6 0x209c69e87dd1dc2)) (q (w 0x238c666854118be 0x1c9a2f6c845102e 0x28fc244852f1be6 0x316c53f81b703fa) (w 0x33342478ead13a6 0x1f742a08c5f0672 0x211447185ed070a 0xa5425745ed90ce))) (q (q (w 0x1f4c40b878506a2 0x337c07e8876895f 0x21de48b8a788e37 0x17b248bc6bb0dca) (w 0x33d22c9c8e30b26 0x109c2f889bb0da6 0x397410445ed8c0a 0xea41d5857a8413)) (q (w 0x21146ba86ea8be3 0x164c2bf81e111c7 0x29261c987dd104e 0x8263058209109d) (w 0x6cc16782df0431 0x131c27486210016 0x15ec4dd84bb0992 0x17c42bf85ed0842)))) (q (q (q (w 0x211210cc39116ae 0x238c10c828f0412 0x1f7441385930be6 0x17b652483390726) (w 0x35fa471cecf109d 0x1e8442b88650656 0x84c0ee86510c8e 0xad4157884f0fde)) (q (w 0x164c1c888e30432 0x8662f681b70672 0x205a2f6c62f14a5 0x7643c042198432) (w 0x862471ce6b0f3a 0x2f7a10cc867070e 0x139427485af0216 0x181473089329377))) (q (q (w 0x15ec39384270df2 0x150424484bb1d7e 0x29244dd8a3e9493 0xce42a087d30a02) (w 0x164c61d8ec50be2 0x2bfc40645018432 0x1c9c14786f90dd6 0x1f4c2138ebf0c0a)) (q (w 0x28fc3aa84890af6 0x17c42808a7f0b46 0x150410c8c3b1412 0x210a280c5931d8a) (w 0x36c43f48b1b0ca2 0x150428088411022 0x140610c85931876 0x1402257cc3b095d))))) (q (q (q (q (w 0x86425787dd071e 0x196441644af8b26 0x364c42745019046 0x1bae57f86f318fa) (w 0x2192524cb090425 0x150453f89350cb2 0x1a7c3744a7986a2 0x1f4c16181610676)) (q (w 0x12ec26389c30c42 0x29e422384210af6 0x1baa34fc3510a82 0x109c5048605051e) (w 0x168c3aa857b0842 0x39743eb469f8d3e 0x364c35d46eb8f9e 0x1bac2808d35109e))) (q (q (w 0x29fc280cd4f06a2 0x270c28046eb8a82 0x150437584210af6 0x2922280c2190b26) (w 0x18142eb82b5055e 0x1d542bd8421084e 0x17c434f85010b46 0x12be25785930432)) (q (w 0x1c943618281116d 0xa060b08ebf0e4e 0x12be40b84af1089 0x1acc10cc2190fa5) (w 0x21da257c593095e 0x140637886f30dc6 0x175e22888e714dd 0x37c234fc4210e51)))) (q (q (q (w 0x1e12375ca7f1386 0x209c2eb869f056e 0x1ca60b08541109e 0xadc3c186511945) (w 0x168c3aa857b0d3e 0x15ec394884f0392 0x123c37585a30eaa 0x86625785930432)) (q (w 0x1fa215bc4bb1375 0x86442244af8ca2 0x164e2e88b0c8433 0x205a10cc21910cd) (w 0x3b7c3e9469f86a2 0x150469e8d4e8e53 0x26ee0468d4e90ef 0xef427680f7035a))) (q (q (w 0x122471e86bb175e 0x21dc2b785731512 0x205c0b081a50a82 0x6b639488271d7a) (w 0x1ca619d8b630cf5 0xd4443bce471039 0x23c435087610e52 0x36740b08ebf0e4e)) (q (w 0x298c244885d0722 0x15040d685a30eaa 0x1cb46a241ad908a 0x1f4c6c981cb0cb2) (w 0xd444138edf109e 0x6b442288170a82 0x3afc3e941ad8432 0x6b624781ac9493)))))) (q (q (q (q (q (w 0xb3a531c5d70f09 0x320c3344a79893e 0x6d2586c56f0ae6 0x6dc5c646d38da6) (w 0xa5c1cc8aff061e 0x38ac1a8850110c2 0x2c0a58dc541102e 0x2a242e583bd0c2a)) (q (w 0x15bc2b98b0d175e 0x8641c987dd1636 0xadc62d4b03835a 0xc3c57d81b71dae) (w 0xade19c866d0cd2 0x385c4b982f70fdd 0x316c3b581b70d86 0xadc31384c70cf6))) (q (q (w 0x209c69e87dd071e 0x333440b83510a02 0x2c0c0d685410fa6 0xef430a85b6856f) (w 0x2c345d78a890b96 0xadc2b785731607 0x2b8c3b342b7835a 0x189c2e0867b109e)) (q (w 0xe64187866d0ce2 0x113c1604767852e 0x1d8c4b0884f0cf6 0xa5c3b386f30dea) (w 0x205c1c987dd10c2 0x352160c69f104e 0x121439a872d0d42 0x72c280848511b6)))) (q (q (q (w 0x218440b87d302c2 0x213c41380d58c16 0x133c15b869f0582 0xade0d682190a82) (w 0xb0641286510fc9 0xadc3b3c3911d8d 0x189c47d8ebe95c7 0x1f4c53289cb0912)) (q (w 0x1ca247dc54118be 0x1c9c47886a10ec2 0x299607087068e53 0x249627489250c4a) (w 0x1f4c0b087291d7d 0x23ec5d789250912 0x86419c85410b46 0xade57181ad056e))) (q (q (w 0xada394c0a900c5 0x1f7c57f42b78d3e 0x52c0c980c891f7 0x1df4223879703d6) (w 0xa3c03c80f70256 0x162c67c858d061e 0x2bec57f88b910fe 0x364c28086bb0e5a)) (q (w 0x1f2438e835102c2 0x15044118829101a 0x133c06a884e8257 0x15fc571812b0a82) (w 0x35634f8219056e 0xef465d8615060d 0xe1c06a412b8b96 0x331425d89e2856f))))) (q (q (q (q (w 0x34b41d1897d18b6 0x38c2183c7d30cda 0x19ec62d876b036e 0x1eec1838627098e) (w 0xe143ee8827011a 0xadc34b87d30a82 0x167a183c0d5035a 0x2ebc5868a890256)) (q (w 0xc1c2b7857303ea 0x4ae0d680d5070a 0x30cc0b08917116d 0xc1e0db81f10fa6) (w 0x1aec1d1c6e51a61 0x334c69a884f0d2f 0x10a45e3469f8fa6 0x31bc3aa49178842))) (q (q (w 0x1a7c48b857b0976 0x19b433483310742 0xcea1d0c3850fba 0x1fbc0b0808d02ba) (w 0x1dac36186a10fa6 0xe0c1d086270cf6 0x1f74413857f060e 0x18720aec541070a)) (q (w 0x213a183c6690b5e 0x209c7648861089e 0x3afc24484e901ee 0x30cc45b86bb1272) (w 0x1f740db81f10fa6 0x3f476441f1870a 0x1e843f7844f038a 0x209c3e98861109e)))) (q (q (q (w 0x223a1d0c66d0662 0x359234fc1c501fa 0x170414787850392 0xcc457c83a51a8e) (w 0x84c3f7869f0f42 0x209c3e98861109e 0x7c41c183a10c5e 0xe143ee815d0692)) (q (w 0x4ac2bf8b990a82 0xadc0d680d50432 0x187c1948a788257 0x576190866d0c3a) (w 0x1fc20d6c08d0fb9 0x3b1a0f8c8590ca2 0x19443bb42198706 0x3540958218856f))) (q (q (w 0x4ae18384e481ab 0x2112190c4bb098e 0x140206ac86701aa 0xd446be88c102b2) (w 0x346c40b82d9051e 0x14021d0c5410722 0xa5c16c83991c56 0x205c1c8886106a2)) (q (w 0x15041c987dd0742 0x354285850d0b22 0x34f46a78ebc8733 0x142c2a08399102e) (w 0x32bc42280d5104e 0x142c247439981aa 0x213a1ccc39901aa 0x133c76f80d381a6)))))))) (q (q (q (q (q (q (q (w 0xe64278860b0a82 0xe446d843a181aa 0x346c14789df1d96 0x140640884f10a82) (w 0x205c14b81dd0969 0x213c43087a1089e 0x190c42c45919d66 0x1e140f08bc68ed7)) (q (w 0x82414782950c12 0x213c2f987a103ba 0x8261c987dd102e 0x15fc10485130b21) (w 0x15ec21484270842 0xe8428988270982 0x82642280d50732 0x34a1d0cd350fa5))) (q (q (w 0x182c2a084cf0412 0x34e06a839909e2 0x34a104c3831269 0x29fc10c4591891e) (w 0x1a7c3e945f38842 0x223e43087a10fde 0x17cc1c183850fba 0x15ec2a08387104e)) (q (w 0x1644289884f0982 0x34e06980d50732 0x356410844f108d 0xe664208d350f9d) (w 0x219a257c4af1085 0x23cc52f40d381a6 0x19443fb45918396 0x13b408d8ebc8be7)))) (q (q (q (w 0x34c4848df5077a 0x16f46428e908237 0x37d4479c5c7077a 0x34c484856d13a6) (w 0x208476187c8924b 0x1be41a78cdc92fb 0x1c9c3d487c70faa 0x278e666852f1d86)) (q (w 0x1f34423831b1a99 0x278c424879b1022 0x25f475e838f0fba 0xef424484ed01ee) (w 0x167a4becdf51512 0x25f40db8a1708ee 0x13b40898ebc92fb 0x7e42cf49e3877a))) (q (q (w 0x278c6fa4a7988ee 0x150408d892512fa 0x15d4484856d0ae2 0xefc459411b81a6) (w 0x249676d884e9167 0x18024bec6a9109d 0x15f42d7867f0842 0xc2409386250c42)) (q (w 0xe8233fc4e909ca 0x14bc39383a18d86 0xe3c33f87dd0912 0x15044138ccd1d7a) (w 0x37d4422884f0d52 0x19fe76f811b01a6 0xc1408661011d 0x2c27480490912))))) (q (q (q (q (w 0x1e5c57487530226 0x2eac76088a10c8e 0x1f2438e8829069e 0x208c406882d0f62) (w 0x1e82001c60b099e 0x23e3dd88651c0a 0x21a41a786610735 0x1be439584850f7a)) (q (w 0x14bc511872711e2 0x23c08984e90912 0x333475e884f102e 0x36c2001c97d0006) (w 0x113c47e82971a9e 0x20443da8841108e 0x150433f80031042 0x2282001cedf0236))) (q (q (w 0x23e5528ec11d0a 0x1892140c8f31549 0x19fe2748bdf01c2 0x16341d0c3a10e69) (w 0x37d42a08281088e 0x213c75e838f0fba 0x46c76f8003011e 0xa04426408f81a6)) (q (w 0x214c552864308f2 0x13b41de8df48503 0x391475e8113154a 0x34c0478c3b0502) (w 0x21140018edf0236 0x21f40898c12811f 0x3af452488f10e56 0x15dc5448489109e)))) (q (q (q (w 0x37d42a080d30af2 0xef455c879c8503 0x204c3e78aa50386 0x72c49946a9926a) (w 0xef427681131256 0x1aa63548e45154a 0x367443b81cb1c5d 0x46c06982810d52)) (q (w 0xe04780031dbe 0x41c140c2971a9d 0x1cbc6d886f912c2 0x3b2c22784850e6a) (w 0x21244088841108e 0x3b7c04780031042 0x31ea001c5410236 0x1dac434408f8552))) (q (q (w 0x3ac08581488237 0x1d4e1d48b468d53 0x3a5430f83011d4d 0xfac60685a31722) (w 0x19a436789090b96 0x43419a476b8c56 0x16bc60184ed05ca 0xe44465881b024e)) (q (w 0x18ac4f586690d9e 0x232c30f487796ae 0x2d5c43b85a30722 0x2a43bc6cf0c56) (w 0x2ba41c789170e52 0x1ca62148201066a 0x2b2a43ecec30fa5 0x314443e87cd1986)))))) (q (q (q (q (q (w 0x3dc09b8135019a 0x232c40d85af09da 0x9c41378729064a 0x108421482e506f2) (w 0x127c25d857d1806 0x27ac2e2812b0912 0x19a4367884f080e 0x21dc0be85410c56)) (q (w 0xce406980030ed6 0x30cc66287d284df 0x8043ee82711432 0xd24192838f06f2) (w 0x232c16e84210852 0x127c2be8c030586 0x168c51f8ab50c3e 0x18ac4f586cf04de))) (q (q (w 0xc3b5875310ee 0x21dc4be833901a6 0x34c001876b0672 0x187c24f870684df) (w 0x172c60685a31916 0x1b3c19c826f154a 0x34c001862b0cd2 0x238c0ed88128007)) (q (w 0x9be32887ea83b7 0x3272383c48f0005 0xcea394c2cf1196 0x12ec2724877999a) (w 0x109c2e585af075e 0x5744728c5d0b46 0x1c1c315866913d6 0xe06983390006)))) (q (q (q (w 0x1ec20aec5091211 0x367c40647079766 0x331c026841290fb 0x1b0c47887d30a62) (w 0x33342c587350e56 0x3af4178839112fa 0x13c43058541109e 0x133c069800302ba)) (q (w 0x1ed41a785009197 0x57446588111082 0x140606980030fb6 0x1404471c575109d) (w 0xe3c75e48e581a6 0x22dc026859091e7 0x133c40687c90826 0x162c39a86c30c16))) (q (q (w 0x36742448ac48827 0x23c42098d351492 0x162c39a872b0d86 0x150455288851c8a) (w 0xbc43ee857909e2 0x23944798ebd0722 0x2114280800301a6 0x218414b8bb28827)) (q (w 0x2062280c8170f76 0xe3c3f448af915e 0x1be41cd831311cb 0x162c14b87350fba) (w 0x211c0eb834f1542 0x212440888410f6a 0x34c2a0815d1196 0xc4e209800309e2))))) (q (q (q (q (w 0x1f72465c0d311c6 0xc6c111858b1ada 0x20a43cb8ec103ba 0x37d2471c80d105a) (w 0xe842c548fd8446 0x205c2a083911b8e 0x3af447188fd0fba 0x150429383ef07c6)) (q (w 0xc44284c109e2 0xc4c2bc85750826 0x36c21d0c8cb01a6 0x35bc42187dd0446) (w 0x2fac3cd831b0c86 0x2a9444283ef07c6 0x21244088841108e 0x15d42bc83a11042))) (q (q (w 0x34c2a084130626 0x213a111c48f0006 0x9c468d43138a16 0x168c40d82df06f2) (w 0x18ac601833914da 0x15f4213842101a6 0xc111850b0982 0x21f42278dc28743)) (q (w 0x14ba1f7c58b0b12 0x1a84666887714f6 0xe4c39588f10e6a 0xe841f785010fba) (w 0xd24189851309e2 0x142c31584c11806 0x150406980030446 0x1eec0ac8e348743)))) (q (q (q (w 0x113c6f143ef8e56 0xfbc413858b0b12 0x150418983a10bfe 0x300c1a4851309e2) (w 0x142c069862b0982 0x346a189c0030446 0x277c147857d0842 0x150427887b503a2)) (q (w 0x130460183491082 0x1e6c28580d30c56 0x204400182230a26 0xe8414088468743) (w 0x1be455483110fd2 0x20444ef858b0e6a 0x300c1a484f10a82 0x744069862b0982))) (q (q (w 0x2104289879b0f6a 0xc111850b0626 0x19441c187e883a3 0xcbc66585cd1086) (w 0x17fc1b683710426 0x1304601831303a2 0x88c31580030a16 0x143c0698aa501a6)) (q (w 0x1eaa001c0030446 0xe2475e40d38ca2 0x20ba0e8c003100a 0x3b5440b42239a7e) (w 0xc4e00188048503 0xe24763432f8702 0x274c53f836d900a 0x15fc0e880031d5a))))))) (q (q (q (q (q (q (w 0x33a4720437198be 0x1ffc40587ad0f8a 0x1eec54d87d28743 0x104e1c5880487df) (w 0x1e144308cb90cd1 0x1d8c4b0867b0c4e 0xd641ce86f30dea 0x209c3dd8775102e)) (q (w 0x79c43381b70a03 0x140443346438a16 0x88c0ab871a8a03 0x1ec43cb87c90fca) (w 0xc443f84223901a 0xd6466e8a050f46 0x1224313812a90ef 0x23c43b183ef0cf6))) (q (q (w 0xd6443b86f10de6 0x3f41888c3690ef 0x1eac3de878d011a 0x88c40b88770f52) (w 0x14040fc838910ce 0x104c3ee8643100a 0x6dc1b880030a82 0x21142bf81d10a16)) (q (w 0x14061c688048447 0x88e001822306d9 0xc8628583211cf5 0x24e4272848907dd) (w 0x6a449f86bb0762 0x1e143e9845302ae 0x1eec61981b710c2 0x1f744228867104e)))) (q (q (q (w 0x7a40fe850b070a 0xc842c18c5b0446 0x7442858c5f06e2 0x15cc63541e98afe) (w 0x29fc29342238ade 0x1402190c5f10982 0x834656436d8006 0xfbe001841286e3)) (q (w 0x144c2bd84210641 0x88c0e886eb0982 0xc4c1c48ec703d2 0x9be137884c8447) (w 0x2c0a190c3811009 0x104e2b785730a16 0x22fa280ca630fa5 0xd1a293c6251472))) (q (q (w 0x314c004816904ae 0x6620b4c21316e6 0x4c4085857f91da 0x5a41068335026a) (w 0x131c30b857b0852 0x16bc1c6812b0ce2 0x13a451c84e50712 0x104c1f788051652)) (q (w 0x5a60e8800303d2 0x774321cac114e1 0x203441487e50f2e 0x365421b46eb9046) (w 0x21dc04687d290ef 0x213c2c5872b0e26 0x379427781b70762 0x21f627886eb023e))))) (q (q (q (q (w 0x213c43b87170509 0x27bc1d887751866 0x83411380450b7a 0x198c126825704d6) (w 0xb340568621068e 0xe34477887d0012 0x15041c487dd0dd6 0x144c2788b290826)) (q (w 0x213a056cae50852 0x6240628c3b0a02 0x1f4a126c54102a6 0x162c39a86c31aa2) (w 0x9346f281b7109e 0x46400c87dd0dd6 0xe2454f84ef01ee 0x10a40568007078e))) (q (q (w 0x13c42898ae50fb6 0x20142f88b2902d2 0x7a40e8841307de 0x2b62a080030446) (w 0x16bc1098ce309d9 0x5a633489eb0cda 0x1bac126c88f109d 0x94c0b484f10a26)) (q (w 0x2c1a387dd071a 0x35aa0b4c38911de 0x1c9c61d8c330d86 0x54c0c4852f018a) (w 0x84419a41898a82 0xd1c12b89eb0cda 0x8c08880190312 0x1f740028adb1592)))) (q (q (q (w 0x1bac1c6824c8033 0x1f7400c84f10a26 0x108421481690712 0x12ec30d86150af6) (w 0x20140568489093e 0x7a40e8841307de 0x662a080030446 0x30cc3e9894f102d)) (q (w 0x108407b80cd0eea 0x33c4123857b09d2 0x19c42638615061e 0x1f744278e4513d6) (w 0x20142e6838d16e6 0x337443540ad8006 0x8ec2de4169903e 0x188433584dd0313))) (q (q (w 0x1be40b48abf0c4e 0xcfc722858b0e6a 0x13c42e68349071a 0x65c056884f0a26) (w 0xd8410987dd031e 0x104c402801906ca 0x1504001822303d2 0x149a00cc3ef03a2)) (q (w 0xbd41cf40ad9bee 0x3b346b288190fe2 0x1c6437c891d050e 0x18c147807910ee) (w 0x2b4109825304fa 0x292c2e083b111de 0xe344278ae117d2 0x209c5e48429084e)))))) (q (q (q (q (q (w 0x1f742a08413100a 0xf1c58985be815b 0x20141c480ad000a 0x16344968816815b) (w 0x2f24525821282d3 0x2b640280ad06ca 0x1e7414b808d1885 0x1fac42883970f9e)) (q (w 0x3f46a8418f9026 0x1fc43ea87a3032f 0x63c76e8876849b 0x379403181b700f2) (w 0xb341a28343117e 0x2fa41d884dd0c4a 0xe243ee86eb071a 0x94e28984f11792))) (q (q (w 0x1f3c3ce81c3031d 0x59c447818f9026 0x27ba0b3c4f10dd6 0x170400d8b65051e) (w 0x113c2db85bf1822 0x162c39a86c3049a 0x6dc1c6818f040a 0x1f7437581671bca)) (q (w 0x94c00383c70712 0x2f2421484130a82 0x205a0b3c51309e2 0x1be4361824d19ba) (w 0x63c722858b0e6a 0x144c27887dd071a 0x59c1a48389104e 0x1d542bd8805015a)))) (q (q (q (w 0x74420983ef0032 0x101c0f480030a82 0x6619788450446 0x3b1a056c32d1c35) (w 0xc40283890032 0x12ec2608a3e8007 0x2ca44f58cbe8033 0x167a0b3c4bb098e)) (q (w 0x205a0c7c47703ce 0x1dca0e8c7bb03ae 0x1f5a0ebc7a903a6 0x1daa0f4c8530396) (w 0x13040b342238a16 0x2e54628816882cf 0x332a0b4c84f0eea 0x93610985d118ea))) (q (q (w 0x33c412380cd02d1 0x8043ee85cd1996 0x168c19f881a82d3 0xdb41268cbd02d2) (w 0xd8c1b384210852 0x300c2be83490d0a 0x18ac189854102ce 0xfbc0018ebd0446)) (q (w 0x5a656b8c0282cf 0x3af431583130032 0x5a2100c7530006 0xcac100812b0976) (w 0x59c28986cf13d6 0x3af431583130446 0x4ae18983810006 0x22cc09881350afd))))) (q (q (q (q (w 0x206c75382cd181a 0x20ec2f785a304f6 0x2b9433485cb0b9e 0x2a942bc862b06d2) (w 0x15dc2ba8b2b0702 0xc4c75e812b0af2 0xe18983890006 0xf2a095c77103ad)) (q (w 0x660018a3f0032 0x59e323864d10d9 0x59c3f986410fe9 0x2ebc6578ad482cf) (w 0x664e0801882d3 0x142c2348e6f1481 0x8062f6821283af 0x19a4338862f12f1))) (q (q (w 0x343c61885cf04ea 0x19b44e486208447 0x88a126c62d0976 0x15c44e98909136e) (w 0x23d45cf42238ada 0x69c43f8cce84a7 0xc4e04081aa84fb 0x2412197c07f0355)) (q (w 0x1a8c4a7434387fe 0xa5c67382971152 0xd6433d4345811a 0xd9654c843686c3) (w 0x18f21b6c4bb1c7d 0xe5e5298d7f05d2 0x8ba1f7c0690335 0x15840b444138abe)))) (q (q (q (w 0x13ec27f870482d3 0x14062d28a4a8853 0x36aa174c2e90669 0x179c536452788de) (w 0x164c31a821313a6 0x2c0429389b714a6 0x22dc43a8afa8a4f 0x21cc3788afe8aff)) (q (w 0x1a1666e8d4e8c7b 0x10da351ccc1086d 0x21d40d447538e26 0x1fce0aa8bed0ed7) (w 0x14342cd836d09d1 0x1c5c21b436d8226 0x21b604984428e2f 0x255a1b6c1f906d9))) (q (q (w 0x105c2fc487d822e 0x115439587470b1a 0x223e08e8ba2882f 0x19c433685cf1669) (w 0x238e04684369197 0x19b41868389190d 0x11242a2858c91db 0x23d622d80b291df)) (q (w 0x6a247ecc0d0ba9 0x3e434c491782aa 0x25e669781aa925b 0x272600280090241) (w 0x278e6a8844f141d 0x25ea141c22d0505 0x3440278015045a 0x6ac0d48287050a)))))))))) (q (q (q (q (q (w 0x25ee16b86c3123a 0x1a624f7c49d1435 0xa140688015009e 0x221c6a881a9050e) (w 0x2f2a027c08d10e6 0x18d452940d18bce 0x28663b6858c941f 0x28e653682751415)) (q (w 0x39422f1caff0bc5 0xa0c0094a499ca6 0xe7c4bd839c8027 0x1f6c0a842838df2) (w 0x1f6c066497b8336 0x2f40d14a4b8292 0x298e0498d90817b 0x4fe0cd813f0199))) (q (q (w 0x29c603481650335 0xe6a53dc6c30355 0x1db421b4a898622 0xd6466e476d8b1e) (w 0x2a860e087949533 0x25b42224aa98ef6 0x2afe2348a389573 0x9de13882770199)) (q (w 0x1d92391c7230a65 0x17445ad4ac1984e 0x17942e78a9495af 0x2a563028a0b0c0e) (w 0x2eda571cad70ce1 0x8ec68a86211a82 0x17142db85bd0b4a 0x3a8c5204b038ed2)))) (q (q (q (w 0x29063b28ae5185e 0x2c3613382610679 0x354a16cc2d90629 0x63c5c443158386) (w 0xeb4309418f83ce 0xe4c0534b1b8756 0x322c33440a7836a 0x102259aca531657)) (q (w 0xf2c2514b478832 0x128e2e786068797 0x2f5c1fb81530eb9 0xddc3464b578a6e) (w 0x24ec28043778bce 0x18dc33445018ba2 0x22da5adc5fd0426 0x84a5b1c1610e46))) (q (q (w 0x18dc41389851472 0x2dce5298a0f0a02 0x19a42f38ad71621 0x2dc256bc6010ce2) (w 0x2b5a588cad70ba2 0x12ec5514b719a86 0x18d4336868f066a 0x2a4c2008391075e)) (q (w 0x1a02549c09d0882 0x2c445b880d118ba 0x1f444a588d49713 0xc3407b88630c92) (w 0x18c03c838905a2 0x2a944848c3b1442 0x19941d78401085a 0x19b2332cc5d0c6a))))) (q (q (q (q (w 0xa3c5c48665165a 0xa8c5178273055e 0x2c549860504d6 0x17445888b7101a2) (w 0x9ce40b8ad70b9e 0xebc1c8841b17a5 0x173c344868d0c6a 0xabc13986810012)) (q (w 0x34462e82a315ae 0x9ce588860516e2 0xebc332c41b1475 0x173c344868d0c6a) (w 0x2dc4068827315ae 0xc7c34040d19622 0x9ce06886370cda 0x300a344c7490d15))) (q (q (w 0x34541268aa51212 0xb9418f868904e6 0x34431b8d570cda 0x2dcc56b85cf0ba2) (w 0x1940678a2481a3 0x60c52f801100f6 0x200413e8bcd030a 0x1edc3e7878112a6)) (q (w 0x23742c68cbd1082 0x1bdc43988f10d6e 0x205c1cd86f10de6 0x111c4c383491876) (w 0x11b4234845f08ca 0x179c5ad401181a2 0x19458a801080cb 0x36244c2401181a2)))) (q (q (q (w 0x460688011061e 0x84c23285e718c9 0x2614552899280cb 0x44032407b88ca) (w 0x18d44f5401181a2 0x460688011130a 0x19b2032c27d0ffd 0x192067c63705ca)) (q (w 0x28d463940659c2e 0x1cd4361863700ca 0x1e62126c4470b1a 0x213a139c0f71356) (w 0xcac18f8273049a 0x1a24345866d0976 0x1f4c4c280cf00f6 0x30ec23280110c6e))) (q (q (w 0x46068846d08d2 0x150410985e70d0d 0x1a2c33682e513d6 0x1a1a03dc5411a4e) (w 0x1ec00840cf946a 0x2d744c2401181a2 0x33a03dc3910d02 0x308a03dc07b1a4e)) (q (w 0x1ec00840cf800a 0x1ee4138b7301a2 0x1c6a068c5410b19 0xa5c546424d8386) (w 0x4e7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1094496220117393614),(7,1188999232510689289),(8,626472924402976964624937893966),(9,6125540257300004097690147737665578),(12,69521536658088626178605256),(14,109412682498185),(17,118761685377159),(26,1080987069898670224),(33,900821639964467334),(35,5050852365374812762992500056113287),(39,124836680667673518697349151),(50,86446239720617418101612566),(58,343044506834266502988839716224238173159562),(59,544755278406032920444406988938),(61,9335174030109896605774),(62,673463562802440916150167601159),(71,1085494517279613073),(83,510079659085119510680716787846),(84,927837191354318991),(85,9187568539678377894089),(86,7121285482350571135129),(94,544756790596415182150296567953),(103,8043712773423704948871),(104,1585388571379499040),(105,100066027954204),(106,8855419053355559501905),(108,8117414157133615882380),(131,911220587444230069240163860512),(132,824242854582894726),(141,136355549855856),(147,1139544310817661106),(148,1072082975572320985181528924174),(149,711654512695713825),(159,36558171682005433899783182154179158156),(173,1751932692720738310),(174,1139534415615697111),(179,16644980918),(180,8929264586899236511901),(186,8966104026349407748235),(187,1094495670428459155),(190,981886983952629915),(191,123709286916303),(196,1044962120432033961),(199,1139534415279677585),(202,121508719665298),(203,86441110935733452277014553),(214,95662813470735),(216,1013430876934234263),(220,864778000343957537),(232,105563586043937),(234,864776900026572833),(235,75264524637605818181296335),(237,1008911879848984609),(244,9150593953745940783137),(248,131956831862896),(256,75264598474125007253766312),(260,136354475810912),(261,1819489987075645487),(268,1884353),(269,1085494517078286505),(273,9335174031211086225629),(279,1089990971021205705),(280,1621361843598065703),(286,126455515504777),(292,131957033476281),(294,2398346975798534291481),(296,2140056523923073073162),(297,11621863147636018077725),(305,386576056749472643801173466243810168381466),(311,126458871070816),(313,34155991687204313848209440),(315,7674696810111240904840),(320,105563720744993),(321,130868618266211813188427790),(347,100065222647824),(351,1080969475564880016),(352,126457663111246),(364,1116998272919207993),(365,114859759342597481028821024),(368,66497856869826268782346380),(372,9039769388963176186008),(374,1121523863249158325),(387,75264635376620353927921863),(393,10551893412126692392977),(394,86441406191734919298015257),(400,1581114),(407,10551749296938616537105),(411,1116998273120706712),(416,6973675491067398676618),(417,8523382168583667310797),(418,34155069282441135797829663),(426,1842040971433844776),(427,1837537373954220104),(429,37478951172067865624117276),(432,14020088509750529499165),(434,100953275899579284265820174),(437,106115557032093),(438,8523409190179753369745),(440,1135039612752101545),(442,1139544860908757149),(443,1139543211641249949),(446,76473561092630749182853276),(447,8154442779661491069126),(459,76171514204273961841918163),(460,5801323809674264364125649811922976),(464,41875103893079899000691297442077204512),(465,1032515439619671655611281924127),(467,216059672625224),(484,8560329705974331457736),(485,599232500292505204447992463560),(493,1008923428546789520),(495,125732122559049518329413640),(503,66496823744058005491163275),(510,100957481194278136622710854),(515,121510666289355),(516,990912328639299788),(520,3431472742964662960138),(521,76473487328188397346496713),(522,74960116147105199498666038),(523,15200626076826045120544),(532,1837521980254421017),(537,1040449725516931207),(569,132505379938449),(577,932325396946477194),(578,12987016787981905813536),(583,2031809),(586,968391032034115718),(593,1121528812326690992),(595,8929215044004330725581),(599,126458468417626),(602,309514329630138468605683433504),(616,29319845736439718850330655),(627,7969961829224621981831),(634,945838393240854617),(638,12987052816778052313120),(640,9335174030110903435433),(651,1085491220019675289),(656,1121523314298642585),(658,614086269606646240061766762648),(659,76473745654669071705972919),(668,8302021236950171861131),(703,309512515282083774287235506190),(704,12987016787981636993041),(712,240188176272918688670088126495),(713,1121528812863414441),(726,12322888955985366671374),(733,9187564043226314375342),(745,5132066197314019215469570044534936),(747,29319845682366284873023505),(748,74962330121229603585056975),(752,4132561611054912176172),(753,7383589410300383460056998363889696),(756,9187564032779745624237),(757,9298240007363049431182),(758,9187573055923462799541),(759,1139544862250991788),(760,1135030266232520905),(761,138550679928935),(762,34156139369260888915304480),(767,139104932995265),(769,1135039612819316912),(774,4612203982417885093917),(777,9335174029560409325768),(788,36272091640008663774887976),(796,1135043461982863577),(797,9150688575523980214422),(798,10588994084000791658528),(801,2292152473388800892537029227970585),(810,15053083658781287170102),(812,37783396411922745173442592),(813,1085487920612253835),(815,56825306493165181198278796),(818,995409880751382663),(831,73450582442805770187129014),(832,16242229430),(833,136355885326525),(834,11806740428032691372064),(840,213856219643910),(841,8486466158039661658246),(842,8043645193034236928064),(843,710651029405472784137509625887),(844,224851335921670),(845,224853617901608),(846,3023169),(847,279803768724178321057532600345),(848,3547451),(849,827030387648830269847115128846),(852,65289927079803932852248712),(854,3481873),(855,3514641),(856,3547409),(857,123158187483167),(859,3416349),(860,3023135),(864,3514655),(865,3547423),(866,218256548134952),(867,36269877760485698507702296),(868,14462787848422581518390),(869,1040449725315334286),(870,3187015),(871,1139547611231617208),(872,1040445877024596103),(873,48362899542837422411882630),(874,1013430876330262681),(875,3481903),(877,34155991687194967395319822),(878,34456378341592113233592338),(879,3219763),(881,3383611),(882,3416379),(885,39881383643388025501506792008601681967),(886,14020088509750865256508),(887,3579064710499651502097),(892,3547457),(893,3219787),(894,213310893555784),(895,222656742391880),(896,4575283473772280610860),(897,11585118278274758623261),(898,224306009833544),(899,4178562644964309975414727441342512),(900,179775788908616),(901,138553095626845),(902,826971150172988688578250342470),(903,11806208973589243494429),(905,3383631),(906,3481935),(907,1364634672860545038),(910,8265069192108837552161),(911,3449175),(912,2842945),(913,1292583126337929242),(914,3514715),(916,4381461043096104420541146531512456),(920,72539534142025365480661024),(921,986403780672577675),(926,36271648864101102483046444),(928,4612208486017445355549),(930,8486488679886492393677),(932,139103053766856),(933,76473708761179823500034248),(936,16644980950),(937,1860030631871299598),(938,133605831188693),(939,8966135553199758000274),(940,24181431311140196295327758),(941,1135043461982617789),(942,23879015370781403396653070),(943,8523377664984039940300),(945,3416445),(946,981899081869263046),(947,1884319),(948,1121530463808970936),(949,1445673074652561422),(950,29319698112943135964528654),(952,702640711069343775),(954,1080969473349263407),(972,963870386419859479),(985,126458199769116),(1005,14832836817),(1007,1080959577744744497),(1011,15436791990),(1014,15436529779),(1017,160950038533970314825782403086),(1022,9150593984536695742522),(1031,133055269830720),(1037,1139547611231699122),(1045,133056343687246),(1048,136354073329754),(1049,136354475982944),(1050,5801338663746843266007961497813024),(1053,9335174031207529119901),(1054,1022417731935420554),(1055,9298122867041077305433),(1069,16644980966),(1070,16644882614),(1078,936862535235281035),(1080,113813011112078),(1081,3383583),(1082,2629919),(1083,12323505958480165519374),(1084,9335147007962980720844),(1085,1292568831210160160),(1086,972895731307700371),(1087,10551947470165694996502),(1088,1292568830941724704),(1089,8264979067335235330075),(1090,119311441690777),(1091,3383599),(1092,12986944725439260139551),(1093,8486484160886587252763),(1094,2892063),(1095,972895730905047175),(1096,8855473062466563088465),(1097,8855148803293056737310),(1098,1117024664621293736),(1099,136355548913776),(1100,972895730972352647),(1101,111610229284998),(1102,1013430323420307610),(1103,977397681265098894),(1104,136353267761230),(1105,116562259992721),(1106,954876934080757899),(1107,990912328638808198),(1108,11806425149669892284448),(1109,8855419025868775497821),(1110,2482463),(1111,8855301932278463569979),(1112,792347517355601883927392223264),(1113,968386083560824967),(1114,16644882646),(1115,10551947470165694996494),(1116,86441775180659589822799886),(1117,16644751542),(1118,1008893187613794337),(1119,1094477525801844870),(1120,11806479192865622130736),(1121,1135043461982617785),(1122,109962371203209),(1123,118211527385238),(1124,14508844018487257410519054),(1125,9187564034978970435768),(1126,2629947),(1127,1044962122311065775),(1128,1121523864993988761),(1129,1139547611231568050),(1130,19647258394216945615552526),(1131,106115288629401),(1132,1013424278857834649),(1133,3121505),(1134,3514721),(1135,2892097),(1136,1445708812874547232),(1137,12322785372643577421855),(1138,119858512216118),(1139,1292586425543950368),(1140,3121473),(1141,120407060603014),(1142,75263602214811197378969750),(1143,12986944727088460570656),(1144,3383643),(1145,2031791),(1146,673473537104535523494402834440),(1147,2580767),(1148,707150362641645626),(1149,792354167111935778407026483232),(1150,8855486620552029077654),(1151,87421711769734),(1152,240188478504355576828488155176),(1153,1139534415280070816),(1154,1040449725382910154),(1155,986406530055225478),(1156,139103322218696),(1157,7018003428641322255550518705471498),(1158,1094495120471548102),(1159,34154552733070276633559054),(1160,932332543839166598),(1161,986406526565703831),(1162,120407194820742),(1163,10551803340134145040398),(1164,117660630564928),(1165,117659959279646),(1166,3547439),(1167,1139531116342493384),(1168,65894168840374084862853258),(1169,1121530462063755417),(1170,123158188458017),(1171,136353804664890),(1172,123709622239385),(1173,136351656951838),(1174,15089576277628300640262),(1175,69823546725038498564456586),(1176,136355683762240),(1177,136352328237120),(1178,136354475720800),(1179,19647258394225192422604814),(1180,3416411),(1181,1139547611231748312),(1182,2744607),(1183,24181431293125797785845777),(1184,1139543210634641553),(1185,62871780463815627174445190),(1186,1013423729370775712),(1187,990912328639307915),(1188,1134992872366907451),(1190,138548934615101),(1191,19647110820264355939139598),(1192,66196252509633430609363084),(1194,14508844000472858901004302),(1195,972895731307430035),(1196,132505111175335),(1197,16242229462),(1198,132505715417264),(1199,72543814295617704243101838),(1200,3481969),(1201,1135030266030686301),(1202,1080987070167130256),(1203,1040445877024571527),(1204,11806208971939372072977),(1205,19647110820272602746191886),(1206,8043712772873949134986),(1207,1135039612819210412),(1208,7084382987553988771984),(1209,37783211921949166198521888),(1210,65289669010057027776749704),(1211,118208171532426),(1212,14508844018487257410486286),(1213,4239479217460481894408915371786376),(1214,1008911880251736097),(1215,936862532081139847),(1216,83567246254135),(1217,19647258443765338347929626),(1218,132505379938511),(1220,614085967264501865862003089479),(1221,139104060407989),(1222,1085481323139809415),(1223,1085497268072218825),(1224,1085491220020134095),(1225,1139547609688088764),(1226,1080943079768596527),(1227,73450730012249808406995078),(1228,116008879734918),(1229,7969961830324536705174),(1230,1013428127551529110),(1231,1094495120404332698),(1232,1040449725315760270),(1233,968390482010407111),(1234,1013431426891849943),(1235,118211594215559),(1236,74961702814824861019668632),(1238,1085485721589465289),(1239,139102785249468),(1240,123709622509772),(1241,7084401006900703273116),(1242,968389382498336903),(1243,136904298930380),(1244,119311240364231),(1245,100610615795727),(1246,8154429270512010625174),(1247,623997044361407791259610415304),(1248,123709890977992),(1249,9187573055923462799573),(1250,75264524642109967228846280),(1251,136903694032953),(1252,963857191877664907),(1253,9187577558973267247304),(1254,1085491219147604166),(1255,58337054090517623562469515),(1256,1013428677710078112),(1257,132506252378321),(1258,123709555318944),(1259,83022926962826),(1260,123709823721632),(1261,139104060383445),(1262,977398780709625990),(1263,29319845722916825407553568),(1264,932353984919879819),(1265,279803768576604364068803043350),(1266,1094495120471548054),(1267,1135039612819472588),(1268,1013430326775750810),(1269,136905573990569),(1270,118211594494102),(1271,8523382168583599734931),(1272,32946327979816185804161037),(1273,1292586425544015904),(1274,3579078226246335963158),(1275,120410617782426),(1276,10551929440923711389721),(1277,123705595469969),(1278,309504657042854804172140847118),(1279,127007620407462),(1280,1121520016703504534),(1281,139104597278893),(1282,11806479192865420607517),(1283,8855450584058294812829),(1284,1135039612819579088),(1285,1121528813870252208),(1286,9039990091185789468845),(1287,9335174030110903435477),(1288,29319698112917294823981070),(1289,309519165813032273038830600224),(1290,10551803340134145040406),(1291,711654513233231905),(1292,1508759207657734176),(1293,1040449725517127830),(1294,12765709902292852490266),(1295,62871780463815627778539664),(1296,114363102093451),(1297,29319845736440270149648410),(1299,29319698112917294823981078),(1300,13577312604388730871887),(1301,1085494518957400233),(1302,1824026575072108616),(1304,55616491349509745386070151),(1305,5050916748228279694518374927663136),(1307,1491031),(1308,1121528813870252205),(1309,114363102478471),(1310,1292595222710714416),(1311,8486475169637500305608),(1312,75264118755188602257924300),(1313,111225344855148633803726895),(1314,75264635363109005894017224),(1315,1121520017039089872),(1316,36574175444396339576037408),(1317,4482848325663525781442146834940040),(1318,1121523315976364201),(1319,1121529913046130869),(1320,1040455772629557383),(1321,1121530463808970968),(1322,936862535235461255),(1323,1139547611231781084),(1324,76473745663680668939780263),(1325,1121529911972389045),(1326,616561847416868611005405929655),(1327,12765561280205473407007),(1328,614085967264501865862003212471),(1329,62871780292669494613074056),(1330,102266997989527),(1331,1121530461929537689),(1332,1139544861982859464),(1333,1040450275608510671),(1334,1121528814205984976),(1335,10551893412126692425745),(1336,66496823753066854013345931),(1337,9003105606939157643476),(1338,123708816728209),(1339,1085473625149415592),(1340,1013428676904296593),(1341,1950076232918024206),(1342,34155069322960886986653713),(1343,9298280541963484373200),(1344,5132046386646391757549858316468368),(1345,118209782145162),(1346,1040449724778430602),(1347,9187573047126564462797),(1348,11806208974138932199449),(1349,9187573055923462873301),(1350,34155991687204313848217632),(1351,134702590951592),(1352,2398346971400487747601),(1354,626472924402985975673557475504),(1355,1139544860908806301),(1356,96718677764131256539545629),(1357,12765709898993713274909),(1358,544757697290793403921059741836),(1359,118211594018951),(1360,7084234306634415071249),(1361,972895731106177177),(1362,139103053611165),(1363,132503232192657),(1364,7084234350616960573471),(1365,8929206035155875692742),(1366,1085494518957662409),(1367,1121523315976626377),(1368,9335137990317962666160),(1369,968386083359547545),(1370,1139544311555875029),(1371,1044962120432017577),(1372,981898531508961418),(1373,1135039612752363721),(1374,116008611299462),(1375,9187564043226247192749),(1376,626467483646515412481471013068),(1377,1121530462734844057),(1378,8892371093253520957623),(1379,8855450582408893153424),(1380,1040450275608019079),(1381,29319845686869884500394006),(1382,118207768879242),(1383,1085491220020101280),(1384,1085491220020125856),(1385,119861331747017),(1386,8929264583050610270409),(1388,121510733349021),(1389,1040450275608092807),(1390,70126220951324129169359015),(1391,1139544862318362829),(1392,9187523510829668040878),(1393,9187564043775399035049),(1394,136903762043084),(1395,1121523315976560841),(1396,1040450275608289415),(1397,8560329705974532849870),(1398,136903761952921),(1399,240186967199489069562191888409),(1400,9298280542513307295960),(1401,76171514204273961841959128),(1402,9298280542513911234761),(1403,103916265373864),(1404,1121523865061171353),(1405,11806479192865622130720),(1406,1094495670428213395),(1407,11806479192865622065184),(1408,1139547610493149365),(1409,626472924513770032253898473670),(1410,616564265785070719723181252782),(1411,623997044361407779714067169424),(1412,1121529912375042229),(1413,136901614297260),(1414,1414190210337841178),(1415,1121523315305275561),(1417,972895730300936330),(1419,139100905865373),(1420,309514329630174497402702397472),(1421,1139547611030323413),(1422,1135039612752437449),(1423,130306826453197),(1424,9335174031209609765079),(1425,53199119357155448965939336),(1426,121510263660744),(1427,1121530462130856089),(1428,1121529911972421813),(1429,75264635318065312367788238),(1431,76473745663681218024734920),(1432,1044962122311327951),(1433,9335174029561080512725),(1434,75264635367604908268863694),(1435,932325396946477190),(1436,113809252556943),(1437,1139547611365736648),(1438,7674777891399758135430),(1439,34156139337730741036646417),(1440,986399382491603083),(1441,8929237561452778873033),(1442,114363102224523),(1443,8117553796213345206475),(1444,10551929453568162258958),(1445,819750800968704143),(1446,121510599155912),(1447,1121529913046376658),(1448,1135039612819472587),(1449,9187564043225576104141),(1450,9298280541962209190092),(1451,42041298039091981039655947453574930446),(1452,1121529913046425813),(1455,851282596369686674),(1456,121510196502728),(1457,27506087995559712257204238),(1458,34155991763778153507848224),(1459,1044962121035997319),(1460,1089990971155439762),(1461,8523368657784717525126),(1462,1040449725315375251),(1463,9150666051479267909830),(1466,130306356682952),(1467,1121530463137489065),(1468,1589832797848731696),(1469,34155991763778151360233489),(1470,936862535436583047),(1471,5903674262249538740366),(1472,1139534415481405600),(1473,76171514199764864320585902),(1474,1139547609419407541),(1475,1139544860976062652),(1477,9298280542513306992820),(1479,9335174031760506552529),(1481,8892375600151817486536),(1483,1121520016837714127),(1484,1121523315305357481),(1485,8117553798962392711372),(1486,9187582063123053093072),(1488,116009685147786),(1490,136353335009462),(1491,14020088505352482938909),(1492,968387729405624455),(1493,4464548965583463874585),(1494,1747432393037717551),(1495,123709890822301),(1496,1013428677374443677),(1498,11806208973589042167833),(1500,133605831155925),(1501,309514329630138468605683425297),(1502,932356186829086859),(1503,981904030141407378),(1504,139102986346675),(1505,120960977551507),(1506,1013430876330262673),(1511,1040448076048335047),(1512,1008893188419747873),(1514,968388282986668167),(1516,133606099534002),(1517,5050916749743348250800121921994896),(1518,986403230916870298),(1519,8966135548799832473746),(1520,69521315270132644193656966),(1521,1094498968963571890),(1522,73450582456316567458594962),(1523,1135009371148263485),(1524,8523413684433464967302),(1527,124808999886995),(1528,968391031765778567),(1529,67707557569739948162424879),(1530,1040450824424702118),(1531,986406529988247702),(1532,1040455773166624934),(1533,986403230916862106),(1534,986402131404865678),(1535,1040449725651321031),(1536,69823804979453883109982342),(1537,76473561110659443088392348),(1538,75264561540079722029277330),(1539,95665095450673),(1540,1302582),(1541,1044962121573064870),(1543,102266259726479),(1544,127008760782983),(1546,96718677547955175890878481),(1547,963870386017198219),(1548,8486511180284925698087),(1549,1121528813870399654),(1550,1013428677307007133),(1551,1040445877024710791),(1552,1040450824827379878),(1553,8043712773423704948874),(1554,130304812941480),(1556,1859699),(1557,1049465171377447046),(1558,71333560143779537458888844),(1559,1035947225669755014),(1560,1121528814205796553),(1561,927828394320977935),(1562,13577312602188029493265),(1564,62871706577752443885592712),(1565,1008911880251637793),(1566,5801279234161443803717103689916438),(1567,8855274911783164182555),(1568,12987070831177165439005),(1569,160949132097932079029763121166),(1570,119861130215514),(1571,1121530461661241528),(1572,7600923336362504347663),(1573,8523328107792261324935),(1574,995415378779332754),(1575,65289410570967669760229511),(1576,1080977169931051089),(1577,65289927304997658451706002),(1578,7121271971551621914777),(1579,1085495068646342832),(1580,8265123232005697019962),(1582,1139547611231781052),(1584,123709286916241),(1585,1085466478122492072),(1587,65289410570967669760229521),(1588,65289410719586457463455889),(1590,1121528814205984944),(1592,7490215850328657715346),(1595,1085491220020134100),(1596,1139547610761887925),(1599,9187460452737296728210),(1600,9298140884736309698590),(1601,1121524415823773900),(1603,134704335896755),(1604,1080981022584717456),(1605,8597218685024632193230),(1606,1085491218744606873),(1607,8892344068353730928655),(1608,981898531710288010),(1609,126456320155706),(1610,1085497267669303441),(1611,8855364996965891448886),(1612,8302025744398761451680),(1613,1013428127618662560),(1615,1013430876397363345),(1616,1008925627905581208),(1617,1581110),(1618,15435620391),(1619,7084252339176946802713),(1620,8265069165717538734161),(1621,1135039612819472525),(1623,1013431426757615773),(1624,623997044361407791259945992392),(1625,1099011914909573335),(1626,1094495120471548039),(1627,15089576277628300705802),(1629,136903225057464),(1630,139100906021032),(1632,10551929462364255281166),(1633,981870484633411611),(1635,86446239585456102966550542),(1636,75264524642109965081100456),(1637,1139547611231748280),(1638,711654509138894875),(1640,7896044219949998620695),(1641,1008893188151312417),(1642,1094495120403939478),(1643,1094502817254269129),(1644,1094495120404390089),(1645,1094502817254269082),(1646,11806425149670160719904),(1647,11806208974138932191257),(1648,968358042658816138),(1650,8265069139324829949967),(1651,23878388113937700028153887),(1653,41875225666782005104206695762565955729),(1654,2398328957001978265617),(1655,11807051219837286547504),(1657,1013431426757140633),(1659,5801308950768048777645503533146144),(1661,136355683876942),(1662,810740302440702093),(1663,1013428677307007121),(1664,13577312602188029632529),(1665,9187573055923462873297),(1666,1013428677642551441),(1667,309514329630138465305336471574),(1668,136904835883177),(1669,1013430876934668495),(1670,12765583798204147130397),(1672,1121528813467697312),(1673,123709823328401),(1674,1139547611231649980),(1675,86742825904327642453377050),(1676,1121528814205984849),(1677,1085489020795486384),(1678,17833574498879822037737478),(1679,9187564039926302974112),(1680,9187491980133442781341),(1681,1121520016233332893),(1682,1139543212782420168),(1683,9335174032310597722319),(1684,950361788171845811),(1685,1139544311153205436),(1689,14351832623166603354135),(1690,86441553765684210439553055),(1691,1121520017038999712),(1692,1121529912375025817),(1693,9298276025712023183453),(1696,1121528813870096557),(1699,869295894763380881),(1700,75264635291046463315312792),(1701,1121528812259319953),(1703,1499182),(1704,10551893420373096783894),(1705,86441406191725022686732313),(1706,139104933027954),(1707,1139547609419391129),(1708,76473745663672971553325268),(1709,9335174031209408135340),(1710,113257281757265),(1711,111230030706451772110012464),(1712,874058210368691508877979942944),(1713,279807093454708262015361998880),(1715,9298140877039728304144),(1716,9298239962829606625341),(1720,138542827675707),(1721,85766269542459),(1723,240188478504319548031469191208),(1724,86446239720618525129564192),(1725,2031703),(1726,136351656935452),(1727,1121528813870317752),(1728,131945757810735),(1729,39880734527046500988218038830977089672),(1730,981886983952621703),(1731,8707655931444491026493),(1733,1982551),(1734,1085494517749383337),(1735,131956831314032),(1738,131947905556559),(1739,131955220553809),(1740,1753270),(1741,1121530463137374361),(1742,136354878177310),(1744,41875144472763757057525538908229812372),(1745,9003105606937009922230),(1746,1121529913448792245),(1747,1139531116342124698),(1748,62871558931738411075223692),(1749,9335174030110903369933),(1750,1491059),(1751,3579078221848289452046),(1752,136354073067610),(1753,7600896314764337471503),(1754,131951059410991),(1755,138555109589116),(1756,1884275),(1757,10551974491763392094230),(1758,136349105971216),(1759,136351925583930),(1760,8264843959342521901081),(1762,864774697848676383),(1764,136355549462640),(1765,126456052252696),(1766,711654513232846881),(1767,1884215),(1768,8523418197380820164758),(1769,79170139185167),(1770,5801279234161443803774831741747232),(1771,1753209),(1772,2031830),(1773,126458468679770),(1774,8486186877131357364311),(1775,136353804419100),(1776,136355549724784),(1779,9298140900131283918875),(1780,1085481873164558512),(1781,72846304009446391815987376),(1782,1094495670428688586),(1783,8117414155483744403483),(1786,2031846),(1788,708167595791243854139286085654),(1789,9150593986187239162008),(1790,708174246064032542235635736590),(1791,1089998117846769830),(1792,1040450275608486038),(1793,5801308950768048777592174132060182),(1795,8523373161384681005198),(1796,1135039612752240809),(1797,119310837670039),(1798,8043618171433854951451),(1799,111527207249060129654824974),(1800,279805884750195533073965260814),(1801,1035937327380496551),(1802,34155991763778151293124625),(1804,1040455771018895529),(1805,7121285486749087408281),(1806,1753191),(1807,1884374),(1808,8855401009271242760281),(1809,8855139796093801996316),(1810,131956832125040),(1811,7896044216647773003834),(1812,8043483056850581823504),(1814,9150233644879191466009),(1817,76170370064718250629636177),(1819,11584825526706189361181),(1820,11585118260681968443421),(1821,86871888822305),(1825,981871590654828571),(1826,864778000075071521),(1828,7084387477404552478753),(1829,126456118951966),(1830,1499200),(1831,86867928424477),(1834,1499166),(1835,55616380669045303061651592),(1836,1094498968963309715),(1837,37783396411922745173434400),(1839,74962293182698311858643142),(1841,1085484072322023622),(1842,990912328639283339),(1843,133605830647955),(1844,1288116356994252822),(1846,119311173255368),(1847,9187491979034602627275),(1848,86871082803233),(1849,7600743148397011410975),(1850,8929206034605582499975),(1851,330794342172799683370721218246018749218966),(1852,936862535571259531),(1853,616567590663134072626495529160),(1854,1139534415280079048),(1855,990912328639299723),(1856,65289853522512868277403784),(1857,990912328505090187),(1859,8302021239699354034383),(1860,8966158070098450620623),(1861,8302021240799134081227),(1862,83566574952471),(1863,1139544311488717007),(1865,8523391177432659263695),(1867,702645114417717281),(1868,1013430327178821832),(1869,1094495670428672206),(1870,1491065),(1871,7637672709877644050571),(1872,8855121781696299016225),(1874,73450766923757856256327884),(1876,75264524642109967430238414),(1877,1013430876934234265),(1879,1013428676837245085),(1880,69823804979453883109859462),(1881,1302574),(1882,972895731106586825),(1883,534854175943384603354314457224),(1884,2031671),(1885,968390482144624790),(1886,2031798),(1887,12765561280206010277919),(1889,27808651527885493341773846),(1891,1884342),(1894,123158188507169),(1896,85772108046369),(1897,8043492070646436339745),(1900,83569393803297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f61e483e10b6d 0x69a232c1bd0f61 0xe2c3ee468989ae 0x32345d785168e37) (w 0x252e2a3858a8a2f 0x66a4a9c6f11151 0x26ae005898781d6 0x2ca2172c2e505d9)) (q (w 0x16bc33442ed9332 0xbdc17e896a9333 0x83c10882ba944b 0xca61948da48577) (w 0xba633482e90ce1 0x27c2517caed0d9d 0x2c411b83dd0962 0x160436d85f90b1a))) (q (q (w 0x1abc22d841711ea 0x221c3a386d911ba 0x2f3a11bc299050e 0x228c220844307fe) (w 0x105e2b18b1a87bb 0x29e2258c45b0b19 0x344c484851d8a3a 0x1b6e227858e8d5f)) (q (w 0x17be10886370bdd 0x145a31bc4c10a45 0x264221451783de 0x28d64e0859a93e3) (w 0x204253ccdb5050d 0x1ab439748b19162 0x2d32549c0b10b1e 0x2b5e220844307c6)))) (q (q (q (w 0x2c4629b8c710a75 0x66523850b0031 0x2d400b81430081 0xfd42de84430476) (w 0x172c1dc859f0ce2 0x6f438740178a36 0x2d676988108083 0x50e433854f0f75)) (q (w 0x1ea43da8a5f0f59 0x1ffc05a88b08e1f 0x20dc28f8d7a816b 0x328a458ccff0a1a) (w 0x201a52fc8370ca6 0x204a58ac84702c2 0x126c3404b1b9b8a 0x23de47b8e388d03))) (q (q (w 0x290a594c64910c5 0x1dac1ce469d8d3a 0x116c51e81a88ed7 0x1a7466e4a3d80fe) (w 0x2cb601c814c8d3b 0x11f25a6c1eb18cd 0x237c444447d940e 0x281e1888c4291bf)) (q (w 0x2d6e2ba81ef0b39 0x2f2084c10f0211 0x26e433840bd8182 0x10e2060c66b0c6a) (w 0x1fc4aa4439811a 0xcbe0e3832e9373 0x21ee14f887b14dd 0x482537c7db1a35))))) (q (q (q (q (w 0xafa5aec50b1586 0x2c6a5b8c2751862 0x39143ce87cf0386 0xe7447486ec9637) (w 0x29d40f98d3691d3 0xa5c40b4b73975e 0x5fc5cb8b329713 0x2b945768120971b)) (q (w 0x2e5671088509723 0xe725cfc4bd0951 0x19b25d1c8191ad2 0x19b25d9cb69173e) (w 0x32043e74b5d96ba 0x354449e8438976f 0x208414b88e88873 0x20a44178823101a))) (q (q (w 0x31446548850978f 0x1f4454887829793 0x134c21b4bcb902a 0x2e265c485fa89a7) (w 0x21cc0ab86891535 0x1bc43e9868991e2 0x35fc506896e979b 0x1a143ea85c50ed2)) (q (w 0xe7414784cf1236 0x12de25b8628941b 0xd8416d867d04d2 0x1ad43b081850306) (w 0x28340c2c1570d12 0x153c33986450c96 0xd641ce8233061e 0xa4425b4269940a)))) (q (q (q (w 0x1f740c1836105b6 0x1a241c786b50ec2 0x9a43eb87f502ae 0x153c322864b0ca6) (w 0x28141ac839d0466 0x60c0c287d08307 0xd64502839d0466 0x153c322864f0c96)) (q (w 0x13420c1cbcd102e 0xe2451b41858a8e 0xb6e6818a3884d3 0x1cf21b0c453086d) (w 0x1e453d43d787ae 0x9a61348804896f 0x18a60f9846b1a45 0x1a2618f862f0ed1))) (q (q (w 0x1ad6192851f0ce1 0x1d8626783830fcd 0x13e426d83b307f5 0x14cc2a5854d0e0a) (w 0x1c44000848d1d7e 0x8cc12e869b0dba 0x1bc457d8aff176a 0x1af443989390e3e)) (q (w 0x194c07f89f90d76 0x1b1a000c1610c96 0x2bec57f8b0d0466 0x21cc3b186f10cf2) (w 0xd4432286530d76 0x53c1c7823c8767 0xecc43f80f7061a 0xc94561851f0c4e)))))) (q (q (q (q (q (w 0x22d419e80010f3e 0x21340b084cf0fce 0x1d8440a8351030a 0x1b8211ec2c30c9e) (w 0xb5418e82c50dbe 0x2bec57f81010466 0x1b04378887f13f2 0x194c11e86e90dc6)) (q (w 0x20540b086450c96 0x1c1211ec64f0ec2 0x1a64016844707be 0x1342e0814f0b42) (w 0x147c2a0854b0a9a 0xc3c75f85330d6a 0x135408184d70f3e 0x2bec07b84d90202))) (q (q (w 0x1bc445b887f13f2 0x1b8c37286c10e4a 0x1f9c11e833b0dd2 0x22d40c2884d02c2) (w 0x1d8440a8351099e 0x419d402d8c9e 0x27e435d86e5067a 0x1ecc01681ef0f3e)) (q (w 0x1d8440a818306a2 0x133c0b08185109a 0x148a000c64f0fa2 0x282c261895d13a6) (w 0x217a016c7691afe 0x63278ddb0002 0x13622284190885 0x2952080c8f71429)))) (q (q (q (w 0x212a081c2291c26 0xcec298870f06a6 0x331c35d86e51272 0x2b4c48442299986) (w 0x11a44818b810b3a 0x3afc30886ec847b 0x24e43b1833b058b 0x22dc0b086bb0dca)) (q (w 0x45c277431d8a8e 0x1f221d9c3c1093e 0x1dc440b43df9ce6 0x2bb459643fb8fa6) (w 0x159c253448d864a 0x31842388b9a8987 0x13e62e8860689af 0x168a298c0971319))) (q (q (w 0x152e5f1849b1ba2 0x250a2a6c5cb0e91 0x360414345a190da 0x184610e81028c0f) (w 0xe0c3c281c7102d 0x1a661c387d28cf3 0x1b1e158832d0749 0x18720dfc1bf109d)) (q (w 0x17fc03d46dd8c56 0x5e23180168bff 0x21e20fbc1f70d8d 0x1c5f046c7875a) (w 0x1b860f08a708dbf 0x22ca376c9471cfd 0x7e4458470f8752 0x1d860e18a068e23))))) (q (q (q (q (w 0x380a3b8c1a51879 0xeac73d4879834a 0x175e0e485d69163 0x16820dec1bd0fe5) (w 0xeac23e45a1800a 0x1fce2298e1088fb 0x178a459ce771435 0xa6451e45e384c2)) (q (w 0x11ac04c844091ef 0x11f61d6847c928f 0x1fca246c10f0919 0xf0445947f38106) (w 0x1fc14a876a9167 0x28162898cb48ed7 0x31720c3c18701e9 0x2a12503c68b084e))) (q (q (w 0x5d466a84ef02e6 0x1f6c48241758936 0x147038b12941b 0x30045fc8c110782) (w 0x21c45ba8440942b 0x28f630a84e4946f 0x1e6a52ac1f50b35 0x193c3e54a7181fe)) (q (w 0x2eec42247cb8fa2 0x2a164338785109e 0x1ffc14a854713bd 0x2a14400880b0ef2) (w 0x1e7c07f8bca950b 0x193c0008802965b 0x245c888ca96eb 0x2e6e25c88ca9703)))) (q (q (q (w 0x1e6a5ddca650c41 0x163427b883f0a8e 0x200241fc4cf0b1e 0x18b41834bcd9c92) (w 0x37346e0879c860f 0x2f4e74687ee979f 0x1a5e1a886971171 0x2f5e3cd80fd0fd1)) (q (w 0x6040be80530345 0x2f866d0819c82fb 0x2fae3c9831b1011 0xdc6113823906e1) (w 0x1dec3c584b50efd 0x12d43e34bed8ef2 0x1f363e687c50fb2 0x1f2441081610ff5))) (q (q (w 0x30460b08804981b 0x304e4028949102d 0x211c40386971031 0xadc3c14c2790d6) (w 0x331c70681a8856f 0x127c16686249863 0x309e6138850859b 0x217a61bc0590301)) (q (w 0x309452b45f38be6 0x67c4be4c259a2a 0x7a440e4c3d836e 0x34d435c8a4283d3) (w 0x1f843288802903b 0x314606987b89887 0x316e68a827914ad 0x1f5262fc2f715f5))))))) (q (q (q (q (q (q (w 0x1c2c32c4c65984e 0xa7c3b94c6786a2 0x1f363e687c70faa 0x1f3a635c10b1cad) (w 0x151c4174c6f99ca 0x1f54046882898e3 0xdd6319837498e7 0x20820bec17d0339)) (q (w 0xcfc3454c7198e2 0x13941f083af0c62 0x35742fd4c758b2e 0x2d062028b4098f7) (w 0x32406381eb0039 0x13043ed8b92803b 0x204c0e98780818f 0x20320e9c1d50f6e))) (q (q (w 0x201a0eac819089e 0xe1461d4b93889e 0x13e615384f898fb 0xc9401c8187029d) (w 0x188201cc48d021e 0x84c3198bc11cda 0x163c2268356830f 0xf54131444d8b16)) (q (w 0x261473c89ac84c7 0xda40dc49ad876e 0x5c444e435f86be 0x348c23b8b729903) (w 0x318423d847c96e7 0x11f653a8c9b1362 0x11f453a846b1935 0x32160eb8e9888fb)))) (q (q (q (w 0xb2c24f83b317b1 0x17140638af297b3 0x13a42d988ec991b 0x16ce089832509da) (w 0x4ac0dc851f19fd 0xc94561412b836e 0x15c42b68c829587 0x317662e88629907)) (q (w 0x52264ec3890ff1 0x1eb2654c14f05ce 0x330c3ff8157199a 0x1e140dd87ba82af) (w 0x263e2f3898e8377 0x21124f5c62b13d5 0x70c40b4cad82c2 0x32fe1a4868c9973))) (q (q (w 0x330e3cd83111021 0x66a43dc1c710f5 0x71c1414cc581b6 0x331e40c87750f0e) (w 0x2182666c2970bf1 0x19044324ccf8bf2 0x110c02e8b6a99c7 0x203244cc899120a)) (q (w 0x98c2c543df87be 0x1cac1ce839b0b1a 0x1aec43986b70de2 0x1c4cb4263869e) (w 0x265e3058af48d6f 0x2bd64fb8ae51669 0x2dae03c889f1865 0x339663684231415))))) (q (q (q (q (w 0x128e1d789850945 0x38e414382f90fd5 0x204c37286d70706 0x245c0de86bb0d7e) (w 0x1edc3e7829900fe 0x2bc5e8885510a2 0x1cac620886a99d3 0x245c508887308b6)) (q (w 0x31063e9807f02aa 0xa1c0d58d330d4d 0x2474361804b00ce 0x177c2ee8a931422) (w 0xa6459f807f0e6a 0x388c3d487c10b02 0x2f446748c410f7a 0xf542f0404b815e))) (q (q (w 0x163412784b308ae 0xcf42588ba70cf6 0x1b940aa83530ab2 0x21cc39586bb0ec6) (w 0x1c02033c07f122e 0x17ec586855307b2 0x116c14c88f70962 0x2584395806710d6)) (q (w 0x1aec35f88730dca 0x1f4c03f8155122e 0x540ad86a480cf 0x6ac0d488f5001e) (w 0x1b0c3588129050e 0x3e03f8299123a 0x1ebc2e1838301a5 0x8c411b8937040e)))) (q (q (q (w 0xf6433a8a2d0e76 0x12c42fd85f90cba 0x1fc00787350e9e 0x388c3d487c10532) (w 0x33a402580670f7a 0x2002007c0af17a2 0x1edc3e78813037a 0x12e2d5873c802b)) (q (w 0x345436789eb15ed 0x124c28384e880cf 0x4a62bb8d2a81a7 0x159c20d89050005) (w 0xa103c5e50d1a 0x2b1411342318ebe 0x1a2c118849b134e 0x256414482130c66))) (q (q (w 0x171c4ae898f0b7a 0x26bc10383af077a 0x8c67048a76840f 0x8de1cf88c11799) (w 0x1eda1a9cda30cd9 0x126c54f43d5839e 0x12ce28e89c088af 0x3322033cc5b00cd)) (q (w 0x159e60d8c6d0472 0x15de3bd85171541 0x70c0e385170edd 0xbac0cf45778aee) (w 0x1606004806901e6 0x171e14a807f0505 0x1ee22eec4b90291 0x1e0a2efc85f06b2)))))) (q (q (q (q (q (w 0x2e1c57645e18b8e 0x355c17182df1782 0x19763158a068c67 0x28ea33ac7db0cc9) (w 0x19d43438423083a 0xb4451786cf0c56 0x213a319c0070c66 0x1f7c632878516f6)) (q (w 0x312c3b48b6b1876 0x29cc2e085a30b5e 0x1f7472683830cd6 0x43c18686330722) (w 0xeb41c48325071e 0x20da33ac3ff09e2 0x2dd441b40018002 0xdc13b837a8d4b))) (q (q (w 0x1a940db88bd187a 0x361433a861714a2 0xe0c51d83ff083e 0xe2431983911c9a) (w 0x43c192830d058e 0x2d9c2e68c2c84ef 0x393454286a50692 0x9641c18c3b0fba)) (q (w 0x19d61c48005071e 0x17044338a1310c1 0x1864528866b1926 0x20dc33a85370c36) (w 0xc3416383890c66 0xe4461d8447021e 0x1f7c1c182bf064a 0x1094211838f1c9a)))) (q (q (q (w 0x9dc2308419130a 0x2dd213bc3ad09e2 0x181455386199876 0x30f43524605906e) (w 0x1754106837b0ceb 0x106420f8d850c0a 0x18161d483ff083a 0x28ec29b84610c31)) (q (w 0x23b430b8a510c0a 0xb1c13b86710cda 0x18cc1c888370706 0xe24192810f061a) (w 0x28ec20f867484ef 0x169452885d508be 0xe246c283a90706 0x83c17182df0cd6))) (q (q (w 0x1c13b82d1094e 0x43c18686330722 0x2dd213bc389064a 0xe40a7853b036e) (w 0x18b452883af07e6 0x23b417182d10c2e 0x9dc57686710cda 0x18cc1c88837000e)) (q (w 0xe24192810f061a 0x9de21086648073 0xfcc246818d029d 0xc9408783af0b0a) (w 0x19c433684c715da 0x18cc01c827715da 0xc940878389061a 0x19b426583ae8073))))) (q (q (q (q (w 0x134576814d1976 0xe3c192810f0206 0xa410e82250042 0x27e200dc0390036) (w 0x34744fc402982b6 0x1e8c40387d5176a 0x43e2e28b668073 0x1f643d380291759)) (q (w 0x148a014cafb0696 0x44537895d1326 0x53600d842f0706 0x43c0a680291925) (w 0xa4c14883490072 0x22a41cf839b051e 0xe2441b8e4d001a 0xa600d838f0fba))) (q (q (w 0xa5c01c810f1925 0x259a006c00d0522 0x5365b28039888e 0x2d9c08785c1100e) (w 0x1e4006864f1006 0x33443e283190356 0x39343c988011c4e 0xe3c3ee8389106e)) (q (w 0x532006c0290036 0x393414b8b670b82 0x2182014c38f0fba 0x18b4310414d821e) (w 0xc2402683af092e 0x2d9c2e583c5003e 0x214457787a2831b 0xa4427421d8faa)))) (q (q (q (w 0x2c6c29d8153043a 0x13c44db85190fb6 0x18b431082ff0cda 0x20dc22383af092e) (w 0xe0c3658967009a 0xf145b383910b96 0x1e02014c18d021e 0x20043e7885513fa)) (q (w 0xb8e70a878485a3 0x14ec0a982d110c2 0x26dc28c84c11636 0xbfc20b866d09e2) (w 0x125c31686210586 0xb461c18389075e 0xc3c5468b950439 0x186c00d8b1b061a))) (q (q (w 0x14dc223845d02a6 0x9dc1ff8a3b0a7a 0x1dd4726883705a2 0xa403c809708ae) (w 0xe0c1c787dd031a 0x170408785cb14a2 0x16945b38391044a 0x22cc73a402994a2)) (q (w 0x8940028a831592 0x121c04b8444831b 0x148c1d6840b0eca 0x172c1e280050036) (w 0x43c014818d16ce 0x1bc44398d7885a3 0x1f7c0d08349073a 0xc343ee82c701e6)))))))) (q (q (q (q (q (q (q (w 0xe246c28e4d071e 0x6dc13b85150052 0xe441c1894503fe 0x2b0c003810f0492) (w 0x28ec20f86d10cc6 0x89416889b7172e 0x259c00f8b67078a 0x2152124c2d1172e)) (q (w 0x23740068aff107e 0x1d3c3a686f90d86 0x2d9c2e082970bf6 0xe3c3ee88371c9a) (w 0x63400d83831636 0x872006c10f0052 0x343ea8b95162a 0xe0c1c886cf1636))) (q (q (w 0x6c1248389106e 0x360878029031a 0x8761c183911635 0x1704006830f1519) (w 0xa5c00d821d16ce 0x6341c787dd1c9a 0xc32006c10f0052 0x259c336801f0c2e)) (q (w 0x8961248a51044a 0x35e201cc0390019 0x1bc44398039012e 0x307c112830f1152) (w 0x39341c4800d088e 0x6c10e838f0fba 0x5340878029031a 0x165c13b8764801b)))) (q (q (q (w 0x6dc546814c8073 0x1f7c03a856f0b36 0xc3c0518c0f057e 0x1b1c205866d088a) (w 0x11ac0bf845d0c5a 0x2c241098039088e 0xf141c18249001a 0x39345b385c10b9a)) (q (w 0x43c0148389000a 0x21fa006ca510b4a 0x2dca014cafb10ea 0x344ad403983e6) (w 0x43e285888e80eb 0x43e087800d1c3d 0x25c418685d31809 0x2dc450f801f0572))) (q (q (w 0xeec2e7898d0a62 0x1c5aa83af0946 0x6c1c783890706 0x342d18745021e) (w 0x63600f897e829b 0x5342d18b5900e9 0x290203ac391001a 0x445698523075a)) (q (w 0x1d41c886a5085e 0xe0c1c4801b043a 0x1f4a03ac10f001a 0xb0c4b183a10452) (w 0x3614079830d0336 0x295c1c48a4f0cce 0x1f745b485a30c02 0xffc20e841f043a))))) (q (q (q (q (w 0x28c010820507ee 0x12245b080790142 0x28ec57285130a1e 0x26d45f88ba917aa) (w 0x1c03a888f023a 0x1d6087800d0706 0x1d422f8ae5111d 0x896327884c829b)) (q (w 0x1cd437c89690f09 0x1f74726807508da 0x53400d821d071e 0x193c3cf4229821e) (w 0x894114858f09ee 0x20dc03a8447001a 0x43c0a6801b043a 0x19b4316895a8453))) (q (q (w 0x295c42f424989e2 0x35243358c150bfa 0x362c327862d0f06 0x163c39a86f91926) (w 0x8a41878249044a 0x6c3ee821d130a 0xe247268837071e 0x1d4223846d029a)) (q (w 0x392a03ac10f001a 0x22442c787350bc2 0x37720a6c00d00ea 0x13c444788370036) (w 0x5360a6810f001a 0x331c14385ab16c9 0x8962c78735123a 0xe0c112807912bd)))) (q (q (q (w 0x20ec3d4422589e2 0xd243e287cd069e 0xe7418782250722 0x163c39a86f9073e) (w 0x1d43ef810f0706 0x223c27883c304fe 0x20dc08e89b50936 0x534594864f0712)) (q (w 0x1dc2158a56844b 0x1e46188be10336 0x162c2a08103008e 0x1bc437b887311ba) (w 0xc7c191839f01e6 0x340038005061e 0x2fc41e180750fbe 0x223c289820509e2))) (q (q (w 0xe446c2810f0706 0xe2408e89b50936 0x295c1718c26808f 0x2b945b085c1083a) (w 0x257c64380790cd6 0x143c2788383061a 0x11c51d86110936 0x89422383911126)) (q (w 0x223c08e83c3136a 0x193c5948389106e 0x9fc03a810f001a 0xa3c6c34047829a) (w 0x2ea203ac39f0736 0x11c70f8097023a 0xe3c3ee884f001a 0x223a006ce4d021e)))))) (q (q (q (q (q (w 0x3410e801b0a26 0x261472f400d821e 0x11e25f85dc8037 0x26d203bc29716c9) (w 0x10047314097823a 0x40e27288cb097a 0x10f2087c50d0b3d 0x6dc2cf414d86fe)) (q (w 0x1ac5a28062843b 0x8960498a210802 0xfec0dc871112f9 0x147451a42298706) (w 0x2d7c34186208493 0x59404881b484ef 0x111c5238bc8857f 0x2b6c1b889fe858f))) (q (q (w 0x108c57283af00ce 0x18b475242d187b6 0x6cc4fb8af515ca 0x205a0d9c49b02ea) (w 0xb8e42789251632 0xdc6704832914ed 0xc597886705c6 0x143c28584f10a52)) (q (w 0x171414785050a26 0x20dc32688631d72 0x2112171c42f0ca6 0x3ae421782e30366) (w 0x194c41b864d10c6 0xdfe2e2837085c7 0xdfc40681dd1631 0x31c4108b2f105e)))) (q (q (q (w 0x13c441187970366 0x1414289850f0a16 0x2b921bfc5c5051e 0x339457243a196a6) (w 0xeea1bfc37f0777 0x20dc1d0837f05c6 0x3ae432688630ca6 0x11cc1c982d085c7)) (q (w 0x6cc0018c6d1416 0xf8451e8aac8367 0xba2168c9e7075e 0x294c11886151546) (w 0x9042e2893b0bda 0x318c5c142319afe 0x17b46bf82410462 0x6ca118c5c51276))) (q (q (w 0x8c462b8a0b130a 0x3ae42e282e31386 0x218c1788653106e 0x24ec16841b38c9a) (w 0x339457289c314a6 0xab41ca42318b8a 0x17b412082130546 0xbc41ca42d19afe)) (q (w 0x31c59783710672 0xb4428785050b8a 0x218c19c81b30462 0xbc432988370c9a) (w 0x137414485bc85c7 0x18bc3b482dd0c42 0xb8c15382a30426 0x20dc2e2823105a2))))) (q (q (q (q (w 0x193443182f10ca6 0x191c43281b30672 0xb461a88d168367 0x30045a580251751) (w 0x1341d742dd97f2 0xba6749800285c7 0xba44c287db1d11 0x144c55142e98006)) (q (w 0xdfe285859e86e3 0x3b1a1d0cbbb0cd9 0x13a20d9c2f10366 0xe86249862d0742) (w 0x28fa1ddc5d115c5 0x274c23a83f38926 0x14141f944178a16 0x3ad451f43f38756))) (q (q (w 0x11761a88a888847 0x1b7430f849f16bd 0x2a9460144758c56 0xd4e2d18352891b) (w 0x286a251c0fd10fd 0x374c41344a7822a 0xcec0ac878c89ef 0xe6c1798cc30622)) (q (w 0x252439a86f90d42 0x5664b188170b16 0x2082179c7310dd5 0x1a542fa82970e0e) (w 0x1f742e082f31156 0xdf41c985db05ca 0x5643158a571a2a 0x13c40d983390006)))) (q (q (q (w 0x20dc75c85130a16 0x218c1c382f10ca6 0x127c25342f38c9a 0x381c050809d0016) (w 0x5d448989f686fb 0x2d7c17041758936 0x1c4c21a42e1859e 0x18c395808307ee)) (q (w 0x9b42c78bed178e 0x2f243ba834906f6 0x1b840d087dd035e 0x18bc079839317c2) (w 0x6cc46986210c4e 0xe1c289850b09e2 0x1bc0b282e109be 0xc08a81190016))) (q (q (w 0xdf4572817505e6 0x218c6e78eb90a0a 0xce432988370c9a 0xbd467740f385e2) (w 0x1be448e84f714f2 0x2f243ba858f0e6a 0x78415f426d8366 0x176c4b08cce857f)) (q (w 0x9b42c78a570e5e 0x1f7415f8bc90eea 0x142c27881b30726 0x5d400182f3070e) (w 0x3ae4282837d15ca 0x218c32988371b9e 0x163a170c0f30c9a 0x2545e487751ac2))))))) (q (q (q (q (q (q (w 0x88433582470056 0x84c1a487dd0b9a 0x34541ba83930bb6 0x13c40d98a5718b6) (w 0xc17983870a16 0x14141be8ae502ea 0xf1c27786151d72 0x3cc6e782e10016)) (q (w 0x19344318653106e 0x1dc22e886a8057 0x1cd437c81b30f42 0x1d46c142218b1e) (w 0x16f418788c50476 0x205c11085c10cd6 0x111c2c787350df2 0x1cc04a85eb085a))) (q (q (w 0x1f7412c826d03c2 0x13bc30a802b0726 0x6cc19c800b078e 0x144c287850b09e2) (w 0x3cc00182f3070e 0x14141be82e1081a 0x373c75c8ae502ea 0x194c41b864d10c6)) (q (w 0x111c3b68bc68057 0x1e4310842d0c4e 0x36c1a4837b04f2 0x66c0cf81b501da) (w 0xce413681e100e6 0xe1c28584f10366 0x58c170840d0006 0xdf4572817505e6)))) (q (q (q (w 0xec46e78eb90a0a 0x3cc015849f09de 0x19344318653106e 0x25841cd8d5e80eb) (w 0x163c39a872f0df2 0x66c0f08bc90eea 0x10ac1a480db061e 0x34544698ccb0bb6)) (q (w 0x13c40d9807514ae 0x58c00183870a16 0xdf4572817505e6 0x13bc2d78eb90a0a) (w 0x20dc079802b093e 0x373c32688630ca6 0xa7c3c5402b9d66 0x1d657d839f10d6))) (q (q (w 0x1be440b81b31302 0x2565e4858f0e6a 0x189206dc4751a29 0x3b624f8163198a) (w 0x187c06182bb059d 0x2fa433188c50042 0x2f7c26e85b70b7e 0xce4572807301da)) (q (w 0x5640f085130a1e 0x6cc32688630006 0x144c28584f11b9e 0xbc432988371d72) (w 0x861c9802b070e 0x5cc0048115125d 0x82076c49b17ca 0xe4c50a800301b6))))) (q (q (q (q (w 0xac6e780ed0a0a 0x193443183391d72 0x2541788653106e 0x3b450a800301b6) (w 0x218c1c3802b0726 0x373c0d983390c9a 0x1414289850b09e2 0xbc432988371d72)) (q (w 0x194c41b850b109e 0xf0417140219d72 0x25653584930057 0x19ba06dc99909c9) (w 0x5d458840ed9776 0xc1c27240f38936 0x13ba0accae5075e 0x187431085af01c2))) (q (q (w 0xbe017807c8443 0x163203ec62310c5 0x7cc23e424796f2 0x157468f89c084b3) (w 0x7ac09f426d9a22 0x150450c8434827f 0xaee29f853b07ee 0xfdc39580d10a6d)) (q (w 0x54c0d4875910e6 0x7ec36a40d18576 0x28e42e2827c8577 0xb8e496842885c3) (w 0xdea179c1c10625 0x124c21143079a82 0xf1e4c8859718ee 0x2262206c3ab1359)))) (q (q (q (w 0x1176234842b8782 0xb3a23ac55f05d1 0x13a463a80e10612 0x11bc09384931782) (w 0x49e23a859718ee 0xc260338c831275 0x19c2237c5750b35 0xd94189447594ca)) (q (w 0x104c24044a78102 0xd4a209c421160e 0xd4e1c183090c56 0x13de2a185450df9) (w 0xafa28ac5810dc1 0x1974431451d982e 0x2b941d083ae8a63 0xebc1db89f08b03))) (q (q (w 0x2b9475245a59146 0x218a2eac5690aca 0xe8c43145dd97c6 0x1ddc04087e48747) (w 0x1e24040882c8bc3 0x1e240e488528bd7 0x157c56045ed8fae 0x15bc4e98d228beb)) (q (w 0x322465d83ae8adf 0x11a422045fd93aa 0x181631288628c03 0x2702308cadd0b71) (w 0x218a30cc00319ae 0xc52b461f91a6 0x189635b88628c47 0x344a2fac5710be9)))))) (q (q (q (q (q (w 0x143467f82490006 0x80651c82008493 0x1dba232c4651019 0x1e3a315c7730386) (w 0x71e31581d9038e 0x7660b083510675 0x218a24dc49b10c5 0x18bc43142c98592)) (q (w 0x187630e88628c57 0x218a310c62110c5 0x185c431462f917e 0x186e30d88628c2f) (w 0x12a230ac61510c5 0x18c443144a98c16 0x124e24988628c63 0x218a24bc49710c5))) (q (q (w 0x182c25544998932 0x128625088628957 0xb4a24fc49f10c5 0x18b443142d38c16) (w 0xb2e16588628c5b 0x24c2319c60b101d 0x267c431465d8c16 0x199652b88628cc7)) (q (w 0x218a333ca5b10c5 0x2a1c43146758d8e 0x1a563058aaa8d07 0x218a353c9c310c5) (w 0x2ad443146b19516 0x1b1e3aa88628d6f 0x2b52370c60b15e5 0x243443146eb8c16)))) (q (q (q (w 0x1cc659088628e0f 0x218a117c60b045d 0x2c24431473b94e6 0x1d565dc88628e9b) (w 0x218a055c60b0155 0x2f94431475995fa 0x1ea630589be8ee7 0x218a3dbc60b15e1)) (q (w 0x32d443147c19036 0x203e65988628f9b 0x218a40dcccb10c5 0x3364431482d99b6) (w 0x224666a88629077 0x218a449cd1510c5 0x1d5c43146cf8d9e 0x5de0bb88628eaf))) (q (q (w 0x256a3a8c60b0ea1 0x182c42d48ab8c16 0x176630585d890b7 0x20aa31dc60b0c75) (w 0x182c67d482b8c16 0x174e2e98862917b 0x2d0a45fca5910c5 0x22c443148c18c16)) (q (w 0x231672c88629163 0x218a459c8b310c5 0x182c0b348d39cce 0xe001886282cf) (w 0x218a33fc67f10c5 0x37b443148ed9d36 0x23de752886291eb 0xe5a486c60b1961))))) (q (q (q (q (w 0x182c1e543978c16 0x244e6ac88628797 0x218a36ec6dd10c5 0x88c431492d9276) (w 0x24be59788628447 0x218a176c2ed10c5 0x1a2443143298652 0x18e630586388d13)) (q (w 0x2eca498c60b1715 0xb6c431493b8c16 0x130e30584c285b7 0x218a4a2c60b16d1) (w 0x2814431454b8a96 0x256e3058dfe9293 0x218a4aec60b173d 0xecc4314967949e))) (q (q (w 0x25fe5a788628767 0x218a4c6cc5b10c5 0xdd4431498f9ab6 0x264e612886286eb) (w 0x218a4ccc9eb10c5 0xb34431499f97b2 0x61e0c38862859b 0x218a34bc69710c5)) (q (w 0x81c43142e985d2 0x3ce0798862840f 0x3232094c12910c5 0x88443149a78c16) (w 0xdf61be88628443 0x218a13bc27710c5 0x105c431415982b2 0x3b60768862882f)))) (q (q (q (w 0x218a04ac09510c5 0xe84431406780ce 0x26b64f288628743 0x218a069c0d310c5) (w 0x3a3c43142318462 0xfce1f98862936b 0x218a0bac17510c5 0x182c0b4445788ae)) (q (w 0xf1e1e3886282d3 0x218a093c12710c5 0x182c20943098612 0xd4e1a988628827) (w 0x218a2c0c58110c5 0x186443145d58baa 0x186631188628c17 0x218a124c24910c5))) (q (q (w 0x34e443142018402 0x12ce2598d128c47 0x2342431c8af100d 0x2b1c25445b38b66) (w 0x94e1298702915f 0x1c0e34485a312cd 0x67a33ec7630cf9 0x1efa0c0c0d90302)) (q (w 0x3a324b3c8531a1a 0xf5c2fb41fb83f6 0x393c3dd43d78bf2 0x270e1d48dfa937f) (w 0x279647a849b168d 0x188247fc8ff1355 0x9c41bd49ab81ca 0x7d464c8a5493d7))))))))) (q (q (q (q (q (q (q (q (w 0x15cc2318c9a93e3 0x27c60fa89f1175e 0x139444c849302fd 0x22ec0b3800293f3) (w 0x21cc38984a693fb 0x281e2b08002940b 0x286642e842b1175 0x2f04345833f059d)) (q (w 0x28b60d98dbe859f 0x263462e82711561 0xabc30442718bce 0x3a5c40b447988f2) (w 0x11e62e784788c13 0x83463682a31991 0x145ff8be8841b 0xf8e1f18bf4945f))) (q (q (w 0x28d60d28a5f0371 0x15c451a8c611935 0x6dc50b8bcf0ada 0xe0c6d6456d834a) (w 0x15b42ba8b1b146b 0x192c41b456d834a 0x28f62b686989477 0x2c6c520c64d1811)) (q (w 0xf5251ec575147a 0x329c40941dd83ba 0x28ea0eec7a103ba 0x205c74b818f1362) (w 0x28f40dc81dd0ae2 0x63e2b687d3070e 0xa5c37a89610bed 0x38444843d599ba)))) (q (q (q (w 0x3863b985dd11a6 0x17622b6c7630cf5 0xb5c1ad45719852 0x337403b8267046a) (w 0x1be42278a431152 0x1b6c39789610e6a 0xd6e50a87ec846b 0x294a2ecc2a919c9)) (q (w 0xa9c1518d7f151e 0x27147548996854f 0x28f62868aa291a7 0x2342527c5410909) (w 0x2cdc61d4a51864a 0xf0426f89f894af 0xeb45c0896493f3 0x10344528e6294b3))) (q (q (w 0x24c451843e881b 0x38c59c8444887f 0x94657f8250914b 0x94443386cf1be9) (w 0xb5c024822d04be 0x2944aa8979061e 0x9fc4ca88a919ba 0x1e40d588730de2)) (q (w 0x94604f8a82845b 0x3dc40b81c70459 0x1f74089888f0706 0x1b3c435422d9cc6) (w 0x253c08d8351061e 0x2064750880711aa 0x1e408980f7045a 0x398c1c187dd0eea))))) (q (q (q (q (w 0x17042fd411b8712 0x21844b0822d9816 0x6ac4aa86bf042a 0x27e42158b1b088e) (w 0x1e408980f70236 0x9443ee877509be 0x398c3e988a50706 0x10ac4ff8bdc8237)) (q (w 0x97e4aa82151b72 0x6dc61d817f0b3d 0x46c02c869504be 0x9443ee80a50eea) (w 0x223c1c180f71cc6 0x1e43e988a509be 0x240c54d886e8237 0x2d740ff87bf1092))) (q (q (w 0x253c1a4830f0342 0xe0c071848911aa 0x24e408984df111e 0x3dc3e981ab0d76) (w 0x2064116881484a3 0x25841c189cd04a2 0x255410a81ab0d7e 0x14432086490fba)) (q (w 0x12f425d8bbd00b2 0x1f4c4528491097e 0x46c24980f700f2 0x204c6d787ae845b) (w 0x2fe442d42519022 0x253c1878c291196 0x814243819b04a2 0x44c1c18447045a)))) (q (q (q (w 0x1444aa82150926 0x124425f84bb00b2 0x229408d83ab075a 0x2ef43ee80f709be) (w 0x8b621e80790fa6 0x97e0db819b07f5 0x2fcc14a8e290b19 0x814223819b04a2)) (q (w 0x1dd439589cd087a 0x97c0d5822d10e6 0x2ef402c80510fba 0x2294089838301ee) (w 0x12fc24880790fa6 0x253a08dc11b0976 0x46c005422d851e 0x111426f888f01c6))) (q (q (w 0x121e0b087228237 0x1c8e3bf87791bf2 0x21842fd81070095 0x124c1d78985079e) (w 0xb5c4dc84471b72 0x21cc378896119da 0x1afc35680b104ca 0xa54223807f065e)) (q (w 0x3272025c7851522 0x101403f881116c6 0x1224025800b0ef6 0x2aa2025c3f70706) (w 0x27fc04a40b1838e 0xa544dc426592b6 0x393413282150f0a 0x110c1c180b10096)))))) (q (q (q (q (q (w 0x223c089811b009a 0x3dc07187d309be 0x2c6243887e8097 0x38c44d804b1a9d) (w 0x12e08d84df111e 0x44e40880b10ff1 0xc2c49d826510b5 0x38c22188a30926)) (q (w 0x12c049830509be 0x223c005811b080a 0x22d2025c0e309be 0x12c0718121001a) (w 0xeb461141098212 0x125c1d7411b894a 0x6340268c2913fe 0x46c182c01f0b7e))) (q (q (w 0x38c084800b003e 0x1b52084cba10096 0x295c222411b8ac2 0xe0c20282290236) (w 0x66a08dc1b7000a 0x295c61d806913c2 0xe0c14081b7000a 0x164028825e865f)) (q (w 0x15c02f819a84bf 0x6dc2cd832e879f 0x2efc62684a5097e 0x2c4400411b8236) (w 0x7bc1e7432f9082 0x24e42998844890f 0x14ce03281570d76 0xd243918a910225)))) (q (q (q (w 0x14cc1e781a103d6 0x15c02f838f0fba 0xe0c24480f707ee 0x31343e989c90236) (w 0x4241c484a5097e 0x2112089c0e30096 0x16fe40285338162 0x249a356c0930889)) (q (w 0x2962391c84912ce 0x168443283251586 0x12f45de80050c8a 0x272441b8113094a) (w 0x1ab408480e30096 0x1112089c1090226 0x543c046ad80b2 0x111c0bf80790b1a))) (q (q (w 0x1f743ba85a1088a 0x111200ace63177a 0x150400a8735096e 0x101421f86ad0a7a) (w 0xc2c2de88b4802b 0x1ab65de85a107d6 0xc945de8cbb0b41 0x125c00a8b410d5a)) (q (w 0x272408d838301ee 0x12c07183890fa6 0x192c0848113080a 0x1fe200ac04b106e) (w 0x2e8c54c877b001e 0x270456c87bb10ce 0x3e53f83b90eea 0x205440188cb11f5))))) (q (q (q (q (w 0x1b3c007874510be 0x136c2788dd9064a 0x21cc327871f0de2 0x27c0d587dd0d7a) (w 0x122403c80930876 0x2ff441b83b10706 0x30ea007c535080a 0x15841f083e714c6)) (q (w 0x3c0db82291682 0x2a6440b400f8706 0x1dd45d187bb10ce 0x28dc6ec89850cca) (w 0x193c42b83dd1d06 0xa040d388730de2 0xe3c02c816f0fba 0x125c007853d02a6))) (q (q (w 0x192c41b84050706 0x1f4c07b8389106e 0x138c07180270242 0x7ac1f7400f802a) (w 0x12c1c480648097 0x21aa084c1a702a6 0x213c4238807030a 0x1b3c33785c11712)) (q (w 0x111c2368865064a 0xe0c1c78a210fba 0xcea089c6450712 0x20443ff82c317ce) (w 0x258c2d7852f0eae 0xe0c19286cf0cde 0x44c02581570e46 0x1662089c3890c8a)))) (q (q (q (w 0x44a08dc46b03f2 0x44e08d81090d72 0x205c19d81cb1001 0x54c2d787570586) (w 0x12c192866f0692 0x6dc11481e902fa 0xe0c24486450226 0xe2441b84bd097e)) (q (w 0x12ac25283ab079a 0x44e5df8c4d0236 0x1c9c36186b30211 0x2efc08d83830226) (w 0x44e62684a5097e 0x2e2442781cb1031 0xe3c2e084470fba 0xc94465866f0882))) (q (q (w 0x6dc14081e9079e 0x1ba44b086c10212 0x46c32281130dce 0x2efc1c18093106e) (w 0x12f425f83ad189a 0x7bc0be4109894a 0x1a141a4834f1bbe 0x353a089c8730de2)) (q (w 0x44c493411b9bf2 0x19e4726811b1bc2 0x2efc4c88ac30712 0x129425e84bf189a) (w 0x2c427984108227 0x1ff441888331d7e 0x1af449c871f09b6 0x20dc3ee8df90d76))))))) (q (q (q (q (q (q (w 0xec4244842f071e 0xe0c61d84ad0092 0x4240898389164e 0x3c5df84a5097a) (w 0x9c09087d301ee 0x2c00a84e301c6 0x3e0718015004e 0x1f4c3c281c9109d)) (q (w 0xc1400787e6802b 0x38c0928027004a 0xa644dc4109801e 0x1fbc3c28857042e) (w 0x33a089c7dd10c2 0x3c092801f004e 0x38c08484a5075a 0x1e046b3858c819f))) (q (q (w 0xcbc0ab8aca8213 0x4860f6819a8237 0x72e2c68ec31001 0x138c22280e313ad) (w 0x2ef41ad41e9819e 0x1244271800f03d2 0x7a6067849b1852 0x2e8410bcbf90fd9)) (q (w 0x3c61481e9080a 0xd1a0f4c0cf0936 0x2c43f0432f8692 0xe1461d864d0fd2) (w 0x30045de838b07ee 0x16fa1adc46d1852 0xe2c5de83f718fa 0x2c4c236835b0456)))) (q (q (q (w 0xd6e34a83ad0eca 0x46e08d853318b1 0xe2c115cc010455 0xe144be43cd804a) (w 0x12c11583cd0236 0x24c22283f700be 0x1d94223835b12ca 0x3dc5898025023e)) (q (w 0x38c3e9800f0912 0x12ec25f83ad1852 0x33c26f84e30d2a 0x3c614821703d2) (w 0x19bc6de411b819e 0x89c4dc823b0eee 0x372210bc2150b62 0x4d44b0866d1712))) (q (q (w 0x1440d5819b0d7e 0x16f413285c100f2 0x18541c08775042e 0x111c1c587dd1802) (w 0x12c249840d1132 0x38c002811f02da 0x137c27187d30236 0x3b1c07b800f019e)) (q (w 0x1cac258404b801e 0x25544b188731832 0x1fc03382990356 0x1f7415b885d03e2) (w 0x228c436422b8716 0x8ec1c5822686b7 0x25413283ed02a2 0xcba1e6c899000a))))) (q (q (q (q (w 0x30043ef88d50c36 0x1e404f805b04a2 0x10340028203079a 0xe0444c84470926) (w 0x16c02c89e080b7 0x3dc025835b0456 0x10343e981e909be 0x33c271811b0926)) (q (w 0x38c0078005023e 0x89c44a85bc8097 0x8ac44c838b0c46 0x1407a835b041e) (w 0xd1a02dc493081a 0x1560b6819f00aa 0x3d63ee8775042d 0x99403c88d51265))) (q (q (w 0x1541a4892301ea 0x186c30a83810eea 0x22641c587dd1802 0x156249840d000a) (w 0x15407ac38b0225 0x298a02ac493081a 0x4bc02d80551146 0x3dc025812d0262)) (q (w 0x1f4c0f484e309be 0x47c067811b0926 0x12e071800f000a 0x1a40f58da916c1) (w 0x1564518093087e 0xd1a02dc42b01e9 0x268451780610c36 0xda41c5892d10ba)))) (q (q (q (w 0x10841d7857b07d6 0x5b4249840d00b6 0x22644ff8b2480b7 0x7c42588c1880c3) (w 0x255410a8061056e 0xe0443987750e56 0x1e404f81ab0fba 0x124c206805500b6)) (q (w 0x108421e40558a82 0x12c02a857d0802 0x1f4c0f484df01ee 0x33c271811b0926) (w 0x38c0078005023e 0x310c76184ae8097 0x2114761880480ab 0x2ef202dc4890a82))) (q (q (w 0x37e429687dd07ee 0x1cd439586c311e2 0x111c45188450396 0x124c24480551132) (w 0x1860f4884480ab 0x17044308db50bf5 0x1e453c82151816 0x19c42e40f59342)) (q (w 0x213c2a380f50be6 0x258436b8bbd0fba 0x21fc05886bf07ee 0x151c033880a81eb) (w 0x10fa089c8011b7e 0x44c05880f507ee 0x124c206848900c2 0x46c025805b00aa)))))) (q (q (q (q (q (w 0x137c27181e90fa6 0x18607b800f019e 0x19c3f585470be5 0x10ac50c84af1b9e) (w 0x16c02a8061088e 0x7a43e9811b0096 0x3c06784df09c6 0x36a41d7404b81ee)) (q (w 0x24c21f840100ae 0xe1460040559146 0xcc433686151b9e 0x15461d86470bda) (w 0x47c02581b70fde 0x137c00780e3000a 0x33c08d849309c6 0x2c00f8ab88097))) (q (q (w 0x33c02581e909c6 0x26140c6404b81c6 0x16e743844280ab 0x138c07189d71572) (w 0x124a030c04b019e 0x138c2d0817f02ce 0x33c025800f00c2 0x18427185a08163)) (q (w 0x4d42cd40f5819e 0x124424984bb1276 0x137c05880f502fe 0x1408f804b019e) (w 0x2c6071800f00c2 0x97c1fd84870889 0x1f4c1c585be81eb 0x2d8425f82bb01ea)))) (q (q (q (w 0xfdc231846b02fe 0x27c5de805b0886 0x184002811f0162 0x3c06784e30096) (w 0x3e071848901ee 0x5fc25c84bb0361 0x27045df404b801e 0x79446c859f0b3a)) (q (w 0x110a02dc0e30246 0x137c271859f035e 0x16a030c04b001e 0x12c0078061031a) (w 0x3a025c00f0722 0x12c427405b8722 0x2614326849280c3 0x38c08c84e3167a))) (q (q (w 0x194c41b40b1801e 0x1fda058c0b1019f 0x163c2a384150bfe 0x3d639288dd0a5a) (w 0x3d437b89691d65 0x1fa4223846d0eee 0x2c04e84050886 0x10bc08c84df09c6)) (q (w 0x16c00780e30912 0x192c24b40f587ee 0x9c02a804d0816 0x20dc0918c170142) (w 0x3c07180b101ea 0x2e6a058c06100b6 0x2840138055009a 0x16c00780e30246))))) (q (q (q (q (w 0x19b4081800a80ab 0x15408c84df09c6 0x38c058830f05b2 0x15640b805b001e) (w 0x2c600781191579 0x37244998a490fe9 0x89c11d8c471d72 0x2541c984470fba)) (q (w 0x9947588c290c2a 0x2c4763809d0856 0x16c007811909be 0x25b202ac05500c2) (w 0x9402d87e7060a 0x48c013800f0142 0x16c02a8c1701c6 0x3662012c00f070e))) (q (q (w 0x3c012810d00b6 0x9e34087e6804b 0x7e222801f1221 0x15602d84e31b31) (w 0x9402a80e3003d 0x464067401f801e 0x16c3f7800f157a 0x2d8425f83ce804b)) (q (w 0x76c0ee84670b4a 0x1114221804d070e 0x16c0258c1709c6 0x9404e801f036e) (w 0x434067401f801e 0x16c3f7800f003e 0x1384283889e801f 0x9600784e4803f)))) (q (q (q (w 0x19fa025c3830fd9 0x29ac02540558b46 0xe0c0028125001e 0x18fc39486208097) (w 0x664264812f01de 0xe0402a405b833e 0x4940078a6b0096 0x1f2025c383000a)) (q (w 0x1fb413b40558b46 0x4844bd835d120a 0x10040f683830332 0x16400f406180de) (w 0x144c09c888500c2 0x3c02581330276 0xe0c002811f024a 0x2d7c3ad86208097))) (q (q (w 0xe0c001817d06e6 0x1f61c1885c80c3 0x18403e8c2916dd 0x144c0f6816d02de) (w 0x144c4fe40618a0e 0x7b44a881210706 0x4cc030888500de 0x47c0928e0b09be)) (q (w 0x1860258383000a 0x25440908dad0005 0x1f60f6838300de 0x8246d885ed1a0d) (w 0x24ac3238db71b7e 0x1fbc32680030b32 0x49403e848103da 0x18457c804b01ee)))))))) (q (q (q (q (q (q (w 0x2561c18005023e 0x2542488ad91cc9 0xe941b98bb11792 0x90c1d784811c36) (w 0x7b401f803b0496 0x494025806100fa 0xe0c002811f026e 0x1f62548002807f)) (q (w 0x1b403483850579 0xfc62a836b0332 0x1408f81ed026e 0x273c46b403f8706) (w 0x47c0f6803f02a2 0xfe0308383000a 0x2566148a2f0fd9 0x2543b988f70b45))) (q (q (w 0x18c20d84070702 0x9ac6a380a9033e 0xe941c182a100da 0x2be402d409d83da) (w 0x198c1c08da700ae 0x15e0f683830936 0x16e1c184030129 0x18a04ac1930a79)) (q (w 0xe0402d809504aa 0xa9412280f100ae 0x4c41d280ef0426 0x2be40b3405783da) (w 0xef442e405b8706 0x1bc01a83af07ea 0xc0cf859b15f2 0xa94054805700b6)))) (q (q (q (w 0x27410981f7048a 0x12c0f68125074a 0x3bc097813100c2 0x1408f803f01e2) (w 0x2e6475e403f8706 0xe0c3f78dcf0706 0xfe01f806106d6 0x92c02bcaf91d79)) (q (w 0xdac0c588d702a2 0x16e0f6838306de 0x91402bc38300ad 0x18e0f6832d074a) (w 0x3af421685cb0b01 0x9d46a3803500ae 0x5f42cd80ef0426 0x328c3268dcf0006))) (q (q (w 0x15e0f68383074a 0x4c419889fd02f9 0x16c0b6816f03da 0x47c0258061007e) (w 0x18c02b8383000a 0x5bc0b6805300b6 0x494030803f00be 0x12c1c18005023e)) (q (w 0x84c2e28328807f 0xab43268dcf145a 0xe0c1d283811946 0x1fba025c36b03da) (w 0xcc41c08053945a 0x2172025c3830096 0x234202bc3831c12 0xe941b980570ba2))))) (q (q (q (q (w 0x7b4025832d0566 0x14092811f007e 0x12e670803f8706 0x282202bc1f513a9) (w 0x168c2ee405b8842 0x1861aa839a80bf 0x31fa031c5411325 0x30ba037c4050802)) (q (w 0x328c40b409589ba 0x1cd436185c71692 0x14f441b85410962 0x2760e4853f0936) (w 0x286535800f1c01 0x2c65a980a995ca 0x38e56c816b0339 0x173426e81891035))) (q (q (w 0xcfc109898f0c3e 0x28207ac36706c6 0xf0c44f41038a16 0x158c30940a38146) (w 0x168c3aa873a8227 0x2b7c57241199aaa 0x38da08dcd5500ce 0x28340504121869e)) (q (w 0x49603c894e8247 0xf040508503113d 0x21c0af81a8825b 0x4be07c8cb6810f) (w 0x291a099c88d1295 0xc08d413598c2 0x4e643a839a826f 0x4ee40b81c30f41)))) (q (q (q (w 0x337a0a8c8810351 0x57e0e1819710ea 0x5ea0b5c49d17ed 0x71a0b6c53d1786) (w 0x5ee58d81b904b2 0x1e543bd81c10f8d 0xa5c46a4189838e 0x174c684881a832f)) (q (w 0x252c46d8676833b 0x7845bf41af8a8e 0x70661488d28363 0x71e2a080670e15) (w 0x163a0e4c2a30bd1 0x2a0e5c71909a6 0x25b44d041e1918a 0x151c4708afa83cb))) (q (q (w 0x307467986d483d3 0x2c541a8824c83d7 0x7bc0f541ed900e 0x1f042d8881a83d7) (w 0x20e20f8c30d117e 0x42c27442038ca6 0xdcc12688188413 0x150443588930692)) (q (w 0x1ef4395858b1296 0x3f40d389f510e6 0x6940ab420f838a 0xfe004803e82af) (w 0x1ea10bc2f11459 0x694114407b8706 0x1f603e8c4c844f 0x2e32114c56f1a21)))))) (q (q (q (q (q (w 0x11a420b422b88d2 0x2844a28a1a8497 0x1e1c4518a2084a3 0x20643ea88630ed6) (w 0xe3c3ee81530706 0x163c26a8e6884ab 0x1bdc43988dd109e 0x20dc3ee8cdd0de2)) (q (w 0x1eec1a7880884bf 0x97c1a48be718ba 0x5fc40b88370c8a 0x10142208a37088e) (w 0xa0412a805902a6 0xe4424b816f0706 0x95624d838f0712 0x16412a89850881))) (q (q (w 0x6f212ac497080a 0x20143dd8785052a 0x2d0440b87dd0fa6 0xe441c483830772) (w 0x14fc24b8e630cb6 0x10145fe809f00f2 0x97e3278814837b 0xd3c3b5864f0f05)) (q (w 0x20dc3d98c9302aa 0x20dc140825f0fa6 0x2822132c7dd04bf 0x6f461582650ad6) (w 0x26147318bfd013e 0xe241c180050cb6 0x14fc24b86630722 0x2ff20dec4050a7a)))) (q (q (q (w 0x274427426b880a 0x24c43087d30f0a 0x2ff43ee840500f2 0xe4420281bd071e) (w 0x9941dc85a0813b 0x27041358093013e 0x125c04e856102fe 0x101429f853d0cc6)) (q (w 0x24e1c883890706 0x24c02c840510e1 0x16343428812813b 0x1ba437188dd0de2) (w 0x54c43088050676 0x304c4e085410502 0xb0c2238383123e 0x10841d784c70c42))) (q (q (w 0x27420280590882 0xe24004816f1622 0x6f604982550722 0x1f4c3c2876b102d) (w 0x1f740de865b04cb 0x27448f8c13071e 0x54c0b782550502 0x10141c483910126)) (q (w 0x15dc1fd40938706 0x268441b409d9876 0x24c2028db90c96 0x48c29e41bd80b2) (w 0x10143258db9106e 0x52a049c1bd0126 0x12e425f80470086 0x14f409187ec8087))))) (q (q (q (q (w 0x366404984050cc6 0x1fb407040478126 0x24c20280050d26 0x168c023817900b2) (w 0x48c4d08d988247 0x24c0238059080a 0x16624d853a808f 0x10ca049c47d0a39)) (q (w 0x2d8a091c5a30c36 0x1c5c14341798912 0x383c2fd85ab0b52 0x1f1418a8792837b) (w 0x266447e42558ff6 0xe7c40b426b925a 0x1cd433586f9061e 0x9d65b2858f0b82))) (q (q (w 0x3420e2c1c50d31 0xa860468277889e 0xa962a388e7116d 0x1cf2156c9ef0015) (w 0xe7c36d82d707b2 0xace378872b073a 0xb8a15dc2b51b19 0x1c2215ec0fb0a8a)) (q (w 0x10dc21a83b507f2 0xaf42c6872b0e26 0x1b0c04381ab01f6 0x21e22784ff09f6) (w 0xa6c2e187011451 0x99c15940fb853a 0x3ec1ce85fb0bf2 0x1ce40d488730de2)))) (q (q (q (w 0x16341d385470a56 0x1cd43a7843511de 0x13fc27d80870e32 0x82c6a74087889e) (w 0x13ec27f870081f7 0x1d3c36d858d1486 0x23414b82830e6a 0x1d3c2fd420b889e)) (q (w 0x1cd214dc2970506 0xdc654429d8506 0x14141d042bd8222 0x213c0e287a0860b) (w 0xc561c38e3a838b 0x71618a82590389 0x15cc2b0822f1935 0x27c40db8a07175e))) (q (q (w 0xe1c0e28cd3142e 0x191c71687d6862b 0x334c18a859b0a16 0x6dc3d08387038a) (w 0x13aa0e2c3830fde 0xfb435488af0096 0x145c5d78a0707c2 0x166c2b0859f13e2)) (w 0x6ec3e943158a1a 0x6ee0db81c5062a 0x7140dd864d0491 0x6ee1c187ef036e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76170813119897921514856480),(1,995415378846400626),(6,136903090692231),(7,14161666199),(8,626472924402976964624937893966),(9,6125540257300004097690147737665578),(10,123155906691105),(11,1121523315909451977),(12,75264118786712700137881800),(13,74962293182698312127078598),(14,515043206896254627164032450700),(15,8006855315719552426126),(16,977368534273679392),(17,118761685377159),(18,972895730905170071),(19,126458535764150),(20,309512515282083774287235506198),(21,8523364152535823220878),(22,75264524642103368145567896),(23,673463562802440916150704545799),(26,1080987069898670224),(28,136904298438801),(31,869281600038428811),(32,11806208973589243486237),(33,527426234951974958342899630214),(35,14698537099),(37,64986883959153833083592850),(38,113813212414094),(39,124836680667673518697349151),(41,136355616604342),(42,1099004767009914994),(43,1013428677173059741),(44,990912328974418034),(45,1135039612819579085),(47,1035948325248319602),(48,123624471534788698534379552),(49,9335173996571570094173),(50,86446239720617418101612566),(51,1139547609688113266),(55,75263639108311990523805835),(58,792357796324364807038459904032),(59,279805884528870633537433624608),(61,9335174030109896532046),(62,8154442781860782784658),(67,10962522410936813305846571465585132070487233601550),(71,1085494517279613073),(73,557128029706887851581727973515),(74,1035947225468428422),(75,968389382498607239),(78,8892195421527541555231),(80,127008090284239),(81,8006855318471955570823),(83,510079659085119510680716787846),(84,1121523315238363340),(85,9187460451637516640371),(86,7121285482350571135129),(88,1121528813870309583),(90,792347518684199853932508037176),(94,66498631664601462463430801),(96,9335174025161289031864),(99,1085495068377948360),(103,1753143),(104,542281209391555010140188172302),(105,968391028141899890),(106,8855419053355559501905),(108,8117414157133615882380),(109,75264635322574959376261330),(112,8338914727845095194738),(113,66196068168295132548989075),(118,616567892599378012461369319538),(121,4685781378257443082445601746600050),(122,76473745609623726764548210),(125,1819554859134124081),(128,37781108803955435071840278),(129,1121523315909517519),(131,911220587444230069240163860512),(132,871585958248666644077842006032),(135,1013428127618302105),(137,76473745650158324044890312),(140,76473745605121778283888754),(141,9335174030110165229682),(144,11584848044704326213661),(145,8375790184001348624498),(146,43221496380180544797007894),(147,76473450461724046782029938),(148,1139527816330846322),(149,616562149279289524306938699809),(150,1040455223410811022),(151,1841989291702673418),(153,10588994101595125514272),(154,9187491979584224264337),(155,76473745654661374050680946),(156,1292568831210225696),(157,105563317084191),(159,4462667441651053929332178511077516),(161,138548934844507),(166,995415378376646854),(168,19647110820264355939172366),(171,981886983817388059),(172,75264155635162102235725938),(173,1751932692720738310),(174,1139534415615697111),(175,23878683284364725808521241),(179,16644489331),(180,8523409193480435769459),(181,986406526230118547),(182,66499000662538279307149450),(186,8523382168583465590898),(187,990912327095312498),(188,63774194625391914270318606),(189,7932964729695182004257),(190,4462669911486872350414054800654482),(191,123709286916303),(192,4462669911486872350414054800588938),(193,58034269075629479643316253),(194,37782510941182860168790047),(195,626464158805286995980201558130),(196,864778000075456545),(198,114363102060679),(199,1139532211961094177),(202,121508719665298),(203,279794096136885655473190256654),(206,626472923775778646273631125618),(214,95662813470735),(215,37783211994024354503131168),(216,5866771763054372855950),(217,16173719607),(220,864778000343957537),(221,1013428126611652641),(222,34155954793723862473629710),(223,123147517157405),(224,76171514199764863515476083),(226,118210453241889),(227,9187460452181030477917),(228,9187564032779745616045),(229,1069686582993754852333218693134),(232,105563586043937),(233,1008911880117420065),(234,8855365002463449587776),(235,75264524637605818181296335),(236,94905288935630121780789279),(237,1008911879848984609),(238,1008911880117485601),(240,8338914710249687531634),(242,69823509831548704830636170),(244,309514329630138468605683499040),(245,123708950945945),(246,4868318102953192130084776423186457),(248,626472924365939348094363811954),(251,869298093518168209),(253,8301904116411758010391),(256,75264524642104469267742834),(257,131955757547575),(259,626470506182407361891413753970),(260,972895731106128019),(261,20605326087135654973356500686502879257),(262,75264524664630714949877933),(263,338961116605600279790607406148592083353625),(267,136355616604215),(268,1884353),(269,1085494517078286505),(270,123709555343393),(272,73753072219680453824766066),(273,9335174030110500823154),(274,936862535705043083),(275,932345738648887327),(276,1121528813467205789),(277,9335174024063186772175),(278,53497365846896096621805582),(279,981902930294153331),(280,9187564043225575850098),(282,20605326087138375573040540156894117916),(283,6490925728341436600939762757861424),(286,1139543211977072800),(291,34155991763780352531103776),(292,8302003195060381950066),(293,75264524637605817912795250),(294,2398346975798534291481),(296,69823509831548701609443443),(297,37782326473739374294351901),(298,5801279234161443785724697627803695),(300,123709487816849),(303,569517102687011789821491413039),(305,710606902395427608525661249562),(306,58034269161180827448770586),(308,712762),(309,626472924366146531821647741042),(310,1121528813467689120),(311,126458871070816),(312,9335174030110097776754),(313,34155991687204313848209440),(314,5050924164081045943697422823063584),(315,542281209981927381692559122446),(318,8560329705974331482318),(320,105563720744993),(321,130868618266211813188427790),(333,279805883901577734095722766350),(334,106690101873919229694304270),(336,542281209981927381693565763615),(338,309514329630138465305336471566),(339,9187564043225642967215),(342,69823546725036849028481158),(345,560805281397815644977811022260677948833824),(347,126456052187152),(349,1085494517749325969),(350,65289927174381174294454407),(351,716158662482206859),(352,126457663111246),(354,517286689366230118061172669833153459150879),(355,75264487699076176057335889),(356,102816485367922),(357,100617327632498),(358,1017931725836279922),(359,9335151500564605853842),(360,86745039536134485736423450),(361,837769598262722675),(364,1116998272919207993),(365,9187564043226246914162),(366,69823804979453883109982376),(368,75264524642109967228846253),(369,240187269024894923367306575878),(370,136904768463029),(372,8892371096552592826482),(374,75262532168530987465097330),(377,10551893411576533925905),(386,1121514519010951282),(387,623997044324473749823011897524),(388,9335174024612942643314),(393,10551893412126692392977),(398,2535585955985303143781221217329166),(400,1581114),(411,1116998273120706712),(416,6973675491067398676618),(417,8523382168583667310797),(418,34155069282441135797829663),(425,76473745582602679024566386),(427,1837537373954220104),(431,9334903784441547784225),(432,12322933991431280402446),(434,100953275899579284265820174),(437,106115557032093),(438,8523409190179753369745),(440,1121514518809403545),(442,1139531664151781490),(443,1139543211641249949),(446,69823472938063306794721394),(447,1121520016703488160),(459,76171514199764863649734771),(460,5801323809674264364125649811922976),(465,1032479775902164654429017956383),(467,216059672625224),(473,8523364149785433104498),(477,1121528812863619241),(483,72846267147486191104483442),(484,8560329705974331457736),(485,569518312498392242719450267763),(490,34156139369243294849949728),(491,7464223873909382567510261274902572),(493,1008923428546789520),(495,7600923336368410181665),(497,127008157278374),(505,9187514494833447780466),(509,864778000343892001),(510,100957481194278136622710854),(516,990912328639299788),(521,5050914270538354700687120524247155),(529,8486475169637500330190),(532,1837521980254421017),(537,1040449725516931207),(540,23879015370789649801011222),(543,7822351843439678726283),(550,123323420671523352985853984),(555,986406525491798130),(558,8892371098751481864399),(562,7600923335263932129311),(567,1139534415279685789),(569,132505379938449),(570,9187523502580646174871),(572,9187564045973415370897),(577,932325396946477194),(578,12987016787981905813536),(582,626471412618535671879138083004),(583,2031809),(585,118211795902578),(586,968391032034115718),(587,120410819158130),(588,117112149532786),(589,120410953375858),(591,118211661160562),(592,120410684416114),(593,86441553675610017862246425),(595,6775032974612055878588697816588305),(599,126458468417626),(601,123709756219537),(602,309514329630138468605683433504),(603,1950137255880548374),(609,9335038907277064642675),(616,29319845736439718850330655),(617,12322825909438941618190),(619,68010194907121853201498257),(627,7969961829224621981831),(634,945838393240854617),(635,1747449987975569480),(636,1121528812326477993),(638,12987052816778052313120),(640,9335174030110903435433),(650,4462655047742924050855373231497355),(651,132506251927705),(656,1121523314298642585),(658,614086269606646240061766762648),(659,76473745654669071705972919),(664,1139547608681250930),(668,8302021236950171861131),(677,8080642276072411545714),(678,9335174025712856965339),(691,75264524664630714949877934),(694,1878069771875614780),(696,9150666051478529630323),(703,309512515282083774287235506190),(704,9187446934790850691186),(712,240188176272918688670088126495),(713,1121528812863414441),(720,7674777888649368551563),(722,7933054828629254725777),(726,12322888955985366671374),(729,75264155639668449299849369),(733,9187564043226314375342),(746,75264155662188648540119154),(747,3579082724898160984081),(748,9187564043224904753297),(750,1017933926738837618),(751,9298194926832661831741),(752,7600878292668978028559),(753,7383589410300383460056998363881504),(757,9150512881256066441231),(759,1139547611030061237),(760,1135030266232520905),(761,138553901629564),(762,9335092956520846590159),(766,5050914270538170206223134920802448),(768,1085491219147604110),(769,1135039612819316912),(770,124258908258418),(771,11142914320168420425742),(772,864776900563828769),(773,8597196169775274377330),(774,4612203982417885093917),(776,8560329705972183736494),(777,9335174029560409325768),(778,134705409843314),(779,134705409581170),(780,76473745632143375913828466),(782,134155586912370),(783,1139547609016713330),(784,134154512908402),(786,8486470661086043594866),(788,1121520016166199441),(789,136905640812658),(790,136905641074802),(791,842271545871089778),(792,139104664330354),(793,117660630016064),(795,8265136759850902552728),(796,1135043461982658675),(797,9150688560678224183411),(798,10588994084000791658528),(801,2292152473388800892537029227970585),(810,15053083658781287170102),(812,37783396411922745173442592),(814,136352327688256),(815,56825306493165181198278796),(817,986406529451376754),(818,1139547610761887858),(819,1121511768218574962),(826,1139542662221308018),(830,1878069771338743868),(833,9187491979034468393074),(834,11806740428032691372064),(836,9187564043223428407410),(840,213856219643910),(842,8043753311868605218931),(843,309519467786282299260091490318),(844,1581086),(845,224853617901608),(846,279807093454649707523289243680),(847,279803768724178321057532600345),(848,3547451),(849,827030387648830269847115128846),(850,76170813119897923394715680),(851,9187564043225643262066),(855,139103321661585),(856,9187564043226247241842),(857,123158187483167),(858,1121523865665069209),(859,1139534964968824946),(864,3514655),(865,3547423),(866,218256548134952),(867,124259646742642),(868,14462787848422581518390),(869,1040449725315334286),(870,3187015),(871,1139547609419415666),(872,1040445877024596103),(873,48362899542837422411882630),(875,3481903),(877,12987016787981637378080),(878,1139547610090717298),(879,8486488680436113793171),(880,76171514199764863985320051),(881,3383611),(882,3416379),(885,8523377665534265466995),(886,120960977617035),(887,3579064710499651502097),(892,3547457),(893,3219787),(894,213310893555784),(895,222656742391880),(897,1121528810648805490),(898,224306009833544),(899,986407080079966322),(901,138553095626845),(902,826971150172988688578250342470),(903,118210990121095),(904,123708950913169),(905,3383631),(906,3481935),(909,1531950),(910,8265069192108837552161),(912,2842945),(920,9335174018015335997554),(921,986403780672577675),(925,9003029041347177382002),(926,36271648864101102483046444),(928,4612208486017445355549),(930,8486488679886492393677),(932,139103053766856),(933,76473708761179823500034248),(934,1121515066753458290),(936,16644751475),(937,1860030631871299598),(938,124259378307186),(940,990912325082046578),(942,23879015370781403396653070),(943,8523377664984039940300),(944,2398324453952106733582),(945,3416445),(946,981899081869263046),(947,1884319),(948,1121530463808970936),(949,19647258389713345988214801),(950,29319698112943135964528654),(952,708163969013839053447290413078),(954,1080969473349263407),(972,963870386419859479),(980,623997044287575771271648575603),(985,126458199769116),(987,9298280537015010918515),(992,1139547610090455154),(997,126458199785502),(998,986407080079450226),(1005,14832836817),(1011,15436791990),(1017,4169432591649756012561),(1031,1099002568590942322),(1037,1139547610493157490),(1038,18777536180887004683810397234389057567),(1045,126457662562382),(1046,1049459124130234482),(1049,136354475982944),(1050,5801338663746843266007961497813024),(1053,986406529921523826),(1054,1022417731935420554),(1055,871585958027008451779867836448),(1070,16644882614),(1073,8855301948774091194429),(1081,3383583),(1082,2629919),(1083,12323505958480165519374),(1084,708167596529302768272017711126),(1085,34155069282443883503108113),(1086,972895731307700371),(1087,10551947470165694996502),(1089,8264979067335235330075),(1090,119311441690777),(1091,3383599),(1092,12986944725439260139551),(1093,8486484160886587252763),(1096,986406526230118514),(1097,1139547609687883890),(1099,136355548913776),(1102,1013430323420307610),(1104,136353267761230),(1105,116562259992721),(1107,990912328638808198),(1108,11806425149669892284448),(1109,15436791923),(1110,2482463),(1112,75264487744117670493724786),(1113,4868350298766709493825410859974770),(1115,10551947470165694996494),(1116,86441775180659589822799886),(1117,16644751542),(1118,136353267212366),(1120,8302016736099458162803),(1121,1135043461982617785),(1122,1017933924591100018),(1123,118211527385238),(1124,14508844018487257410519054),(1126,2629947),(1127,1044962122311065775),(1129,623997044324473768516387455091),(1130,19647258394216945615552526),(1134,3514721),(1135,11843246592869267939359),(1137,12322785372643577421855),(1138,119858512216118),(1140,309520072249192106574746091552),(1141,120407060603014),(1142,990912328840626290),(1144,3383643),(1145,2031791),(1146,990912328974811250),(1147,69823546729544850863652978),(1148,707150362641645626),(1151,544741980185123670825773383814),(1152,240188478504355576828488155176),(1154,1040449725382910154),(1155,986406530055225478),(1156,139103322218696),(1157,7018003428641322255550518705471498),(1158,623997044287575774020696080499),(1159,34154552733070276633559054),(1161,76473745587107379573063794),(1162,120407194820742),(1163,10551803340134145040398),(1164,117660630564928),(1165,117659959279646),(1166,3547439),(1167,1139531116342493384),(1168,65894168840374084862853258),(1170,123158188458017),(1171,136353804664890),(1172,123709622239385),(1174,1139547610493419634),(1175,76473745654662473360932978),(1176,9298280537012527595635),(1177,136352328237120),(1178,136354475720800),(1179,19647258394225192422604814),(1182,2744607),(1183,24181431293125797785845777),(1184,1139543210634641553),(1185,62871780463815627174445190),(1187,1013423729169129617),(1188,9187464955233519591538),(1189,12987070831177367224352),(1190,138548934615101),(1191,19647110820264355939139598),(1193,15200626059232449781792),(1194,14508844000472858901004302),(1195,972895731307430035),(1196,132505111175335),(1198,1103501769634365555),(1199,72543814295617704243101838),(1200,3481969),(1201,1135030266030686301),(1205,19647110820272602746191886),(1207,1135039612819210412),(1208,7084382987553988771984),(1209,37783211921949166198521888),(1210,65289669010057027776749704),(1211,118208171532426),(1214,1008911880251736097),(1215,1121520566325100658),(1216,83567246254135),(1217,19647258443765338347929626),(1218,132505379938511),(1219,66496823744058005826723980),(1220,614085967264501865862003089479),(1221,139104060407989),(1222,1139547609687761010),(1225,9335174018562608398450),(1227,9298280541962477576307),(1228,1139547609419292786),(1229,7969961830324536705174),(1230,1013428127551529110),(1231,968387731620257906),(1233,968390482010407111),(1234,1013431426891849943),(1235,76171514199764863985188979),(1236,74961702814824861019668632),(1237,1098993768202395762),(1238,986407080079573106),(1239,139102785249468),(1240,123709622509772),(1241,7084401006900703273116),(1242,1139534414810308722),(1243,136904298930380),(1245,100610615795727),(1246,8154429270512010625174),(1247,86871888371745),(1248,123709890977992),(1249,1117015867454496920),(1250,75264524642109967228846280),(1251,136903694032953),(1252,963857191877664907),(1253,9187577558973267247304),(1256,1013428677710078112),(1257,132506252378321),(1258,123709555318944),(1260,123709823721632),(1261,139104060383445),(1262,977398780709625990),(1263,29319845722916825407553568),(1265,279803768576604364068803043350),(1266,8117553798962124275826),(1267,1135039612819472588),(1268,1013430326775750810),(1269,9298023808194401697969),(1270,118211594494102),(1273,1292586425544015904),(1275,120410617782426),(1277,123705595469969),(1279,127007620407462),(1280,1121520016703504534),(1281,139104597278893),(1282,1022603762376443580140264611857),(1283,8302030246898272804978),(1284,1135039612819579088),(1285,1121528813870252208),(1287,9335174030110903435477),(1288,29319698112917294823981070),(1289,309519165813032273038830600224),(1290,69823804979456633566838958),(1293,1040449725517127830),(1294,12765709902292852490266),(1295,62871780463815627778539664),(1296,114363102093451),(1297,29319845736440270149648410),(1298,19647073926784454924361742),(1299,29319698112917294823981078),(1301,1085494518957400233),(1304,55616491349509745386070151),(1305,5050916748228279694518374927663136),(1306,1581171),(1307,1067469673812541582),(1308,1121528813870252205),(1309,1753203),(1310,1013428127752511641),(1311,8486475169637500305608),(1312,1302643),(1314,75264635363109005894017224),(1315,1121520017039089872),(1316,36574175444396339576037408),(1317,4482848325663525781442146834940040),(1318,1121523315976364201),(1319,12987503185538090393632),(1320,1121523864993980569),(1321,1121530463808970968),(1322,1013430876934512797),(1326,616561847416868611005405929655),(1327,1753281),(1328,614085967264501865862003212471),(1331,1121530461929537689),(1332,1139544861982859464),(1334,1121528814205984976),(1336,8043465012764586795031),(1338,123708816728209),(1340,11142914363599129722894),(1341,1950076232918024206),(1342,34155069322960886986653713),(1343,9298280541963484373200),(1344,5132046386646391757549858316468368),(1345,118209782145162),(1354,626472924402985975673557475504),(1355,1139544860908806301),(1358,544757697290793403921059741836),(1359,118211594018951),(1361,972895731106177177),(1362,139103053611165),(1367,1121523315976626377),(1369,968386083359547545),(1371,1044962120432017577),(1373,1135039612752363721),(1375,9187564043226247192749),(1377,1121530462734835865),(1378,8892371093253520957623),(1381,29319845686869884500394006),(1382,118207768879242),(1383,1085491220020101280),(1384,1085491220020125856),(1385,119861331747017),(1387,995414828620832910),(1388,121510733349021),(1389,1040450275608092807),(1391,1139544862318362829),(1392,9187523510829668040878),(1394,136903762043084),(1395,1121523315976560841),(1396,1040450275608289415),(1397,8560329705974532849870),(1398,136903761952921),(1405,11806479192865622130720),(1407,11806479192865622065184),(1408,1139547610493149365),(1409,626472924513770032253898473670),(1410,616564265785070719723181252782),(1413,136901614297260),(1415,1121523315305275561),(1416,66499000698567076326113426),(1418,8855419042361449373723),(1419,139100905865373),(1421,1008911880251703329),(1422,1135039612752437449),(1423,130306826453197),(1425,53199119357155448965939336),(1429,75264635318065312367788238),(1430,38219199492695229375153081855194292255),(1432,1044962122311327951),(1433,9335174029561080512725),(1434,75264635367604908268863694),(1437,1139547611365736648),(1446,65289410557456870878118033),(1448,1135039612819472587),(1450,9298280541962209190092),(1451,42041298039091981039655947453574930446),(1453,1139534414742790297),(1457,27506087995559712257204238),(1462,1040449725315375251),(1465,1121520013012082833),(1467,1121530463137489065),(1470,936862535436583047),(1473,76171514199764864320585902),(1474,1139547609419407541),(1476,13577668391508072071215),(1479,9335174031760506552529),(1480,75263639076759851607670918),(1481,8855274878243026100282),(1486,9187582063123053093072),(1490,136353335009462),(1493,4464548965583463874585),(1495,123709890822301),(1496,1013428677374443677),(1499,9298167939323516395550),(1503,981904030141407378),(1506,1013430876330262673),(1509,569510452340436130371662635030),(1513,100065758928919),(1515,8043600154838469697559),(1517,5050916749743348250800121921994896),(1518,986403230916870298),(1525,9150422813657874776121),(1527,124808999886995),(1531,986406529988247702),(1532,1040455773166624934),(1533,986403230916862106),(1536,69823804979453883109982342),(1539,95665095450673),(1541,1044962121573064870),(1542,8043708259925788049435),(1544,102260688543771),(1545,1135012671697158205),(1549,1121528813870399654),(1550,1013428677307007133),(1552,1040450824827379878),(1556,1859699),(1559,1035947225669755014),(1560,86446239720617418101612558),(1561,927828394320977935),(1562,13577312602188029493265),(1563,8043618172539877081231),(1564,62871706577752443885592712),(1565,1008911880251637793),(1567,8855274911783164182555),(1570,119861130215514),(1572,7600923336362504347663),(1574,995415378779332754),(1575,65289410570967669760229511),(1576,126456052285468),(1577,65289927304997658451706002),(1579,1085495068646342832),(1582,1139547610761625714),(1583,96718677547955176427749399),(1584,123709286916241),(1587,623987670869231663152156336160),(1588,65289410719586457463455889),(1589,64986551913254707258335368),(1590,1121528814205984944),(1591,8265069173412978876431),(1592,9298140911124588765262),(1593,8855364983772758269967),(1595,1085491220020134100),(1596,1139547610761887925),(1597,13577731441902855397424),(1600,1013430325232271517),(1602,616566985831266862540575596744),(1605,8597218685024632193230),(1607,8892344068353730928655),(1608,981898531710288010),(1610,1085497267669303441),(1611,8855364996965891448886),(1613,1013428127618662560),(1615,1013430876397363345),(1616,1008925627905581208),(1618,15435620391),(1621,1135039612819472525),(1622,119850727104539),(1623,1013431426757615773),(1628,105555331112985),(1630,139100906021032),(1631,139104060407869),(1632,10551929462364255281166),(1636,75264524642109965081100456),(1638,13577312604387119996975),(1646,11806425149670160719904),(1647,11806208974138932191257),(1649,2031731),(1650,1121528813870227632),(1651,23878388113937700028153887),(1653,41875225666782005104206695762565955729),(1654,2398328957001978265617),(1659,5801308950768048777645503533146144),(1662,810740302440702093),(1664,13577312602188029632529),(1666,1013428677642551441),(1667,309514329630138465305336471574),(1669,1013430876934668495),(1672,1121528813467697312),(1673,123709823328401),(1676,1121528814205984849),(1680,9187491980133442781341),(1681,1121520016233332893),(1682,1139543212782420168),(1683,9335174032310597722319),(1684,950361788171845811),(1690,86441553765684210439553055),(1693,9298276025712023183453),(1696,1121528813870096557),(1700,75264635291046463315312792),(1701,1121528812259319953),(1703,1499182),(1704,10551893420373096783894),(1705,86441406191725022686732313),(1706,139104933027954),(1713,279807093454708262015361998880),(1720,138542827675707),(1721,85766269542459),(1723,240188478504319548031469191208),(1724,86446239720618525129564192),(1726,136351656935452),(1727,1121528813870317752),(1734,1085494517749383337),(1735,131956831314032),(1738,131947905556559),(1739,131955220553809),(1740,1753270),(1741,1121530463137374361),(1742,136354878177310),(1747,1139531116342124698),(1749,9335174030110903369933),(1750,1491059),(1751,3579078221848289452046),(1752,136354073067610),(1753,7600896314764337471503),(1755,138555109589116),(1756,1884275),(1757,10551974491763392094230),(1759,136351925583930),(1764,136355549462640),(1765,126456052252696),(1767,1884215),(1770,5801279234161443803774831741747232),(1771,1753209),(1772,2031830),(1773,126458468679770),(1779,9298140900131283918875),(1780,1085481873164558512),(1781,72846304009446391815987376),(1783,8117414155483744403483),(1786,2031846),(1788,708167595791243854139286085654),(1790,708174246064032542235635736590),(1795,8523373161384681005198),(1797,119310837670039),(1804,1040455771018895529),(1806,1753191),(1807,1884374),(1810,131956832125040),(1817,76170370064718250629636177),(1825,981871590654828571),(1834,1499166),(1837,37783396411922745173434400),(1844,1288116356994252822),(1847,9187491979034602627275),(1848,86871082803233),(1854,1139534415280079048),(1856,65289853522512868277403784),(1861,8302021240799134081227),(1862,83566574952471),(1865,8523391177432659263695),(1870,1491065),(1871,7637672709877644050571),(1876,75264524642109967430238414),(1877,1013430876934234265),(1879,1013428676837245085),(1881,1302574),(1883,534854175943384603354314457224),(1884,2031671),(1885,968390482144624790),(1886,2031798),(1891,1884342),(1894,123158188507169),(1896,85772108046369),(1900,83569393803297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162418ac3a30e59 0x34ec43788491012 0x193432388530fae 0x2214223841917ba) (w 0x4fc27885130a22 0x62c0a781950322 0xdcc635804b028e 0xec19680ad0692)) (q (w 0x7140dd82b103ee 0xee0db83830fde 0x30c06580731d75 0x5f4078813d0262) (w 0x50401140ad874a 0x30e038800b0346 0xdaa065ccfd033d 0xec10941318076))) (q (q (w 0x6dc09883a5064e 0x2b64061413f838a 0x2c01b870f1646 0x4f446380cc8187) (w 0x5bc0cf819915b2 0x4fc03880c3007e 0x6dc09883a5038a 0x38c2888c688187)) (q (w 0x4c4061810b01d6 0x13a2061c1b7038a 0x197c52580e7028a 0x3ac10980710302) (w 0x72073c0090216 0x228c0398ceb186e 0x12ec03e83af154a 0x5f427484ed169a)))) (q (q (q (w 0x5143ed8c38803b 0x760be801d110a 0x64c03e88a30199 0x2b461b80ca819b) (w 0x50409e84e9019a 0xc9c073801d01e2 0xc9c073804b074a 0x6dc0e281bb074a)) (q (w 0xec1b580c30076 0x444518401d8702 0x18e456b80028097 0x6642bc80e505de) (w 0x144c44280e301b2 0xf405b80bb017e 0x3bc0858c6b0296 0x1f6c5108002807b))) (q (q (w 0xb4c31c82ee815b 0x14440b78aa5015a 0x52c0cc81a30a26 0xf4005803f00d2) (w 0xe0c19380ef0096 0x6dc0e283810426 0xdac00e82ab0076 0x3a04274401d8076)) (q (w 0x6ec0df403b9d6e 0xf400e87ba807b 0xf44df87ce807b 0x266200ec1bb003a) (w 0x7c050403d8a26 0x7400a401f8d96 0x44462740158376 0x127c4d5401d8a22))))) (q (q (q (q (w 0x561c38014807f 0x20543c181df1099 0x2b6c2898eb88097 0x2b61c887ef0ece) (w 0x2b6c05bc50b1d71 0x5449283910fde 0x26942cf40ad815a 0x2fe00a89248177)) (q (w 0x25d2056c0ad0ecd 0x1c41d78213077e 0x8c062407180e6 0x30ea011c1b7006e) (w 0x540db80230b3e 0x167c58d4023815a 0x540db80230187 0x6dc0614023815a))) (q (q (w 0x72061c0ad002a 0x762cc8baf0326 0x53c0a480f100e1 0x7461d8037057a) (w 0x6dc01180c30222 0x25f200ec0ad002a 0x540db801d0b3e 0x54766401d815a)) (q (w 0x74038c50d0047 0x9640c4401d815a 0x7458d81b90187 0x3aba00ec0ad002a) (w 0x62461d83fb0a1a 0xfb40568015036e 0x9640dc40cb803a 0x32c01b80cd9636)))) (q (q (q (w 0x1f4a01bc0ad002a 0x1e8405680151972 0x2ebc03e84e68197 0x3c40bf859b0ac2) (w 0x4440a4801d000e 0xdc0db80cb0a1a 0x32c088850d0076 0x8c01b8007036e)) (q (w 0xde005801d815a 0x15840db850d0b35 0x8c00a80c30046 0x1f600a82808077) (w 0x5cc0b5403b8076 0x318430440ad822a 0x6dc2cd859f0ab6 0x14e400540c3802a))) (q (q (w 0x2b400e80c31362 0x24545fb810d13d2 0x7448a40c3803a 0xde05680368197) (w 0x1742768bfb0b3d 0x366086850d036a 0x38e0db80371da2 0x1dec63080bb193d)) (q (w 0x2c06c87a1039a 0x7400a80e30f5e 0x32c44e81b7015a 0x2ee0db80c30922) (w 0x224201bc0370075 0x30e08683911b5a 0x20ec47b83f10189 0x15942b48ad90b46)))))) (q (q (q (q (q (w 0x1fbc326805901c2 0x76c1c8809100d2 0x6dc00a80370186 0x1b4a01bc03b0176) (w 0xdc0ee81d3021a 0x6dc056801d002a 0xec48a803b0176 0x540e84037803a)) (q (w 0x141c492403b909e 0x7424a801509d2 0x5440b40ad92ee 0xafc0868ed90177) (w 0x2b6427803b015a 0x7415f81b10015 0x8942d240c38132 0x30e06189771146))) (q (q (w 0x31406482430089 0x3160b28514808b 0x15ec2f884210089 0x1a40628003031e) (w 0x6dc08689770122 0x58c4c34069803a 0x6dc03988fe818b 0xa064c01d057e)) (q (w 0x1fbc05f80c90c9a 0x2b406180690722 0x127a05fc03b006e 0x1fbc1d789ed0c9a) (w 0xafc00e800b0722 0xdc05680c300d2 0x3a7a034c0bf0076 0x2fbc60040ad82ca)))) (q (q (q (w 0xbc4328804b1436 0x1fbc0058015003a 0x6dc1c980ad0722 0x540ed810d003a) (w 0x6dc0b180a6817f 0x43400e800b003a 0xa053c01503b6 0x3ae205fc0bf1482)) (q (w 0xdec109864d007a 0xbac1c887ef04f2 0x6d4028819b033e 0x2fc00a81db021a) (w 0x1a40538165006e 0x3ae201ec03b036e 0xd41c887ef0236 0x14402e803d085a))) (q (q (w 0x4340db8165036a 0x2fc053801503b6 0x30e03480370076 0x27ac75c8c6d1b9d) (w 0x67c17583910fde 0xf421680350336 0x5940da805100ba 0x540ed810d036e)) (q (w 0xdc01d80bf014e 0xdc431d40c980d2 0x32456f80c312ba 0x2401e842d006a) (w 0x66c0cf82eb00ba 0x76c08681b500a2 0x59401b80bf002a 0xec0db8069014e))))) (q (q (q (q (w 0xf6328804a806b 0xd41d78ab3077a 0x1fbc028819b01e2 0x29c0b28391036a) (w 0x540ed810d036e 0xdc01d8069017e 0xedc02183ae806b 0x740db8ab309d2)) (q (w 0xf2021c885021a 0x31420f8425120a 0xe443f780430016 0x43405f8035015a) (w 0x6dc01d806903b6 0xd601b801d002a 0xd40db80b713a9 0x2eba01dc3910fde))) (q (q (w 0x30742cd8003045e 0x28f2021c9b1007b 0x10c304810d137a 0x6dc4d8859b002a) (w 0xdc0db803b1936 0x1254551403b806a 0x167c286801d18c2 0x205a025c1b70a1a)) (q (w 0x1672028c7bb039e 0x1efa02ec1b70006 0x32bc32e81cf0c82 0x1742858015193e) (w 0x17602587a1043a 0x14244d8841f0089 0x251c2cf801d036e 0x12c0db805d0132)))) (q (q (q (w 0x2c08a89568097 0x11c44d8801d18c2 0xec01a80370096 0x1e8400a80508097) (w 0x12c0db83910126 0x2a8a028c0350076 0x31844d8805113a2 0xec01a81b708e2)) (q (w 0x26c4035804480a3 0x74087859f0a12 0x12c02881b70122 0x238a00ec0350076) (w 0x9641404035927a 0xf201dc01d002a 0xfec2868037036e 0x5400e803b0312))) (q (q (w 0xde00a801d1d9a 0x15201dc51300cd 0x9201ec4930c5a 0x30ea022c99d076e) (w 0x540db8189021e 0x3b3401b821c8097 0x740388015003a 0x7400a804b019a)) (q (w 0xc942d9401d806e 0x1f46408042806f 0x5ec286859f13aa 0x8c00e8015036e) (w 0x10c64d40158176 0x741c680148047 0x1b441e28920802b 0xe446cc4005800a))))))) (q (q (q (q (q (q (w 0x7600a85871d9a 0x74021c01514bd 0x8e412285bc803b 0x211424d80d08097) (w 0xe143ee808d054a 0x113c1c08805003a 0x35fc433882710c2 0x144c19886cf0142)) (q (w 0x19347638d991d7a 0xe1c3e983830fde 0x15604680d080a3 0x199202ec5410dd9) (w 0xd0c482870b083a 0x162c2c78541088e 0x3f40d588730e56 0x1e4614837d0fa6))) (q (q (w 0x13c4282804d142a 0x7405083c10152 0x1443d083830fde 0x36641c18ec7070a) (w 0xeac47b40698706 0x23da035cae502b2 0x1c6326802102ea 0x113c03880550fa5)) (q (w 0x6cc24d8861060a 0xe04402864d1d8e 0xe0c3f7801d14be 0xe143ee8069104e) (w 0x278c27881c680ab 0xe143ee801d0d3e 0x3f402a8069104e 0x1443d083830fde)))) (q (q (q (w 0x1fbc0d9832080a3 0x14434c40558706 0x1fbc326805510c2 0x15624780518706) (w 0x1a6033854d1259 0x84a038c34d0739 0x15042c5407d86ea 0x24e24b897e8123)) (q (w 0x213a04cc18504d1 0x220c420405180a2 0x211438584d0814f 0x2de2a484d0815b) (w 0x31143f587e10f56 0x1efa05dc8370ca6 0x20cc4048849016e 0x72a05bc8370c8a))) (q (q (w 0x20443986c30e56 0x194c3bb84510626 0x135426c876c8103 0x1f942f08081017f) (w 0x34d440640818ca6 0x34d46a740c39022 0x1efc2a48263018b 0x59c42488531012)) (q (w 0x6944be86410cba 0x34c1d740c982ae 0x3dc154808f1282 0x175c3c88dbb0eee) (w 0x15241a78bab04c6 0x24cc6be8dbf0fea 0x6944be838f126a 0x19643fa408f842e))))) (q (q (q (q (w 0xe3c49a89330fee 0x6944be89631826 0x23c47240cb842e 0x2dc06481570196) (w 0x23e10b81a512fa 0x1eec427854904c5 0x30c40ab8805102e 0xe7205bc1a512fa)) (q (w 0xb542ab86ff01f6 0x13f42a9834f0242 0x1fa43da80b504c6 0x21043ff88111092) (w 0x1b94378872b016e 0x23461886bb10e6 0x25f410b808f0fba 0x1e12047c157034a))) (q (q (w 0x111c2288d8d056a 0x172455b83b111c6 0xc1ba83770426 0x213c4328645106e) (w 0x30440d486bf0e2a 0x23c21781a5072a 0x23cc3ee808d19c6 0x205c6338864811f)) (q (w 0x23c4338805109e 0x23e42281a51d9a 0x26ca05ac0150ea1 0x179412c89411316) (w 0x81c2ca89b11502 0x2b44093838f0a06 0xc6c1b687a0816f 0x219c1a8857f04ca)))) (q (q (q (w 0x191441b8003016e 0x23475e881710ca 0x20140b088f30fba 0x23c671842f034a) (w 0x15d458e8bae816f 0xa0423d859d0b3e 0x69405b81b7013a 0x209c047c845011e)) (q (w 0x3263208808816f 0xf046f580b9143d 0x32e234812d17f2 0x140c0658e93159d) (w 0x1e92065c46908ba 0x214c513888501fa 0x172455b40cd89e2 0x110c2418a8081a7))) (q (q (w 0x3661e0875f0b42 0x26bc0c3827913b5 0x364071c45f130a 0x2b4c1d9838f05d2) (w 0x37641e080d30142 0x34e67180b7034a 0x38c221828b1bd5 0xf041748ad30436)) (q (w 0x6941ca88bb0142 0x34e67180b701a6 0xfdc03c817914c1 0x241422183a9075a) (w 0x213a06cc3c10ebe 0x124c50d80f7144e 0x58406c8447130a 0xc32071c0a109e2)))))) (q (q (q (q (q (w 0x29454183370246 0x20f402580b90572 0x14345688deb0b42 0x284234812d0196) (w 0x38c17483b30782 0x338c05b81a5071e 0x286a065cdd9100a 0x1e45b18489159a)) (q (w 0x270c20080e387ee 0x2843af89050886 0xa442a40e58782 0xb6450d80f7144e) (w 0x117c4c288850926 0x28427880e5088e 0xa3c0a8402982c2 0x14346f5807905b2))) (q (q (w 0x2840148469025a 0x338c6df893302c2 0xa606580b701a6 0xa601480cb1175) (w 0x168422180e31385 0x2840d2875f120a 0xa442240b78782 0x1c7428b84648053)) (q (w 0x1492065c1a507be 0x32c766846d0e22 0x6dc00a809d011e 0x353a014c029034a) (w 0x201c047c44f1492 0x2763fd88091002 0x17ec14282610565 0xa5c40e89610dae)))) (q (q (q (w 0x225c35f8873089e 0x1f740468d350c82 0x32e45e85a7071e 0x32e065864110a5) (w 0x2124423808f1081 0xa404e80cb1042 0x32e0148860813b 0x1cf204ec09d02cd)) (q (w 0xd2c4b08d0107a6 0x21ec35f8151069a 0x22dc14f8453127e 0x34e0b085eb0f12) (w 0x1a1437888730189 0x9643df834f01c7 0x169c434875101a6 0xa406488bd0c82))) (q (q (w 0x212204ec167013a 0x284204ec09d0c82 0x257c22d80c980f2 0x34e27888530f12) (w 0x27401485710ea1 0x17ea04ec817016a 0x213a05ac44f0566 0x3af44138865011e)) (q (w 0x2d6c3dd408f8196 0xd3c43384470f42 0x219457f81070636 0x1f7414b88a919ba) (w 0x21cc4b086f1071e 0x201404780cb0d7e 0x21144138805018a 0xb6402087be811f))))) (q (q (q (q (w 0x1bc46db86af04b2 0x1fd445d887305a2 0x23e0478ebc8083 0x110c2d084830ef1) (w 0x1f74524844708b6 0x249c1e083b3071e 0x213a062c8091002 0x3643ee84471492)) (q (w 0x21943228837071e 0xa40d28861018a 0x22ca062c08f013a 0xa5c4a7821501ee) (w 0x1e43ee8beb121e 0x284096838f0a1a 0xc6c0a840cb924e 0x1e43ee87a1052e))) (q (q (w 0x284096838f0a1a 0x5844328645106e 0xa406288610196 0x276422808f013a) (w 0x7c0f28009023d 0x1604d80050d96 0x1e43bb845b1421 0x3724069895f0c8e)) (q (w 0x7e49a84f1174a 0x118452480cd0fe9 0x143ee80b7088e 0x37240d28935003e) (w 0x58445d80a1174a 0x32fc1cd401f9b62 0x21cc6db841d0de2 0x22dc2bf89051d26)))) (q (q (q (w 0x26c403c82d902fe 0x7c09689290a06 0x36c445d8dbf0142 0x205c04e808f0052) (w 0x39c44fd87a0803f 0x1acc0e181a50502 0x163200fc817003e 0x1132014c4490aaa)) (q (w 0xc5c34d808f8852 0x1d1c05a409b8052 0x322038c6f100e2 0xd443b5409d888e) (w 0x2de3be882f016b 0x234476898916ad 0xe3c56287dd0e92 0x2a0c50d40c58936))) (q (q (w 0x1022064c0470936 0x162c2a088f51bd2 0x1bc4395839b0cc2 0x23544398447051e) (w 0x1f740468d5101a2 0x21940628c13071e 0x209c00f8ce30936 0x1cac04888f4818b)) (q (w 0x6a43ae887307ee 0x13d41c787dd011a 0xec4448815310ca 0x126c06280f709de) (w 0x2464138ce3003e 0x3542062c759114d 0x23dc07b84f113e6 0x2b642b2856913da)))))))) (q (q (q (q (q (q (q (w 0x126c21980c50a82 0x150472d882e8197 0x32c47580591b4e 0x2194048838f0fba) (w 0x7c24d8433100a 0x21946eb884f19c6 0x2346ca80d08123 0x312066c8270197)) (q (w 0x332069c49b0ad6 0xe3c3ee8dd70936 0x2444328ce3003e 0x3a740d28ecd109e) (w 0x224441b409190ca 0x7c0648dd6819b 0x24667188650122 0x289c00584470319))) (q (q (w 0x284278815316da 0x24474e40d981ee 0xc32048c81710ca 0xde408b854b066e) (w 0x1a342868b110682 0x2c7c2cb80d31316 0x16420484330dda 0x37642af849b13ca)) (q (w 0x69400f8ce30122 0x15744d288f681a7 0x230c18640e58ab6 0x2a0c165803f0a96) (w 0x16437680c51622 0x126c21980e511da 0x338c04880d31bb2 0x376201fc1a5003e)))) (q (q (q (w 0xfc00f8ce30192 0x14a062c167007f 0x24a44d64053807e 0x1040d380f71d1a) (w 0xfdc0a98a7d0f12 0x1fbc07288f500b2 0x22ec6df8e9d1b92 0x31401f80911142)) (q (w 0x10640b8053003e 0x2840728e8b11e9 0x7c06288bb00a7 0x7e020803f0122) (w 0xfc00f80151175 0x7ac5e28188803f 0xb140ec403f836e 0x1bcc37188f10ec6))) (q (q (w 0x112020c3510de2 0x26a2048cbaf195e 0x9640f98c6113b2 0x332062c5750d5e) (w 0x1d2a064c0f7020a 0x1adc4c2801b076e 0x1abc3c1401b8b46 0x37d2066c84d0f3e)) (q (w 0x2df43a5401f803e 0x34e30e800b0c62 0x11c24d80970015 0x21d466e4097918a) (w 0xcec161805e81cb 0x22144cd405f8dca 0x14ec2b087ae81cf 0x1bba075c15302aa))))) (q (q (q (q (w 0x2154417878b1bce 0x2b9450783ae81df 0xa1c4568c3081e3 0x1f741028c33153a) (w 0x8346a082a314a2 0xa3c11c8c790426 0x36ac2f28421084a 0x2abc07883ad19ca)) (q (w 0x306c10a85c5034a 0xa9c4b840f1803e 0xb847548a0b1afe 0xae207dc5c504fa) (w 0x28e450589590512 0xae41088930820b 0x1fbc11c82890606 0x41423f864d19ca))) (q (q (w 0x171407d8aaf01e2 0x3c600f8c291836 0x84c1548b011991 0x171451c8a0b0576) (w 0x9f42828a0e820f 0x41e2e2810708e6 0x258c60989df109d 0x31bc1a889368217)) (q (w 0x219c42281af1002 0xc0c27887690c4e 0x176c3ee8b8315c2 0x282c536828f0552) (w 0x171460d8215034a 0x7c61480f1020e 0x13a418587ee821b 0x11cc282864d072e)))) (q (q (q (w 0x3c408388d3021a 0x3c600f8c291836 0x9041f180c7030d 0x28e45058dab020a) (w 0x4162e2881b125a 0xf6c5c783e91a49 0x17146aa892d020a 0x4361dd8200820b)) (q (w 0x1bcc4b18c130cf9 0xc3c17382370346 0x43e31582e50cd6 0x43c1838a9d0215) (w 0xa3c6558a7f040a 0xeb453685db1416 0x13c42e2810513ce 0xcac335410b821a))) (q (q (w 0xc341ca410f8c56 0x382c4e281118c2e 0x13e402582390ed2 0x144c08782130666) (w 0x43427880ef0216 0x69451c8abb1416 0x42e00f81050b8a 0x237467b84a70211)) (q (w 0x1bc437b88730e26 0xa3c153839f0fba 0x35fc18781a50462 0xc9446e883e8213) (w 0xa9c1cf83950dee 0x43e6bf830f051e 0x11fc4ff83030101 0x42441b810f19ca)))))) (q (q (q (q (q (w 0x111c42781051afe 0x7c07881a50216 0xa3c57f88048103 0xebc39a8ce50df2) (w 0x13c458e80ef1112 0x111c1ed884f0102 0x7c07881050216 0x84c34483948103)) (q (w 0x28e450582bb0552 0x20400f80f1034a 0xb3c00389dc81df 0x280c30f8b031616) (w 0x2f2003c5c50cd6 0x2c2c10980bb05ca 0x2ee2e282af056a 0x258c6098a33109d))) (q (q (w 0x289c04c8a70817b 0x2f40d08153109e 0x25bc301827b10ce 0x20dc00380bb18da) (w 0x131425c866b09e2 0x1a9c28284c10a32 0x3bc22384730c5a 0x7c2e280f10102)) (q (w 0x20661488ce800f 0x178a04cc0071b2d 0x17dc05dc6c50e7e 0x1d3c18c83170de2) (w 0x2324141815110e6 0x1f746378399052e 0x84c3d0825b071e 0x17040d28b85006e)))) (q (q (q (w 0x29c41188010b9a 0x19343f540bd90a2 0x214422580bd01df 0x1c00f80991046) (w 0x2ec1eb40999476 0x1bc41278319062e 0x21cc464815112c2 0x22dc22582970d7e)) (q (w 0x210405388510f42 0x2ee63788011046 0x6941c787dd1b2e 0x144c00385a70cae) (w 0x28ec6d68099003e 0x1a4427b858a8133 0x237443f80f905c6 0x1bdc042808910e6))) (q (q (w 0x30343cb81510de2 0x116414b88a90ff6 0x218405ec1a5089e 0xdc06a838f0fba) (w 0xa5c0a840f1803e 0x214404087dd18de 0x1c0d280f1014e 0xebc2078671061e)) (q (w 0x26433486350dd6 0x193464b4099803e 0x266003809901de 0x260c4ef824f1aed) (w 0x122c2a18a2281df 0x3bc1a6869b0e0a 0x1e5c05e8319062e 0x116414b87fb181a))))) (q (q (q (q (w 0x21840d2844f08aa 0x1f7405d84f101aa 0x169c32b81a5071e 0x7c04c8513000e) (w 0x8d204cca3b1b5a 0x2344038793010e 0xc3c1398860810f 0xec434a86350cda)) (q (w 0x34d435f8715086e 0x169c32b8daf010e 0x23401b84cf0ce6 0x211c12d820a810f) (w 0x19cc04382130f36 0x21e01b8b85161e 0xc6418b8901048d 0xa5c12d84ff09f6))) (q (q (w 0x1e5c109807704e6 0x2c3c04388211052 0x37f203bc037170a 0x1c6437c86c31152) (w 0x2222043c08d11c6 0x21cc46e887905c6 0x1bc437b80850112 0x1e5c14b88a902a2)) (q (w 0x103c0438829181a 0x18d434a83af0762 0x17043388669061e 0xdc37581a500ee) (w 0x1de1c787dd109e 0x69458a8c731421 0x4c3a185e2810f 0x2340428797025e)))) (q (q (q (w 0xb5c13382831b66 0xa5c4548cdd199a 0x21e4572840f010e 0x1be448e86c312c2) (w 0x69444487350e5e 0x213c009c51309e2 0x169c03b838f0fba 0x2646d68a3b05e2)) (q (w 0xc7203bc007003e 0x201c1a8838f035a 0x1a12042c44f10d6 0x20bc63883510082) (w 0x214020c8290ff6 0xd44071408581aa 0x208c420885510a2 0x26ec15240879002))) (q (q (w 0x266423886b0113 0xa5c69a887300e1 0x169c32b838f0fba 0x284c1e983568177) (w 0x1f7414b804f11c6 0x1c4c46e858d071e 0xd4434286f10dee 0x201404c80bb1096)) (q (w 0x26402088208133 0x1dc6d68087010a 0x1fea020c007003e 0xc3c33540779726) (w 0xd241ea80bd0b82 0x224c2ed87dd0a26 0xc30c838f00ce 0x1ec2042c4551aaa))))))) (q (q (q (q (q (q (w 0x15042a4898d00fa 0x21441b807d89a2 0x35403b8861089e 0x34d2042cd5516ee) (w 0x224c3ee834901ca 0x224a04cc003071e 0x1cd458b858d0a82 0xa5c6d782830f5a)) (q (w 0x6943ff88071b66 0x20dc38a84d28177 0x23404c86bf1422 0x5841c787dd1a6a) (w 0xc00980668133 0x2ddc04c807c8027 0x2fc6a8407d9aaa 0x2084038808d10e6))) (q (q (w 0xa5c009883700fa 0x213c04280bb10c2 0xbc45bb838f0fba 0x4e6aa85a70cae) (w 0x13c4289820f0f45 0x1c6101800300ce 0x144c1a4824d0f2d 0x33c00180671126)) (q (w 0x1dc0b08071089e 0xea038cc9701aa 0x1a6c32a403b8006 0x8cc17b825d05aa) (w 0xe741cd833d0676 0x289c39a86f90d42 0x224c27883491112 0x195c267800300ce)))) (q (q (q (w 0x1f640281611b32 0x13c41a488df19bd 0xec03388930f36 0x1f43f48c450006) (w 0x169c009884f00e2 0xee04488668027 0x1c61c78c070969 0x2184038803b105d)) (q (w 0xf441fe403b900a 0x69a038c6fb074e 0x135404586fd02b6 0x1c436481cb09e6) (w 0x22242c680290aa2 0x1be4439871311ba 0xd4434286f10dee 0x1ffc410884b108e))) (q (q (w 0xbc40438d970076 0x10400985a70cae 0x2bea01dc01f000e 0x10c417b8a1d0e42) (w 0x21ac16888b910fe 0x1dc4138161089e 0x341a038cc9701aa 0x1fbc43381e905ee)) (q (w 0x21140098071100a 0xec00f80070082 0x4640334007909e 0x20dc40284d10a82) (w 0x1d341094013826e 0x4c433403b8b26 0x13e40e482128027 0x23434b40418e06))))) (q (q (q (q (w 0x10641380410fba 0x10422383150b19 0x6142a3883707e6 0x36e4402801306a2) (w 0x4e422801f000e 0xa0c49b87190b59 0x45c3124041811a 0x1b0c1b281aa80e3)) (q (w 0x1f639587130e6a 0x6946d982970379 0x21da042c8070ff6 0x1b5c38a8607194a) (w 0x1f7469a808d0d7e 0x1c4138805071e 0x4e42788450026 0x1e00980071d8d))) (q (q (w 0x4e4d3850f0dc1 0x1d245ab84dd0b75 0x2d42043caaf0762 0x2260688537088e) (w 0x4c2e285bb09ba 0x30a42db88cf010e 0x41c07d40878b8a 0x9c45bb82128117)) (q (w 0x294a04cc6891aaa 0x9f43ed80d10c2a 0x2ee2e28a09088e 0x43430a844701a1) (w 0x23404340bd94a6 0x171461488cf0fba 0x704614808a810f 0x209c00f8007010e)))) (q (q (q (w 0x22e2878b04810f 0x218205fc08d0535 0x113c05f40d5810e 0x17041c787dd01aa) (w 0x238c1d885b6817f 0x113c14b82830e32 0x233c3ee808d10c2 0x209c04380bf1852)) (q (w 0x2fe3988068810f 0x23458f8d1901a1 0xe3c56287dd0b02 0x143c47b40d58936) (w 0x9da071c3a90756 0x126c06a88611376 0xc943b440d5803e 0xebc05e86151942))) (q (q (w 0x2ec04488ed0792 0x2641c787dd011a 0x2f42dd40898b8a 0x1f740468089163a) (w 0x72a044c099071e 0x113c14b82830e6a 0xe3c3ee808d10c2 0x35400f8089106e)) (q (w 0x21e4138007010e 0x36e2044c50f132d 0x2e4423a40bb810e 0x224441689f7023a) (w 0x11e451f40bd8936 0x19dc27885db0076 0x10745ce403b8b16 0x23d445384090f9a)))))) (q (q (q (q (q (w 0x1d8c395803b0a82 0x54c0d486bb10e6 0x1814313880b017a 0x1de42d1880f0dba) (w 0x344403844708a2 0x69424d807104ee 0xee04688031c3a 0x126c6aa87311669)) (q (w 0x3461d88706817b 0x3dc08e8b910872 0x14fc44889f707ee 0xcea06ac49b034a) (w 0x168c30282c31ae2 0x1b94065849b017a 0x3540a981a90d76 0xec046849b00e2))) (q (q (w 0x7c1c787dd1c3e 0xee00380bb010e 0x126c6aa87311655 0x213c01d882680e3) (w 0x2f6a043cdad0077 0xe5458f88f50bb2 0x126c2e2815900b6 0x3ca02dc0e3017e)) (q (w 0x23e406f8acb0a82 0x18b447b89f702a6 0x1c1c07b85af01da 0x126c29489ad0f9a) (w 0x54c51340bb81c2 0x2b943c989f701fa 0x1dc05d84f10a26 0x2a03bc7ef0936)))) (q (q (q (w 0x54c06f8acb00ba 0x3b431688f713ee 0x26b438380f70b5e 0x2fc433405d8936) (w 0x1763e6805c8177 0x54c37c8c5f144d 0x2b9436d89f70e6a 0x113c05d805d09e2)) (q (w 0x1dc413849b10c2 0x6943f780e100b6 0x7c043803b000e 0x160a02dc03b1b32) (w 0x166c4ea80230976 0x17607b81fb09d2 0x1940fa80570045 0x183c129402380ba))) (q (q (w 0x8a02bc7410a9e 0x1eea011c50b06a6 0x29e443382f90202 0x1741c287dd011a) (w 0x166c0fe8a5506a6 0x1afc36b850b0006 0x28d432988370046 0x201441381b3091e)) (q (w 0x1aa011c3830fde 0x366402ec49b0d06 0x8c247838300cb 0x8e1c187ef0c9a) (w 0x8e0118055109d 0xae05085050055 0x1cd202ac62d14cd 0x13042c58e07096e))))) (q (q (q (q (w 0x11c06c80590a82 0x286c07b80a109e2 0x142c028406b8936 0x8c52f848f0142) (w 0x14602382ac8047 0x58439a8bd714f5 0x213a03bca110b1e 0x10c011401d803a)) (q (w 0x5600a80ce8047 0xedc442802501cd 0x8c10c4025875e 0xffc21088f48047) (w 0x127410440438686 0x20c2d58286810f 0x1b72041c7f30532 0x1a6205dc7c11a52))) (q (q (w 0x39bc0b640238046 0x9fc05240cb808e 0x36613f8256814b 0xe5206fc27f0571) (w 0xa343ee40e184fe 0x27e04f87dc81c7 0x3322073c27f1285 0x9fc5c140ed84fe)) (q (w 0x3c613f85a081df 0xb72079c27f0acd 0x9fc30840f984fe 0x28e05187dc81f7) (w 0x442045c27f0115 0x2043ee410184fe 0x1600287dc8103 0x4162e58b3b0cd9)))) (q (q (q (w 0x15a083c503040d 0x11bc14040578c1a 0x29d40dc4109836e 0x42428f89b70312) (w 0x6dc690803e8213 0x2bb40828670807f 0x42e0118816820b 0x43e011801f0fa5)) (q (w 0x1392088c3ab0225 0x44657281111346 0x4441d483ff123d 0x21e28980868223) (w 0x8c00f8eb30fa5 0x2ec16f85ee8227 0x2ee32682f10f82 0x4561e0804d0151))) (q (q (w 0x176c46e8a4f0cc9 0x46666e869d0dee 0x31742a085db1ac5 0x46608c83491126) (w 0x2a405083ad06f9 0x47e011805a823b 0x882090c5130141 0x38c0058c0b093e)) (q (w 0x284051804d013e 0x2fc00380a90782 0x42c3298837060a 0x168c3268d550046) (w 0x3acc3e98eb90176 0x6940704007803a 0x27e1788023000e 0x8c070811d019d))))))))) (q (q (q (q (q (q (q (q (w 0x2ec2d1864d05e2 0x1f22051c0071d72 0x1f1c3e787d50232 0x19c0348002817f) (w 0x2fc3298021106e 0x2014011809f0146 0x3ae405d85a30c9a 0x219c003c01d000e)) (q (w 0x1dfc1fb8590813f 0x111c22d8e33120a 0x14278807900ee 0xf040508043009a) (w 0x8c02d81210152 0x373c08580070c9a 0x3ae41788653106e 0x3acc3e988051d66))) (q (q (w 0x1e8c02181ec800b 0x1f5402d81210152 0x194c41b800510d6 0x19340118dcf1d66) (w 0x213c0858eb9000e 0x13403c8760800b 0x2a41e087a70fb2 0x211203bc121023a)) (q (w 0x1e843e980430946 0x28e090811d0152 0x154438580d10e19 0xa401084b507b2) (w 0x1f4c22786db090a 0x28c08f882718f6 0x21cc389896111ba 0x2bfc37886f50dee)))) (q (q (q (w 0xa5c3298837013e 0x3ae400388050c9a 0x21846e780050216 0xc22002c01d109e) (w 0x142c06740078a16 0x44c05d85a30612 0x1d200ec0050c9a 0xbec17b833b119a)) (q (w 0x390c43382d11cd2 0x8c68981ef1826 0x166c759801d0216 0x17408180030a16) (w 0x194c41b88051b9e 0x27e089864d000a 0x128c60682f30efd 0x1bc44398e8d049a))) (q (q (w 0x27c3d0831100ea 0x174081886706a2 0x1432988371b9e 0x7475981130c9a) (w 0x3acc3e9810b100a 0x280406b8c52803b 0x31843168493099a 0xc2cb809f003a)) (q (w 0x20dc02e81030a16 0x44c75986531b9e 0x76002864d05e2 0x7401182f101c1) (w 0x15602a8d0480eb 0x219c4b981431089 0x2e242e086690c4e 0x21841ce86f512c2))))) (q (q (q (q (w 0x1dd460988170622 0x111c3d081e703c6 0xc5238eab0b36 0x20dc184805d0206) (w 0x194c6e78eb90042 0x1934011801d00ea 0x152002c005100a 0x54002401d8a3e)) (q (w 0x414572802c800b 0x3ec2f285010476 0x17142dc80f301da 0x8605e8136802b) (w 0x1600281b31009 0xb61d480c715bd 0x24c4c2874516a9 0x1d62ac8a3280ab))) (q (q (w 0x353c04fc0050fdd 0x2ee02381e08147 0x2f608b849d1401 0x142c055822b1cf9) (w 0x6ac45b8a708157 0x34648b878c817f 0x8c00f8e55013d 0x3861c8809e81af)) (q (w 0x2052071c6491005 0x442076c0230c92 0x11c00688ab120e 0x2ea079c09f01ae) (w 0x1d5459940bb801a 0x35c05d809e81f7 0x4166dc80bb8b46 0x213c3c2845b04e9)))) (q (q (q (w 0x1bc21f80d70046 0x2c13584f1012a 0x3ec489800f0596 0x346aa86dd0f82) (w 0x36e408285a301ae 0x28c0858297013e 0x1154478890a80df 0x58437888e908b2)) (q (w 0x2bfc1a884b50092 0x219c005870b108a 0x1a944cf8049909e 0x28c217829700de) (w 0x42c40280d7001a 0x218404f8db9020a 0x1cc0d0406f8fa6 0x162c1a480a50a82))) (q (q (w 0x1a14054800901ba 0x286c58a8c31014e 0x54c07b805104a2 0x237437881a90356) (w 0x181c36c88870d82 0xac278821500f2 0x2b9c41b80a117f2 0x35c0068c290c96)) (q (w 0x27c037810b0146 0xc3452e892c8057 0xebc02685b50b5e 0x187c00787c11922) (w 0x18e333806280a3 0x1ce5df8c4d00cd 0x2c16584a10c3d 0x272053c00d008e)))))) (q (q (q (q (q (w 0x28408a80f109e2 0x18c268409d8782 0x58404e883700e6 0x3442788450016) (w 0x1bc6aa8b770146 0x35c04f802b014e 0x21d405f4063900a 0xc3c19280791152)) (q (w 0x3c24c81f100a2 0xecc16588370c3e 0x28c05380630012 0x42c03780d7013e) (w 0x1eea004c8050056 0x19ec2a085590eb2 0xd4457f86f30ec6 0x1884313884f10ce))) (q (q (w 0x11c00582cb0942 0x28c14b80d7001a 0x34217804880a3 0x144051829701ae) (w 0x42c01588050012 0x2b44274049813e 0x1241d9883700c7 0x27c402800900a2)) (q (w 0x2184015810b00de 0x16bc3ed814c8013 0x84c367881b131a 0x1b7430f866705fe) (w 0xae6aa8b77014e 0x1eea004c0090fa5 0x35c0518d790c52 0x2ac45540498012)))) (q (q (q (w 0x14600480d701e6 0x144037c1031475 0x22aa028c00901ae 0x34023800b017a) (w 0x27600480d7013e 0x1bc43248aff10bd 0x3dc6fc40ad90e6 0x291c25e846b1402)) (q (w 0x230448687a91396 0x22ac06b80a30a16 0x2740768297015a 0x14400480a301c6) (w 0x2406b806f10c2 0x3c4ce8a4480a3 0x19d42d186dd0e76 0x2c2c0f8406f9aaa))) (q (q (w 0x3c03980e9131a 0x1bc081802b0bea 0x2ea039c0a7136a 0x15b4433409d80a2) (w 0x189c6098cdd0de6 0x342c4e585410122 0x8c28588b1008a 0x1cc35280a301ae)) (q (w 0x35c04f800900a2 0x116430810b013a 0x1884065862d1a15 0x27c16584a10eb2) (w 0x11c4e0800b01ae 0x35c00b809f001a 0x21140c180488123 0x35c08188370046))))) (q (q (q (q (w 0x2402880450122 0x219c57f86f110e6 0x14406b809f00e6 0x42c14b88050012) (w 0x263e988610146 0x24022c0231d99 0x27c0118227007e 0x263e9800901ae)) (q (w 0x30201fc03f0255 0x30a460d85b70606 0x12605885c50986 0x28e46a08d270d1d) (w 0x30a452682130bce 0x2c040248ad3018e 0x1262e2842f0022 0x35c6dc80b11475))) (q (q (w 0x26140a640518012 0x1b743aa8095125e 0x440538ad30b46 0x27c006842f0046) (w 0x152039c00901ae 0x13a202ac5a3012e 0x19b401e84930602 0xf65aa8ae50c5a)) (q (w 0x117c005822504c9 0x219c0858cad06a2 0x2014000899f007a 0x34011807300aa) (w 0x2405180d7013e 0x2c7c536403d80a2 0x18843168b55130a 0x2c04c82cb0942)))) (q (q (q (w 0x297202ac00d008e 0xac40d8ad30972 0x2c42e2842f0022 0x18c402402b80aa) (w 0x2c441b80550056 0x27c0118051007a 0xae3e980d70012 0x75c642807b132d)) (q (w 0x37a028c469085e 0x386430080558172 0x282c0248b511852 0x9b402885c5157e) (w 0x2e4073405188d2 0x2a544db8c2f009a 0x10bc008823d0156 0x2ec43dc404d88d2))) (q (q (w 0x217c285808900ae 0x201432488ab1086 0x144234800d009a 0x35c04f80090056) (w 0x3442026c0230146 0x30a470c860100aa 0x282c0248b511412 0x8c02685c5157e)) (q (w 0x11a406b80a3013e 0x402024c0090056 0x87c5bb80a51392 0x344405c8a2b0646) (w 0x26dc20e8a370426 0x1ac434486b5018e 0x5c0868a6d1416 0xf42e280b1157e))))))) (q (q (q (q (q (q (w 0x27c00680230092 0xac23480d70146 0x114004c7d30012 0x3401f810a801b) (w 0xe4406b80230012 0x172c0454009813e 0x8c01d8816801b 0x1f4c015c09f0012)) (q (w 0xfe0048826807b 0x264a01ec0e10079 0x1e0a022c19d1a92 0xd443dc887b04b2) (w 0xc09a404980ae 0x7c6ce404d9162 0x304c2b6401f8046 0x6a40b785410d76))) (q (q (w 0x207c5418627148e 0x354595842301d6 0x126c36f8071135a 0x205432788370a16) (w 0x1fe43e3880d1892 0x14600f80090046 0x200c3bc84530109 0x2440387c50ff6)) (q (w 0x193c59640558146 0x224c56188370692 0x240118d5500e2 0x15e00f80390ac2) (w 0x142c24d8423148d 0x1bc426c875280c7 0x193c1a88aff1796 0x1f2c02b885e80e7)))) (q (q (q (w 0x20943c1845300e6 0x18c41b8e250c9e 0xe43ba8c3300aa 0x14400f80230ac2) (w 0x24051809f1b72 0x21d43b84057807a 0x26b460980f719ba 0x24011850b00e2)) (q (w 0xd3c072883480c7 0x18c41b87b30c9e 0x17c35d4071803e 0x1ef47128c3f122e) (w 0x240118c7310c6 0x201402b8db90146 0x1c4259825e80bf 0x7c011805f00c6))) (q (q (w 0x28c04f8db900a2 0x1f4c4028057007a 0x1fe406187c680af 0x1dea02fc0090046) (w 0x20dc36b804d0106 0x17c324864f0d7e 0x8c40c880d102a 0x15c0518009007a)) (q (w 0xf941e5405f803e 0x2ccc33886951916 0x2340a8885f061e 0x222c14b850b0092) (w 0x22ac41588031086 0x28c00486491b1e 0x13441b4049807a 0x2440180550c9e))))) (q (q (q (q (w 0x17c00f8057007a 0x3fc04688d480ab 0xa5c066834f104a 0x389400087b30c9e) (w 0x2bc0268039106e 0x28c01e85870012 0x7c02f804900aa 0x303405b406380ae)) (q (w 0x2d442f40718012 0x1c40de888b0f06 0x142c00182c700ce 0x17c0248055007a) (w 0x8c3ba8057003e 0x2405180631866 0x1a2c1a4876a80e3 0x5846aa85750f06))) (q (q (w 0x20dc6ed80010c9e 0xd440204001803e 0x19c414885910d6 0x142c00182c700e2) (w 0x12402a8009007a 0x1dd402b801f00be 0x10601180a300c6 0x18c020800104bd)) (q (w 0xf4011804900aa 0x17c00f80570146 0xb1c61981bc8003 0x192414b8003009a) (w 0x1f443e487d50f96 0x15c00f805f0002 0xe440518009007a 0x135c5234001813e)))) (q (q (q (w 0xf406b80091382 0x1f4c69a8844803f 0x10666e86f110e6 0x7c01f88051ae6) (w 0xe40858c29001a 0x192c41b80a30002 0x24fa006c03d01ae 0x1cdc366815b076a)) (q (w 0x30d401980310b86 0x1aac3a380b3005e 0x20343bd8453140a 0x2401187f90f8e) (w 0x104c2cd401f906e 0x17ea017c50b06fe 0x1bc43a388a9138e 0x1e1450288268063))) (q (q (w 0x5a416380310fa6 0x30cc00f802f03fe 0xdc3d0800d0eea 0x8c32588370a16) (w 0x195c00085a70012 0xf4051809f01ae 0x1f4c0278826801b 0x291c14b84470062)) (q (w 0x17432a80030216 0x2400284cf0a16 0x35c32b80010b4e 0x7e006803d0146) (w 0x1f4c6a9808d01a1 0x1bc44398dd504aa 0x304c017c10b19ba 0x20dc00480230612)))))) (q (q (q (q (q (w 0x35c051800d003e 0x304a019c03d0002 0xde01183491126 0xcc28d89c1005e) (w 0x20dc00480390966 0xf406b80a3003e 0x1a8c413402f801a 0xc443987130fa6)) (q (w 0x8c3ba801f106e 0xbc08580091866 0x7fa018c0a301ae 0x165c2b089c10a42) (w 0x8c01884470b3e 0xf404f80d70002 0x1c641b04031805e 0x33046a9876f0506))) (q (q (w 0xd2444988668093 0x21cc378868515fe 0x30cc01f88050092 0x27043e980498012) (w 0x42c018851b0a3e 0x20dc011802f0eea 0x28c04f800d003e 0x72017c03d01ae)) (q (w 0xda00ec32503f2 0xc60118c131212 0x1bc4439804104a9 0x146c01f803119ba) (w 0x2401c801d0066 0xbc085801f106e 0x3401e80d7013e 0x55c132401d8146)))) (q (q (q (w 0x7401187d31826 0x406b800d0612 0xc601780a3007a 0xce29081ef1d5d) (w 0xa5c402863d017d 0x1f4c01bc0091866 0xc2443380310066 0xbc085801f106e)) (q (w 0x3401e80d7013e 0x6051801d0002 0x12401b890910cd 0x428d851f0fa6) (w 0xbc0858297003a 0x27c006801f106e 0x218406b803d0146 0x8c766800181c2))) (q (q (w 0x344c2638d04801b 0x2dcc0dc851f1586 0x35c0db8023001a 0x3600280010fde) (w 0x348c28f83250bf9 0x8c61d83fb0312 0x1fbc06b81b70012 0x38400680050002)) (q (w 0x15d42e787b68003 0x245238019140e 0x1dc2006c50b0002 0x3dc028830f0272) (w 0x304c4d687ef0ce2 0xf1c00680030c16 0x142c6dc80210496 0x408780050046))))) (q (q (q (q (w 0x387c01580090146 0x2043f7400d8fa6 0x6600085c5000a 0x1faa00ec029011d) (w 0x14011805b0076 0x16006810b0012 0x24fa00fc5c50a4d 0xc1c1d8806d1bde)) (q (w 0x13943bd81ff0016 0x21f4265831f0426 0x164c1cb844708f6 0x291c63b8d7f14a6) (w 0x4c2858ae91a22 0x27c00f85c50d6a 0x244068001000a 0x18cc087800d0046))) (q (q (w 0xd43be40298046 0x3dc1d88ced0356 0x323c1878a0109ca 0x35fc1cb844708f6) (w 0x24009850b148e 0x1404f801f0032 0xa4000810f001a 0x2404f801f0382)) (q (w 0x14000800d021e 0x185c705830c8027 0x84c3b482390096 0x2bac04f86891616) (w 0x274c62b810d0a16 0x1400986b105b6 0x3408785c50012 0x3b32002c7d30002)))) (q (q (q (w 0x8c0db82810452 0x38408780050002 0x1ac412587e68003 0xce4000400593a6) (w 0x3616480008013 0x2009c3630001 0x5c400040198c5e 0x8e1a38000803f)) (q (w 0x2014c3890001 0xe34000402b8e36 0xc61c08000805f 0x2019c33f0001) (w 0x1ccc000403586ce 0xe60bb8000806f 0x201dccbd0001 0x24134403d85da))) (q (q (w 0xfe1af80008013 0x2020c2cd0001 0x3d40004049952e 0x2600488368003) (w 0x2fe4598823f01f1 0x1360148dac8097 0x182009c0130bdd 0x7414882930136)) (q (w 0x3ba00ec6f10e56 0x31200ac02b002a 0xa040c4803f0252 0xc443f2403f809a) (w 0x746e5404f8f2e 0x354443985f304de 0x1faa00ec08d129e 0xa5c08c879d0ec2)))))))) (q (q (q (q (q (w 0x234026802110c2 0x355402240518056 0x21841a287ee808b 0xbf44a740558056) (w 0x15e0468ce712d6 0x134118828f0fde 0x209c02a8ebd0056 0x1566cc88171636)) (q (w 0x2c6c42e80510581 0x72028c055102e 0x1fbc0158e8d1302 0x205c58d8051104e) (w 0x1f4c02a87e700aa 0x142c1848814803b 0x1343f189330ca2 0x41c0934051803a))) (q (q (w 0xd24430802110ba 0x134015815f068a 0x1c45040218fde 0x13402880210582) (w 0x35f2003c01d0f42 0x36dc3c4835904b2 0xadc12c85de8043 0x218414780210462)) (q (w 0x194402b815f19da 0x3a341888647068a 0x863f7804d0056 0x11dc238849302b1) (w 0xc3be8a4718c2 0x13c746805d19da 0x843f282c11142 0x1343d08007102e)))) (q (q (q (w 0x4ec6cc801d0056 0x19a003c0290fa6 0x35541118adf136e 0xbc003401d809a) (w 0x2a40008530800f 0xa44994001809a 0xe422b800a8043 0x15043b280f10886)) (q (w 0x23742c7858b088e 0x8445489350dee 0xf0401588611386 0xa416c80a109e2) (w 0x24ca005c04d000e 0x3dc0d5887312a6 0x1a1c30a84ef0fa6 0x5744828079083a))) (q (q (w 0x2c4da812d1362 0x2841e0800105b2 0xac00380290096 0x2052000c04d10c2) (w 0x8601487e30ca2 0x15042a4804918a1 0xd2424688928073 0x9bc257803913be)) (q (w 0x13c42878021052e 0x203c007806f04d6 0x1c0148d550dba 0x168c35b88610056) (w 0x442e804d0002 0x2c475e40018052 0x3e00380010052 0x1b7439884dd0299))))) (w 0x261421780110236 0x10c04d0d6e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76473413496160159490310176),(1,995415378846400626),(2,9187564039926638362738),(3,13825999000),(4,214),(5,5030631862748202440140210222333984),(6,12148170866),(7,76473081454766832718381088),(8,626472924402976964624937893966),(9,139104932987061),(10,1121528813870399670),(11,1121523315909451977),(12,98415552807026),(13,626472622171585117411285262450),(14,139104932995297),(15,14698127515),(16,626472924403022005020265021598),(17,103366039781530),(18,968390482010407065),(19,126458535764150),(20,183),(21,46),(22,9335151512112833700045),(23,159),(24,193),(25,1548467),(26,16980091053),(27,120410617757835),(29,16980091048),(30,9187293785461324038258),(31,76473708689101335116840993),(32,124259243548786),(33,8523382168583600185458),(34,626472923775778646274369323122),(35,14698537099),(38,115),(41,8523409192380924551282),(43,23878683261842879380979743),(44,990912328974418034),(50,9187519003931035746418),(52,9335174024612539990130),(53,571994494771501847447356047391),(58,5050916748228279694503531184914461),(59,41875732759209444812566014132010541104),(62,874050957662197947152369704974),(67,1121516718168154259),(73,1121520566727778418),(80,127008090284239),(84,1121523315238363340),(88,1121528813870309583),(99,1085495068377948360),(100,8080367521303252688919),(103,1753143),(105,2821381867769768285201828621824797949308256370),(108,94569476735023),(109,75264635322574959376261330),(129,1121523315909517519),(132,9335174021312192692257),(134,9187564043225643221106),(138,1121523315238363278),(144,1121523315238363289),(146,43221496380180544797007894),(150,1040455223410811022),(153,10588994101595125514272),(157,105563317084191),(203,279794096136885655473190256654),(234,8855365002463449587776),(278,53497365846896096621805582),(280,9187564043225575850098),(292,8302003195060381950066),(312,9335174030110097776754),(320,105563720744993),(334,106690101873919229694304270),(336,542281209981927381693565763615),(347,126456052187152),(364,1116998272919207993),(388,9335174024612942643314),(540,23879015370789649801011222),(569,132505379938449),(589,120410953375858),(664,1139547608681250930),(746,75264155662188648540119154),(750,1017933926738837618),(777,9335174029560409325768),(778,134705409843314),(783,1139547609016713330),(795,8265136759850902552728),(801,2292152473388800892537029227970585),(817,986406529451376754),(826,1139542662221308018),(851,9187564043225643262066),(859,1139534964968824946),(867,124259646742642),(872,1040445877024596103),(878,1139547610090717298),(899,986407080079966322),(943,8523377664984039940300),(944,2398324453952106733582),(948,1121530463808970936),(954,1080969473349263407),(972,963870386419859479),(1011,15436791990),(1070,16644882614),(1097,1139547609687883890),(1107,990912328638808198),(1117,16644751542),(1154,1040449725382910154),(1164,117660630564928),(1165,117659959279646),(1174,1139547610493419634),(1188,9187464955233519591538),(1189,12987070831177367224352),(1190,138548934615101),(1191,19647110820264355939139598),(1194,14508844000472858901004302),(1218,132505379938511),(1222,1139547609687761010),(1228,1139547609419292786),(1243,136904298930380),(1249,1117015867454496920),(1275,120410617782426),(1277,123705595469969),(1298,19647073926784454924361742),(1307,1067469673812541582),(1315,1121520017039089872),(1321,1121530463808970968),(1332,1139544861982859464),(1359,118211594018951),(1385,119861331747017),(1398,136903761952921),(1421,1008911880251703329),(1490,136353335009462),(1499,9298167939323516395550),(1513,100065758928919),(1552,1040450824827379878),(1561,927828394320977935),(1572,7600923336362504347663),(1582,1139547610761625714),(1610,1085497267669303441),(1616,1008925627905581208),(1654,2398328957001978265617),(1701,1121528812259319953),(1706,139104933027954),(1741,1121530463137374361),(1848,86871082803233),(1870,1491065),(1886,2031798),(1891,1884342),(1894,123158188507169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x17740698a9f0031 0x8400d80470936 0x168c35b8041130a 0x1c0268001001e) (w 0x328431b86128003 0xcd411d89991842 0x4c0038029008a 0x65c3f8400f809a)) (q (w 0x1e432989191236 0x14c420e8349146e 0x5c18489b714d2 0x20dc6aa800f0cea) (w 0x13401480010f32 0x445d80070056 0xa400087e70052 0x3401e8022801f))) (q (q (w 0x11b419a803b0da2 0x33b432987771a96 0x11c13880d9102e 0x1c014802b106e) (w 0x1346aa8769061e 0x224c019861e801b 0x2b4c29180c70972 0x742e287d3001a)) (q (w 0xa400087990022 0x1c007804d085e 0x1f9c01480011176 0xfa000c0290002) (w 0x60008b1b0212 0x207c07e81330355 0x1e543f188131022 0xa744a5400d8f8e)))) (q (q (q (w 0x1d843ce879b001f 0x10c081802b00ee 0x45403c804d0152 0x1fda008c0a109e2) (w 0x443f487eb001e 0x10c08180290056 0x45403c804d0152 0x1f3a007c0a109e2)) (q (w 0x1e3c3e18bb70c86 0x13c40068297001e 0x284430804300f2 0xac08180a9022a) (w 0x402680070052 0x2c400440018012 0x3b1a000c0070002 0x214a000c0010052))) (q (q (w 0x22ec74e805300d6 0x4b2006c04d0052 0x21840058297024a 0xa440b800105b2) (w 0x1d82005c0070056 0x270c03c8c95051e 0x24143af8443083a 0x191c3d2878908da)) (q (w 0x8b464a400f8142 0x110c20e89c300f2 0x1ddc23689050ebe 0xb64676800b001e) (w 0x2840158ba5102e 0x400680291176 0x1f4c0148bd3000e 0x4ec014800110ba))))) (q (q (q (q (w 0x6018802f0fa6 0x1e4aa82f5129d 0x1a46aa802d15d9 0x2e2e28001009a) (w 0x7c02685d500b1 0x209c150802a801b 0x134090849b10c2 0x3e42780cf0002)) (q (w 0x219c3dd894d00e9 0x2e007884f0016 0x2e005800d019d 0x168c02680270db9) (w 0xdc20d8584801b 0x21c2ee8019114e 0x24c00089490936 0x342d187e7009a))) (q (q (w 0x10e4413400d8016 0x27dc1d883f7004a 0x144c24d87070cc6 0x168c049802b0002) (w 0x7c06487e7009a 0x205c005804d001a 0x36c067400b8fde 0x172c1d786c70976)) (q (w 0x31742138aed125a 0x366c109898d006a 0x13400080131aaa 0x203403e858c801b) (w 0x144c09081d51892 0x151c004802b0002 0x2c4098811103e 0xa5c02b88268017)))) (q (q (q (w 0xac000812110c2 0x2e006800b0012 0x13a461980f7000d 0x434147861508e6) (w 0x48411886a714a6 0x134000802b0a26 0x2c00a88170012 0x2894003400b9d8e)) (q (w 0x1f4c00587ee800f 0x2e76680291d7a 0x36005804d00c9 0x1340fc82490011) (w 0x1fba007c00b0002 0x143ba8007800e 0x4846198003148e 0x2c000804d0056))) (q (q (w 0x240068817001e 0xa5400340039d7a 0x3c40b82b700fe 0xe3e9802b0006) (w 0x400189fb0501 0xc40b8e710016 0x18802f0052 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h59 h95 h117
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4056,(R u1 Z12 1),(R u1 Z12 1)⟩,Z826,Z1882,(R (R Z2906 u119 119) u128 128)⟩,⟨Z309,Z1132,Z2060,Z3221⟩,⟨Z525,Z1370,Z2242,Z3635⟩,⟨Z670,(R u127 (R u95 Z1583 95) 127),Z2379,Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R u65 Z126 65),(R u65 Z126 65)⟩,Z953,(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125)⟩,⟨Z344,Z1210,Z2109,Z3339⟩,⟨Z560,Z1427,Z2269,Z3733⟩,⟨Z722,(R u95 Z1637 95),(R Z2487 u128 128),(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4124,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),(R u63 (R u59 Z3019 59) 63)⟩,⟨Z399,Z1233,(R u98 Z2154 98),Z3465⟩,⟨Z607,Z1479,Z2329,Z3816⟩,⟨Z782,Z1789,Z2647,Z3960⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4158 u53 53) u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),Z2041,(R u59 Z3081 59)⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),Z2205,Z3582⟩,⟨Z634,Z1532,Z2359,Z3873⟩,⟨Z805,(R u98 Z1826 98),(R (R Z2776 u50 50) u53 53),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4063,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z894 18),(R (R Z1901 u97 97) u117 117),(R Z2911 u128 128)⟩,⟨Z317,(R u95 Z1160 95),Z2064,(R (R Z3225 u125 125) u128 128)⟩,⟨Z541,(R u95 Z1379 95),Z2254,Z3644⟩,⟨Z701,(R u127 (R u95 Z1592 95) 127),(R (R Z2456 u47 47) u64 64),Z3916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4110,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z966 u81 81),(R u98 Z1949 98),(R Z2989 u50 50)⟩,⟨Z350,Z1218,(R Z2115 u97 97),Z3382⟩,⟨Z574,Z1433,Z2276,Z3756⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1735 98),(R u59 Z2602 59),Z3940⟩⟩,⟨⟨⟨Z194,Z4131,Z194,Z194⟩,(R u82 Z1011 82),Z2013,(R u63 (R u59 Z3029 59) 63)⟩,⟨Z403,Z1268,(R u98 Z2161 98),Z3491⟩,⟨Z613,Z1500,Z2333,Z3829⟩,⟨Z786,(R Z1794 u97 97),Z2680,Z3969⟩⟩,⟨⟨⟨Z275,Z4163,Z275,Z275⟩,(R u18 Z1095 18),Z2045,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),(R (R Z2219 u111 111) u123 123),Z3595⟩,⟨Z650,Z1536,Z2364,Z3878⟩,⟨Z813,(R u98 Z1836 98),Z2795,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4069,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z910 82),(R u34 Z1910 34),Z2922⟩,⟨Z328,Z1184,Z2091,Z3317⟩,⟨Z547,Z1400,Z2258,Z3670⟩,⟨Z714,(R u127 (R u95 Z1598 95) 127),Z2472,Z3923⟩⟩,⟨⟨⟨Z158,Z4114,Z158,Z158⟩,(R u18 Z974 18),Z1962,Z2997⟩,⟨Z377,Z1225,(R u34 Z2128 34),Z3399⟩,⟨Z594,Z1439,(R (R Z2300 u47 47) u61 61),Z3762⟩,⟨(R u95 Z756 95),Z1746,Z2624,Z3949⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4137,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1048 u17 17) u53 53),Z2020,(R u63 (R u59 Z3036 59) 63)⟩,⟨(R u1 Z417 1),(R Z1286 u81 81),(R u59 Z2173 59),Z3498⟩,⟨Z617,Z1504,Z2341,Z3848⟩,⟨Z790,(R u34 Z1801 34),Z2691,Z3975⟩⟩,⟨⟨Z287,(R u82 Z1113 82),Z2052,(R (R Z3122 u123 123) u128 128)⟩,⟨Z498,Z1341,Z2223,Z3614⟩,⟨Z654,Z1541,Z2369,Z3896⟩,⟨Z817,(R u98 Z1840 98),(R (R Z2804 u114 114) u117 117),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4075,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z941 u17 17),(R u98 Z1932 98),Z2948⟩,⟨Z335,Z1192,Z2100,Z3327⟩,⟨Z556,Z1411,Z2265,Z3688⟩,⟨Z718,(R (R Z1628 u31 31) u64 64),(R Z2483 u111 111),Z3929⟩⟩,⟨⟨⟨Z176,Z4120,Z176,Z176⟩,(R u82 Z997 82),(R (R Z1984 u47 47) u55 55),(R Z3012 u114 114)⟩,⟨Z387,Z1229,(R u98 Z2145 98),Z3460⟩,⟨Z600,Z1447,(R Z2324 u111 111),Z3794⟩,⟨Z778,Z1778,(R (R Z2642 u119 119) u123 123),Z3955⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4154,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1075 u81 81) u117 117),Z2028,(R u59 Z3074 59)⟩,⟨(R u65 Z437 65),(R u18 Z1302 18),(R u59 Z2190 59),Z3542⟩,⟨Z628,Z1516,Z2345,Z3857⟩,⟨Z794,(R u34 Z1813 34),(R Z2699 u114 114),Z3980⟩⟩,⟨⟨Z300,(R u82 Z1120 82),Z2056,(R (R Z3199 u61 61) u64 64)⟩,⟨Z513,(R u59 Z1356 59),Z2232,Z3619⟩,⟨Z664,Z1547,Z2375,Z3902⟩,⟨Z821,Z1854,(R (R Z2883 u55 55) u64 64),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4059,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z827,Z1887,(R (R Z2907 u119 119) u128 128)⟩,⟨Z310,(R (R Z1151 u31 31) u55 55),Z2061,Z3222⟩,⟨Z530,(R u95 Z1372 95),Z2250,Z3639⟩,⟨Z694,(R u127 (R u95 Z1586 95) 127),Z2380,Z3912⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4105,(R u65 Z127 65),(R u65 Z127 65)⟩,Z961,(R u98 Z1943 98),(R Z2962 u123 123)⟩,⟨Z345,Z1212,(R Z2111 u97 97),Z3341⟩,⟨Z562,Z1429,Z2271,Z3735⟩,⟨Z723,(R u95 Z1638 95),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3936⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4127,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1008 82),(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3023 59) 63)⟩,⟨Z400,Z1235,(R u98 Z2157 98),Z3467⟩,⟨Z608,(R u95 Z1484 95),Z2330,Z3817⟩,⟨Z783,Z1790,(R Z2671 u50 50),Z3964⟩⟩,⟨⟨⟨Z244,(R (R Z4159 u53 53) u117 117),Z244,Z244⟩,(R u18 Z1088 18),Z2042,Z3111⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),Z2211,Z3589⟩,⟨Z645,Z1533,Z2361,Z3874⟩,⟨Z807,(R u98 Z1827 98),(R (R Z2778 u50 50) u53 53),Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4064,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1903 u97 97) u117 117),Z2912⟩,⟨Z318,(R u95 Z1163 95),Z2070,(R (R Z3226 u125 125) u128 128)⟩,⟨Z542,(R u95 Z1384 95),Z2255,Z3653⟩,⟨Z703,(R u127 (R u95 Z1594 95) 127),(R (R Z2458 u47 47) u64 64),Z3917⟩⟩,⟨⟨⟨Z139,Z4111,Z139,Z139⟩,(R Z969 u81 81),(R u98 Z1950 98),Z2992⟩,⟨Z351,Z1222,(R Z2116 u97 97),Z3392⟩,⟨Z575,Z1436,Z2285,Z3758⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1736 98),(R u59 Z2603 59),Z3944⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4132,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1012 82),Z2014,(R u63 (R u59 Z3030 59) 63)⟩,⟨Z404,Z1277,(R u98 Z2163 98),Z3493⟩,⟨Z614,Z1501,Z2335,Z3830⟩,⟨Z787,(R Z1795 u97 97),Z2681,Z3970⟩⟩,⟨⟨⟨Z277,Z4164,Z277,Z277⟩,(R u82 Z1103 82),Z2046,(R (R Z3119 u123 123) u128 128)⟩,⟨Z486,(R u82 Z1331 82),(R Z2220 u123 123),Z3596⟩,⟨Z651,Z1538,Z2365,Z3879⟩,⟨Z814,(R u98 Z1837 98),(R (R Z2800 u114 114) u117 117),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4070,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1917 34),(R u59 Z2928 59)⟩,⟨Z330,Z1187,Z2093,Z3318⟩,⟨Z548,Z1401,Z2259,Z3680⟩,⟨Z715,(R u127 (R u95 Z1599 95) 127),Z2476,Z3924⟩⟩,⟨⟨⟨Z159,Z4115,Z159,Z159⟩,(R u18 Z981 18),(R (R Z1979 u47 47) u55 55),Z2998⟩,⟨Z378,Z1226,(R u34 Z2131 34),Z3427⟩,⟨Z595,Z1440,(R (R Z2302 u47 47) u61 61),Z3763⟩,⟨(R u95 Z762 95),Z1751,Z2630,Z3950⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4139,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1057,Z2021,(R u63 (R u59 Z3037 59) 63)⟩,⟨(R u1 Z421 1),(R Z1287 u81 81),(R u59 Z2178 59),Z3517⟩,⟨Z618,Z1510,Z2342,Z3849⟩,⟨Z791,(R u34 Z1802 34),Z2693,(R (R Z3976 u53 53) u117 117)⟩⟩,⟨⟨Z288,(R u82 Z1114 82),Z2053,Z3177⟩,⟨(R Z509 u66 66),(R u59 Z1345 59),Z2228,Z3615⟩,⟨Z657,Z1542,Z2370,Z3897⟩,⟨Z818,(R u98 Z1841 98),Z2859,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4076,(R u65 Z117 65),(R u65 Z117 65)⟩,Z950,(R u98 Z1936 98),Z2958⟩,⟨Z336,Z1197,Z2102,Z3328⟩,⟨Z557,Z1413,Z2266,Z3703⟩,⟨Z719,(R (R Z1629 u31 31) u64 64),(R (R Z2484 u111 111) u128 128),Z3930⟩⟩,⟨⟨⟨Z184,Z4121,Z184,Z184⟩,(R u82 Z998 82),Z1991,(R Z3015 u114 114)⟩,⟨Z391,Z1230,(R u98 Z2148 98),Z3462⟩,⟨Z601,(R (R Z1470 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3799⟩,⟨Z779,Z1779,(R Z2644 u123 123),(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4155,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1076,Z2031,(R u59 Z3075 59)⟩,⟨(R u65 Z440 65),(R u18 Z1303 18),(R Z2192 u47 47),Z3543⟩,⟨Z630,Z1525,Z2356,Z3861⟩,⟨Z795,(R u34 Z1814 34),Z2753,Z4019⟩⟩,⟨⟨Z302,(R u82 Z1121 82),Z2057,(R (R Z3200 u61 61) u64 64)⟩,⟨Z517,(R u59 Z1357 59),Z2236,Z3620⟩,⟨Z665,Z1548,Z2376,Z3903⟩,⟨Z822,(R (R Z1875 u33 33) u53 53),(R (R Z2884 u55 55) u64 64),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4060 u53 53) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z828,Z1893,(R (R Z2909 u119 119) u128 128)⟩,⟨Z314,(R (R Z1153 u31 31) u55 55),Z2062,Z3223⟩,⟨Z531,(R u95 Z1373 95),Z2252,Z3641⟩,⟨Z695,(R u127 (R u95 Z1588 95) 127),Z2381,(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4108,(R u65 Z128 65),(R u65 Z128 65)⟩,Z963,(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125)⟩,⟨Z347,Z1213,(R Z2112 u97 97),Z3351⟩,⟨Z564,Z1430,Z2273,Z3739⟩,⟨Z724,(R Z1658 u128 128),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3938⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4128 u53 53) u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3024 59) 63)⟩,⟨Z401,(R Z1259 u17 17),(R u98 Z2158 98),Z3488⟩,⟨Z611,(R u95 Z1485 95),Z2331,Z3823⟩,⟨Z784,Z1791,Z2678,Z3965⟩⟩,⟨⟨⟨Z262,(R (R Z4160 u53 53) u117 117),Z262,Z262⟩,(R u18 Z1093 18),Z2043,Z3112⟩,⟨(R u65 Z449 65),(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),Z3591⟩,⟨Z646,Z1534,Z2362,Z3875⟩,⟨Z810,(R u98 Z1828 98),Z2793,Z4038⟩⟩⟩,⟨⟨⟨⟨Z88,Z4067,Z88,Z88⟩,(R u82 Z906 82),(R (R Z1904 u97 97) u117 117),(R u59 Z2915 59)⟩,⟨Z320,(R u95 Z1172 95),Z2077,(R (R Z3227 u125 125) u128 128)⟩,⟨Z545,(R Z1391 u123 123),Z2256,Z3661⟩,⟨Z710,(R u127 (R u95 Z1595 95) 127),(R (R Z2459 u47 47) u64 64),Z3918⟩⟩,⟨⟨⟨Z141,Z4112,Z141,Z141⟩,(R u18 Z972 18),Z1955,Z2994⟩,⟨Z352,Z1223,Z2117,Z3395⟩,⟨Z592,Z1437,(R (R Z2297 u47 47) u61 61),Z3759⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1739 98),(R u59 Z2614 59),Z3945⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4135,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1023,Z2016,(R u63 (R u59 Z3031 59) 63)⟩,⟨Z405,Z1280,Z2166,Z3495⟩,⟨Z615,Z1502,Z2337,Z3831⟩,⟨Z788,(R Z1796 u97 97),Z2682,Z3971⟩⟩,⟨⟨⟨Z281,Z4165,Z281,Z281⟩,(R u82 Z1107 82),Z2047,(R (R Z3120 u123 123) u128 128)⟩,⟨Z491,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),Z3602⟩,⟨Z652,Z1539,Z2367,Z3881⟩,⟨Z815,(R u98 Z1838 98),(R (R Z2801 u114 114) u117 117),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4073,(R u1 Z102 1),(R u1 Z102 1)⟩,Z917,(R u34 Z1918 34),Z2946⟩,⟨Z331,Z1190,Z2094,Z3323⟩,⟨Z551,Z1404,Z2261,Z3684⟩,⟨Z716,(R u95 Z1600 95),Z2479,Z3925⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4118,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z985 18),(R (R Z1982 u47 47) u55 55),Z3003⟩,⟨Z384,Z1227,(R u34 Z2132 34),Z3451⟩,⟨Z597,Z1441,Z2309,Z3764⟩,⟨(R Z772 u111 111),(R Z1770 u33 33),Z2636,Z3951⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4140,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1071 u81 81) u117 117),Z2025,(R u59 Z3042 59)⟩,⟨(R u1 Z426 1),(R u18 Z1290 18),(R u59 Z2180 59),Z3536⟩,⟨Z621,Z1513,Z2343,Z3852⟩,⟨Z792,(R u34 Z1810 34),(R Z2696 u114 114),Z3977⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1115 82),Z2054,Z3197⟩,⟨(R Z510 u66 66),(R u59 Z1350 59),Z2229,Z3617⟩,⟨Z659,Z1545,Z2371,Z3900⟩,⟨Z819,Z1850,(R (R Z2880 u55 55) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4077,(R u65 Z118 65),(R u65 Z118 65)⟩,Z951,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125)⟩,⟨Z341,Z1200,Z2103,Z3335⟩,⟨Z558,Z1418,Z2267,Z3706⟩,⟨Z720,(R (R Z1630 u31 31) u64 64),(R (R Z2485 u111 111) u128 128),Z3931⟩⟩,⟨⟨⟨Z185,Z4122,Z185,Z185⟩,(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),(R Z3016 u114 114)⟩,⟨Z395,Z1231,(R u98 Z2151 98),Z3463⟩,⟨Z605,(R (R Z1471 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3800⟩,⟨Z780,Z1780,(R (R Z2645 u119 119) u123 123),Z3957⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4156,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1077 18),Z2039,(R u59 Z3079 59)⟩,⟨(R u65 Z441 65),(R u82 Z1316 82),Z2198,Z3553⟩,⟨Z632,Z1529,Z2357,Z3866⟩,⟨Z796,(R u34 Z1815 34),Z2767,(R (R Z4029 u53 53) u117 117)⟩⟩,⟨⟨Z307,Z1126,Z2058,(R (R Z3201 u61 61) u64 64)⟩,⟨Z518,(R u59 Z1361 59),Z2240,Z3632⟩,⟨Z667,Z1549,Z2377,Z3906⟩,⟨Z823,(R (R Z1877 u33 33) u53 53),Z2897,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z891 18),(R (R Z1899 u97 97) u117 117),(R (R Z2910 u119 119) u128 128)⟩,⟨Z315,(R (R Z1154 u31 31) u55 55),Z2063,(R (R Z3224 u125 125) u128 128)⟩,⟨Z536,Z1375,Z2253,Z3642⟩,⟨Z698,(R u127 (R u95 Z1589 95) 127),Z2435,Z3914⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4109 u53 53) u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z964 u81 81),(R u98 Z1948 98),Z2965⟩,⟨Z349,Z1215,(R Z2114 u97 97),Z3372⟩,⟨Z565,Z1432,Z2275,Z3741⟩,⟨(R (R Z747 u31 31) u47 47),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2594,Z3939⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4129,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1010 82),Z2011,(R u63 (R u59 Z3025 59) 63)⟩,⟨Z402,Z1265,(R u98 Z2160 98),Z3489⟩,⟨Z612,(R Z1498 u125 125),Z2332,Z3826⟩,⟨Z785,Z1792,Z2679,Z3966⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z4161 u53 53) u117 117),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1094 18),Z2044,Z3117⟩,⟨(R u65 Z450 65),(R u82 Z1328 82),(R Z2218 u111 111),Z3594⟩,⟨Z647,Z1535,Z2363,Z3877⟩,⟨Z812,(R u98 Z1829 98),Z2794,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4068,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z907 82),Z1905,(R u59 Z2916 59)⟩,⟨Z323,Z1182,(R Z2088 u33 33),(R Z3229 u128 128)⟩,⟨Z546,Z1394,Z2257,Z3663⟩,⟨Z713,(R u127 (R u95 Z1597 95) 127),(R (R Z2460 u47 47) u64 64),Z3919⟩⟩,⟨⟨⟨Z146,Z4113,Z146,Z146⟩,(R u18 Z973 18),Z1958,Z2995⟩,⟨Z353,Z1224,(R u34 Z2125 34),Z3397⟩,⟨Z593,Z1438,(R (R Z2299 u47 47) u61 61),Z3761⟩,⟨Z755,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2623,Z3946⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4136 u53 53) u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1025,Z2019,(R u63 (R u59 Z3035 59) 63)⟩,⟨(R u1 Z408 1),(R Z1282 u81 81),Z2170,Z3496⟩,⟨Z616,Z1503,Z2339,Z3832⟩,⟨Z789,Z1799,Z2690,Z3972⟩⟩,⟨⟨⟨Z282,Z4167,Z282,Z282⟩,(R u82 Z1109 82),Z2051,(R Z3121 u123 123)⟩,⟨Z497,Z1337,(R (R Z2222 u111 111) u123 123),Z3613⟩,⟨Z653,Z1540,Z2368,Z3895⟩,⟨Z816,(R u98 Z1839 98),(R (R Z2802 u114 114) u117 117),(R (R Z4045 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4074 u53 53) u117 117),(R u65 Z115 65),(R u65 Z115 65)⟩,Z935,(R u34 Z1922 34),Z2947⟩,⟨Z333,Z1191,Z2096,Z3324⟩,⟨Z554,Z1406,Z2262,Z3686⟩,⟨Z717,Z1606,(R (R Z2482 u111 111) u128 128),Z3928⟩⟩,⟨⟨⟨Z172,(R (R Z4119 u53 53) u117 117),Z172,Z172⟩,(R u18 Z986 18),(R (R Z1983 u47 47) u55 55),Z3004⟩,⟨Z385,Z1228,(R u34 Z2137 34),Z3452⟩,⟨Z599,Z1446,(R (R Z2323 u111 111) u125 125),Z3793⟩,⟨Z777,Z1777,(R (R Z2641 u119 119) u123 123),Z3952⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4153 u53 53) u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1072 u81 81) u117 117),Z2026,Z3071⟩,⟨(R u65 Z434 65),(R u18 Z1299 18),(R u59 Z2186 59),Z3540⟩,⟨Z622,Z1515,Z2344,Z3854⟩,⟨Z793,(R u34 Z1811 34),(R Z2697 u114 114),Z3979⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1119 82),Z2055,(R (R Z3198 u61 61) u64 64)⟩,⟨Z512,(R u59 Z1351 59),Z2230,Z3618⟩,⟨Z663,Z1546,Z2374,Z3901⟩,⟨Z820,Z1852,(R (R Z2881 u55 55) u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4078,(R u65 Z125 65),(R u65 Z125 65)⟩,Z952,(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125)⟩,⟨Z342,Z1202,Z2106,Z3337⟩,⟨Z559,Z1424,Z2268,Z3719⟩,⟨Z721,(R (R Z1631 u31 31) u64 64),(R (R Z2486 u111 111) u128 128),Z3934⟩⟩,⟨⟨⟨Z187,Z4123,Z187,Z187⟩,(R u82 Z1000 82),(R Z2006 u111 111),(R Z3017 u114 114)⟩,⟨Z398,Z1232,(R u98 Z2152 98),Z3464⟩,⟨Z606,(R u95 Z1474 95),(R (R Z2328 u111 111) u125 125),Z3813⟩,⟨Z781,Z1781,(R (R Z2646 u119 119) u123 123),Z3959⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4157,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),Z2040,(R u59 Z3080 59)⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),Z2200,Z3555⟩,⟨Z633,Z1530,Z2358,Z3868⟩,⟨Z797,Z1824,Z2768,Z4030⟩⟩,⟨⟨Z308,Z1129,Z2059,Z3220⟩,⟨Z519,(R u95 Z1368 95),Z2241,Z3633⟩,⟨Z668,Z1550,Z2378,Z3908⟩,⟨Z824,Z1880,Z2898,Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
