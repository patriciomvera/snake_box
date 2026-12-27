import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2733475 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15906218149) (lf 123709085524113) (lf 3309867)) (node (lf 17043571204103) (lf 12416622761) (lf 1876069) (lf 3383707)) (node (lf 10404369013426366930962) (lf 12953575583) (lf 16980484301) (lf 126454441230366)) (node (lf 29140078370853) (lf 12101532530700077006856) (lf 2056431) (lf 136352327729216))) (node (node (lf 1613957) (lf 8781505959783715618958) (lf 16846135515) (lf 3408193)) (node (lf 1466515) (lf 4228341787) (lf 1071984270166999238) (lf 15771762704)) (node (lf 10805829783) (lf 106115557171361) (lf 17248919785) (lf 13423108168)) (node (lf 1368103) (lf 1794253) (lf 141304224751809) (lf 16643981379))) (node (node (lf 22541666164743) (lf 11879686313) (lf 16980353229) (lf 3178833)) (node (lf 1482885) (lf 95507501207548606221221916) (lf 15638257893) (lf 126454038577176)) (node (lf 53328528777241) (lf 1859779) (lf 137454121795762) (lf 11274838056)) (node (lf 10920940892388331913224) (lf 14832738501) (lf 3350935) (lf 15772336214))) (node (node (lf 110511187370117) (lf 20669964324) (lf 1794207) (lf 3309933)) (node (lf 14429642899) (lf 7084401006900703232156) (lf 16712016041) (lf 125354795368476)) (node (lf 123708011454621) (lf 118211393167559) (lf 2056379) (lf 123157382692916)) (node (lf 1433773) (lf 53331750412361) (lf 3359007) (lf 136354877866086)))) (node (node (node (lf 1597573) (lf 8707709976289488437388) (lf 1761491) (lf 3326257)) (node (lf 113811198828687) (lf 12953526425) (lf 1603338648727093284) (lf 9663963152)) (node (lf 51131384569869) (lf 1564847) (lf 139104127590573) (lf 138549069316126)) (node (lf 55528088969221) (lf 936859236700815496) (lf 17249050873) (lf 14362001475))) (node (node (lf 9597689991) (lf 35737416605737) (lf 53332555816989) (lf 3547567)) (node (lf 12147990675) (lf 1548349) (lf 1071983720075411622) (lf 86871619387416)) (node (lf 18144022470681) (lf 7121298999747529801888) (lf 1153052362330144976) (lf 15301640227)) (node (lf 15503532199) (lf 1925327) (lf 17249018081) (lf 117661166649416))) (node (node (lf 22541666230281) (lf 12953460905) (lf 9298167940976811278492) (lf 3293533)) (node (lf 47830433718291) (lf 139101174472891) (lf 16712016103) (lf 138548666662936)) (node (lf 53328528744465) (lf 13758963909) (lf 2039929) (lf 123156577386536)) (node (lf 8560118009301034123428) (lf 15906480269) (lf 3383707) (lf 126458870415456))) (node (node (lf 110512261243017) (lf 846777897163571364) (lf 1695903) (lf 3252619)) (node (lf 7895918115861830975622) (lf 35738356244511) (lf 893035) (lf 136349911810076)) (node (lf 123708011454609) (lf 118210990497927) (lf 208915598770236) (lf 15772057652)) (node (lf 1532079) (lf 12396576851988690042896) (lf 3211559) (lf 16912449643)))) (node (node (node (lf 1335443) (lf 4228243495) (lf 14430134419) (lf 3506485)) (node (lf 44533509398537) (lf 16711622809) (lf 1062977070778040484) (lf 105562780467216)) (node (lf 10537361549) (lf 35738356260913) (lf 16040911055) (lf 12080930868)) (node (lf 95119098552453) (lf 1044949476249731208) (lf 2105593) (lf 15301640259))) (node (node (lf 10134610055) (lf 11215908654132681342992) (lf 15101305051) (lf 3424585)) (node (lf 12147990681) (lf 35738221977645) (lf 57731273498665) (lf 98966247473176)) (node (lf 18144022437905) (lf 9445602264933327044768) (lf 1153052362061512880) (lf 1335403)) (node (lf 15503515783) (lf 1679437) (lf 3162371) (lf 13422649416))) (node (node (lf 110510650499207) (lf 1482931) (lf 15101255887) (lf 3490145)) (node (lf 10256777031044682629126) (lf 106115557138589) (lf 136904835915945) (lf 92369446043676)) (node (lf 123705863954589) (lf 13490495621) (lf 140754200363192) (lf 15771959336)) (node (lf 8560118009301034107016) (lf 1712335) (lf 3424537) (lf 138553498501216))) (node (node (lf 7379454317793767399556) (lf 12416508055) (lf 1585320401323032608) (lf 3473785)) (node (lf 153933305790472) (lf 12953575611) (lf 2056427) (lf 98966650126366)) (node (lf 1335331) (lf 7896134315035445444742) (lf 1153060609606910172) (lf 13087801408)) (node (lf 3288703013) (lf 14027448465) (lf 3408169) (lf 3288703013)))) (node (node (node (lf 1122437) (lf 16040468655) (lf 188022327394326) (lf 3309885)) (node (lf 7674638256168252850312) (lf 136901614182553) (lf 1892455) (lf 117657408552976)) (node (lf 1302559) (lf 1441187619047604256) (lf 16040911023) (lf 1597475)) (node (lf 125906229436549) (lf 876623) (lf 2105537) (lf 876611))) (node (node (lf 13355901063) (lf 12953460911) (lf 16980386013) (lf 3162443)) (node (lf 1482905) (lf 68723839311917) (lf 66527500738633) (lf 109961363914776)) (node (lf 53328528793617) (lf 581699) (lf 2056371) (lf 16912449571)) (node (lf 57727649128457) (lf 14027432133) (lf 3252619) (lf 123159664394326))) (node (node (lf 84122371432581) (lf 1482805) (lf 15101190303) (lf 3506533)) (node (lf 10268893319) (lf 139101174472861) (lf 15638241449) (lf 13087506460)) (node (lf 106113677893785) (lf 1630279) (lf 2072827) (lf 12080144436)) (node (lf 483375) (lf 13893165199) (lf 3277083) (lf 136354743648356))) (node (node (lf 112711552868493) (lf 101167016493206) (lf 15101206689) (lf 3219847)) (node (lf 12416458905) (lf 12953575583) (lf 13429788191944845393964) (lf 109961766567966)) (node (lf 1368227) (lf 57729796874249) (lf 1153060608667254972) (lf 125357211287616)) (node (lf 11879686309) (lf 15101206733) (lf 3162411) (lf 11879686309))))) (node (node (node (node (lf 1106053) (lf 12684992653) (lf 14027399313) (lf 3326251)) (node (lf 87420906365063) (lf 12416622745) (lf 59930430971941) (lf 83572547584016)) (node (lf 102815008792731) (lf 12819325087) (lf 16980484269) (lf 10604077086)) (node (lf 55528357437477) (lf 114912455614601) (lf 2056383) (lf 138551351017536))) (node (node (lf 13221798021) (lf 1450033) (lf 2056411) (lf 3440961)) (node (lf 10537345171) (lf 12819341499) (lf 1071984270166999206) (lf 136349106503696)) (node (lf 10671546511) (lf 106115557105825) (lf 17248919761) (lf 14362001443)) (node (lf 10847144907794593103878) (lf 1925325) (lf 17249050849) (lf 16644595832))) (node (node (lf 40133852209159) (lf 106114751766673) (lf 14832738461) (lf 3211601)) (node (lf 810733705035399300) (lf 95509714816837451367415836) (lf 136904835916005) (lf 10201423896)) (node (lf 53328528777233) (lf 1613893) (lf 991335) (lf 13087604776)) (node (lf 92919941079177) (lf 15906480325) (lf 3416479) (lf 136353804124246))) (node (node (lf 110512261111941) (lf 169328817643556) (lf 1761487) (lf 3342701)) (node (lf 10671546503) (lf 9298023808194401632412) (lf 15638012073) (lf 126454307012636)) (node (lf 106113677861009) (lf 127007486189767) (lf 2072701) (lf 125356405981236)) (node (lf 1417379) (lf 53331750412305) (lf 3522847) (lf 138553901154406)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 1794259) (lf 3391797)) (node (lf 927837190414786694) (lf 16711688377) (lf 13134568226422339960868) (lf 10939924496)) (node (lf 10478020867438799962124) (lf 1564831) (lf 130307497500845) (lf 11274616867)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 2105597) (lf 14362894422))) (node (node (lf 10134560903) (lf 35737416605713) (lf 68725987057741) (lf 3178821)) (node (lf 1286291) (lf 35738222026805) (lf 1908841) (lf 10200834072)) (node (lf 18144022470673) (lf 9445602264933595545776) (lf 1153052362330144944) (lf 15302156388)) (node (lf 127004935774343) (lf 1794243) (lf 17249018049) (lf 123158724870216))) (node (node (lf 40133852274697) (lf 11879653521) (lf 15101288663) (lf 3318163)) (node (lf 17044108140551) (lf 139100906021045) (lf 15638257865) (lf 86871887822876)) (node (lf 53330676293657) (lf 125907840344261) (lf 25233924200) (lf 125355600674856)) (node (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 3277079) (lf 15033262176))) (node (node (lf 6198790635083801870468) (lf 12819308723) (lf 1008926177661403294) (lf 3408249)) (node (lf 1253401) (lf 35738356146207) (lf 1941739) (lf 138548935098396)) (node (lf 7084274890716363292816) (lf 127007083520135) (lf 208915598639164) (lf 136351522422836)) (node (lf 1925295) (lf 123709085573321) (lf 3227943) (lf 16913358972)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 1810643) (lf 3522869)) (node (lf 7674566190327676371080) (lf 106115288703145) (lf 1044961022799544484) (lf 9664225296)) (node (lf 10805813389) (lf 11806208975238779502624) (lf 16040911023) (lf 12885426211)) (node (lf 125906229469349) (lf 630851) (lf 17249018081) (lf 15302418532))) (node (node (lf 11208351879) (lf 106114751783081) (lf 16980353243) (lf 3457353)) (node (lf 1286297) (lf 35738221977629) (lf 66527500755017) (lf 105563317338136)) (node (lf 35736342749209) (lf 9445602263833815416992) (lf 1153051262549885104) (lf 1925283)) (node (lf 8486285992611741450374) (lf 6241787981) (lf 3187075) (lf 15772221512))) (node (node (lf 92919001325703) (lf 12550840499) (lf 1843415) (lf 3514795)) (node (lf 10268893331) (lf 139101174472885) (lf 128108608430249) (lf 98966515908636)) (node (lf 106113677910169) (lf 15369609413) (lf 17181909176) (lf 136350717116456)) (node (lf 385069) (lf 16040730831) (lf 3473689) (lf 126459138850916))) (node (node (lf 86321394720901) (lf 12819161239) (lf 193520556703776) (lf 3506553)) (node (lf 1261025489527685128) (lf 106115691405471) (lf 1941613) (lf 105563719991326)) (node (lf 303139) (lf 8486430125394151096454) (lf 1153060609606910140) (lf 109964048269376)) (node (lf 4094042157) (lf 123709085556937) (lf 3424553) (lf 4094042157)))) (node (node (node (lf 13221568645) (lf 11745419407) (lf 14430036119) (lf 3211583)) (node (lf 7674638256168252833928) (lf 9150449853405299277976) (lf 128108608643271) (lf 123154966773776)) (node (lf 10551681742394114621454) (lf 1441187618913386528) (lf 16040960233) (lf 1335363)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 17248821441) (lf 1925187))) (node (node (lf 13356032135) (lf 11879702673) (lf 15101304989) (lf 3244363)) (node (lf 12147990661) (lf 68723839311901) (lf 66527500738601) (lf 117657945423896)) (node (lf 53330676293663) (lf 1614019) (lf 1859795) (lf 16912769148)) (node (lf 10920940892388331929636) (lf 14832771277) (lf 3260675) (lf 125358687682646))) (node (node (lf 92918464454789) (lf 169328817643556) (lf 1843359) (lf 3539301)) (node (lf 118207768879239) (lf 139100905971885) (lf 136904835899593) (lf 109961632350236)) (node (lf 123705863938201) (lf 47834058006599) (lf 16980599003) (lf 13087703092)) (node (lf 876591) (lf 1958095) (lf 3440925) (lf 138553766936676))) (node (node (lf 112711552966797) (lf 104465954029718) (lf 1153045214430625952) (lf 3391869)) (node (lf 828750302635278472) (lf 1581247) (lf 16980484325) (lf 117658348077086)) (node (lf 1466531) (lf 12101532530700077023300) (lf 2105583) (lf 126456722931776)) (node (lf 12685025453) (lf 123709085556881) (lf 3195179) (lf 12685025453))))) (node (node (node (node (lf 1204357) (lf 15906349229) (lf 15101206673) (lf 3178801)) (node (lf 113810124972175) (lf 16711622837) (lf 1603340847951945796) (lf 85771570872336)) (node (lf 1286173) (lf 1564859) (lf 15906480301) (lf 15771877406)) (node (lf 29139809902597) (lf 128106595147913) (lf 1958079) (lf 13422362691))) (node (node (lf 1543577607) (lf 35737416622121) (lf 1810525) (lf 3506497)) (node (lf 12147957907) (lf 12685107379) (lf 1044962122311188646) (lf 138548129792016)) (node (lf 7010483411371519295630) (lf 141300197728433) (lf 17248886961) (lf 14362632278)) (node (lf 11745435815) (lf 1695939) (lf 17249050817) (lf 16912449603))) (node (node (lf 22541666164741) (lf 12953460909) (lf 16980353181) (lf 3260753)) (node (lf 1237015) (lf 106115557187765) (lf 128108608659657) (lf 15771828248)) (node (lf 53330676293661) (lf 55530236715013) (lf 991319) (lf 109962437656616)) (node (lf 101716168319113) (lf 13758931085) (lf 3514795) (lf 138552827412566))) (node (node (lf 110511187435657) (lf 12685090997) (lf 14430101663) (lf 3285391)) (node (lf 14429708439) (lf 9298010295745849426076) (lf 136904835670185) (lf 10469859356)) (node (lf 123705863905425) (lf 113812943986823) (lf 68726792364093) (lf 126455917625396)) (node (lf 1532077) (lf 53331750395977) (lf 3227941) (lf 16643981419)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 1728659) (lf 3424565)) (node (lf 927837191354310790) (lf 12416524441) (lf 130307497435301) (lf 92368640737296)) (node (lf 10478164982626875817996) (lf 12819226783) (lf 9298226494919463764140) (lf 11275624488)) (node (lf 88253503491431971867082756) (lf 1044945627757707400) (lf 17249050849) (lf 15033172035))) (node (node (lf 11208302727) (lf 35737416572945) (lf 68725987057693) (lf 3195205)) (node (lf 1482899) (lf 68723839311931) (lf 66527500755045) (lf 10939990040)) (node (lf 35736342749213) (lf 9445602264933595545760) (lf 1071986469257216176) (lf 15435874339)) (node (lf 11745419399) (lf 1925339) (lf 141303956119745) (lf 125357748158536))) (node (node (lf 40134926016521) (lf 12953460881) (lf 1843419) (lf 3408225)) (node (lf 47830836387863) (lf 139100906021021) (lf 15638257833) (lf 10469269532)) (node (lf 88521357631633) (lf 112713432342661) (lf 141303956185273) (lf 126455112319016)) (node (lf 8560118005452542083208) (lf 5436465167) (lf 3375385) (lf 15772418144))) (node (node (lf 7379454317793297612932) (lf 12819308711) (lf 1843297) (lf 3424633)) (node (lf 1261025489527685128) (lf 1432179870104240174) (lf 1958123) (lf 10940039198)) (node (lf 8264866511433774596240) (lf 127008023109831) (lf 1711436585126035516) (lf 138550545711156)) (node (lf 1532067) (lf 14027448521) (lf 3260711) (lf 138555109113976)))) (node (node (node (lf 873787397950718084) (lf 12819243183) (lf 14765670596) (lf 3244349)) (node (lf 7674638247921714299016) (lf 136902151184565) (lf 1062975421309026468) (lf 13087408144)) (node (lf 12684894365) (lf 1441187619047702576) (lf 1958095) (lf 12886237248)) (node (lf 125905424130181) (lf 745549) (lf 17249018049) (lf 15435874371))) (node (node (lf 13355835527) (lf 11879702697) (lf 14832853149) (lf 3490121)) (node (lf 12147957893) (lf 68723839311925) (lf 66527500754985) (lf 10201096216)) (node (lf 53328528793625) (lf 1597507) (lf 2056419) (lf 16643981347)) (node (lf 1384489) (lf 6241755205) (lf 3195139) (lf 136352864600136))) (node (node (lf 110511187370119) (lf 1532083) (lf 15101255839) (lf 3539297)) (node (lf 118207768879251) (lf 106115557073053) (lf 16712016101) (lf 105563585773596)) (node (lf 123708011454623) (lf 15369543813) (lf 16712007864) (lf 138549740404776)) (node (lf 483373) (lf 1695943) (lf 3490073) (lf 15301697636))) (node (node (lf 112709673787525) (lf 104465954128038) (lf 1585320401323032608) (lf 3539321)) (node (lf 153933775577096) (lf 12953575611) (lf 68726792429613) (lf 10603749406)) (node (lf 319523) (lf 8486466157489704943750) (lf 1153060609606779068) (lf 117660629778496)) (node (lf 7315267629) (lf 14027432137) (lf 3457321) (lf 7315267629)))) (node (node (node (lf 11074117765) (lf 16040452263) (lf 118211594469526) (lf 3277119)) (node (lf 1812127763) (lf 4228358203) (lf 131407277777063) (lf 125353990062096)) (node (lf 10551816850933027127310) (lf 106115691421873) (lf 17248936173) (lf 1597603)) (node (lf 8412490009117514285188) (lf 1695949) (lf 17249050873) (lf 1597547))) (node (node (lf 7305658333200028598407) (lf 106114751766697) (lf 123709890863261) (lf 3293515)) (node (lf 1286277) (lf 68723570810925) (lf 57731139051561) (lf 123155503644696)) (node (lf 18143888220177) (lf 1630403) (lf 1859763) (lf 98967321215016)) (node (lf 10920940888539839889416) (lf 15906513101) (lf 3293443) (lf 126458199326806))) (node (node (lf 110510650499205) (lf 169328817643556) (lf 1794263) (lf 3178861)) (node (lf 14429659287) (lf 139100905971869) (lf 128108474212521) (lf 117658213859356)) (node (lf 106113677893777) (lf 56630687899719) (lf 16980598971) (lf 109963242962996)) (node (lf 876603) (lf 1695887) (lf 3490077) (lf 15435915366))) (node (node (lf 774704907479523460) (lf 104465551376534) (lf 15504023779) (lf 3416479)) (node (lf 32437673631771) (lf 106115691307167) (lf 15906676941) (lf 123155906297886)) (node (lf 1859747) (lf 12101532526851584983048) (lf 17248936127) (lf 12885778496)) (node (lf 15906250925) (lf 14027432081) (lf 3244331) (lf 15906250925))))) (node (node (node (node (lf 1335429) (lf 15906218125) (lf 8265082710607389065360) (lf 3211569)) (node (lf 96217938911367) (lf 12953526441) (lf 1603340847951945764) (lf 86871082516496)) (node (lf 51131384569883) (lf 12819226783) (lf 139104127590605) (lf 136350046027806)) (node (lf 55528894308389) (lf 1044949476249747652) (lf 140754267521214) (lf 13423370312))) (node (node (lf 2617434119) (lf 35737416622097) (lf 68725987057755) (lf 3522881)) (node (lf 1253523) (lf 9224227824150620029082) (lf 1071984270166769830) (lf 85772107743256)) (node (lf 1318945) (lf 141300197630113) (lf 15638077617) (lf 15033720928)) (node (lf 11342766215) (lf 1794255) (lf 141304224555201) (lf 16913031292))) (node (node (lf 40133852209157) (lf 11879686289) (lf 139103053652125) (lf 3359063)) (node (lf 17044108140563) (lf 106115557187741) (lf 128108608659625) (lf 136349643374616)) (node (lf 35736342700049) (lf 11953832472922519257092) (lf 843863) (lf 117659019165736)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 3547567) (lf 125359358771296))) (node (node (lf 110512261177481) (lf 12416622757) (lf 1761439) (lf 3482023)) (node (lf 14429642887) (lf 1564735) (lf 9150634525732254580904) (lf 15771861020)) (node (lf 123708011454617) (lf 127008023060679) (lf 208915598770268) (lf 12080472116)) (node (lf 1925293) (lf 53331750363153) (lf 3162407) (lf 16644923512)))) (node (node (node (lf 1597575) (lf 3288719375) (lf 14698602707) (lf 3473717)) (node (lf 44532435656713) (lf 16711622825) (lf 1062977070778040516) (lf 98965710602256)) (node (lf 10478164998020239958042) (lf 1581121) (lf 1958119) (lf 12080021539)) (node (lf 99517413531813) (lf 1044949476249747592) (lf 17249050817) (lf 15033983072))) (node (node (lf 13355786375) (lf 11215841098488869093392) (lf 12839492372788972978204) (lf 3342661)) (node (lf 10537345157) (lf 68723570860085) (lf 57731273498697) (lf 92369177608216)) (node (lf 53328528793629) (lf 9445602264933595480224) (lf 1153052362329948336) (lf 15436374118)) (node (lf 15503581351) (lf 1053962173398220994) (lf 17248821441) (lf 126457259802696))) (node (node (lf 40134926082057) (lf 7084346957107568115856) (lf 15101288607) (lf 3440993)) (node (lf 47830433718279) (lf 106115557138605) (lf 136904835915977) (lf 10940022812)) (node (lf 106113677910173) (lf 15369576645) (lf 17181909224) (lf 11275165736)) (node (lf 8560118009301034123400) (lf 14027448519) (lf 3408153) (lf 136354475212896))) (node (node (lf 7379454317793767399558) (lf 12819308695) (lf 193520556802080) (lf 3449251)) (node (lf 153933775577110) (lf 1432179320012783646) (lf 1925347) (lf 92369580261406)) (node (lf 8265006124671624773776) (lf 127008023044231) (lf 1711436585126035516) (lf 12885450816)) (node (lf 1053944579064430754) (lf 15101206735) (lf 3326247) (lf 1053944579064430754)))) (node (node (node (lf 4630814725) (lf 11879702671) (lf 1761367) (lf 3277117)) (node (lf 7674638256168252850316) (lf 136902151184553) (lf 1062977070777794724) (lf 109960827043856)) (node (lf 12684861581) (lf 1441187619047702560) (lf 1958063) (lf 548899)) (node (lf 125906229502117) (lf 745551) (lf 2105569) (lf 15436636262))) (node (node (lf 11208417415) (lf 106114751783057) (lf 15101305037) (lf 3539273)) (node (lf 1253509) (lf 35738221912093) (lf 57731273269289) (lf 13087473688)) (node (lf 35736342749201) (lf 565315) (lf 2056403) (lf 16644333688)) (node (lf 26940786647049) (lf 7315628109) (lf 3227907) (lf 138551887888456))) (node (node (lf 110512261111943) (lf 1466515) (lf 1843407) (lf 3391845)) (node (lf 10671562903) (lf 139101174472877) (lf 15638241481) (lf 10469531676)) (node (lf 88521223381137) (lf 8412634141899923931268) (lf 140754200363192) (lf 105565196386356)) (node (lf 876589) (lf 16040714439) (lf 3522841) (lf 15772450916))) (node (node (lf 112710479126669) (lf 104465954128022) (lf 15101304993) (lf 3187075)) (node (lf 10805780631) (lf 12953575599) (lf 13429720636300764741676) (lf 13087522846)) (node (lf 1351843) (lf 1646665) (lf 1139548160517701820) (lf 123158187999296)) (node (lf 7315365933) (lf 114912724066449) (lf 3522857) (lf 7315365933)))) (node (node (node (lf 1351813) (lf 16040452239) (lf 1810651) (lf 3350935)) (node (lf 1237139) (lf 4094124059) (lf 128108608413863) (lf 126453501706256)) (node (lf 10551816850933027094542) (lf 106115691421857) (lf 16040960209) (lf 13422362659)) (node (lf 8412526037914533249156) (lf 1679555) (lf 141304224751841) (lf 1925315))) (node (node (lf 1122313) (lf 97318390276241) (lf 139103322218653) (lf 3342667)) (node (lf 1482909) (lf 68723570810909) (lf 66527500509225) (lf 125354526933016)) (node (lf 35736342732825) (lf 1728707) (lf 1728691) (lf 105564391079976)) (node (lf 10920940892388331929608) (lf 14027432077) (lf 3326211) (lf 14362173526))) (node (node (lf 92919001325701) (lf 20670021685) (lf 14698602655) (lf 3195245)) (node (lf 10671546515) (lf 139100905906333) (lf 16712016073) (lf 123155772080156)) (node (lf 123705863938193) (lf 47833655336967) (lf 2056411) (lf 117659824472116)) (node (lf 10994736881380318609442) (lf 1712209) (lf 3522845) (lf 15772467302))) (node (node (lf 1171471) (lf 12953526453) (lf 8634112179769926238370) (lf 3441021)) (node (lf 50029859676187) (lf 12953575599) (lf 15906676909) (lf 125354929586206)) (node (lf 1351717) (lf 12101532530700077023240) (lf 2105535) (lf 15772155968)) (node (lf 11611185293) (lf 15101206729) (lf 3260715) (lf 11611185293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fbe2e8866f0c9d 0x94413b47f188de 0xbd417f81ee8fe7 0x166e2cd847a85eb) (w 0x106232bc67d0cad 0x3cc2e685c90c8e 0x191e34086468b93 0x19343fac67d0cf5)) (q (w 0x1fe629e84a28fef 0x105427d802106ad 0x1fee205855b0ae2 0x17b23fec5590ae1) (w 0x16243fe45ed8cca 0x16842cf87768fff 0x1f442d687829003 0xbf40f748019002))) (q (q (w 0x163c2ba42f385e6 0x5543c042fd8ab2 0x176a401c7cf0e0e 0x18822edc60d0cde) (w 0x16243c148058cfa 0x15642ba48078b2a 0x202e16982fc9013 0x1832406c5890a9d)) (q (w 0x119c378460d8cde 0x1e02408c75f101f 0x201e40387ed0b1e 0xbec409c50f0b0d) (w 0x205638087090ab2 0x123a40bc30b04ed 0x1374247481989f6 0xa24146873e9037)))) (q (q (q (w 0x1abc14386b2903b 0x6a4252481d903a 0x19463298650903f 0x201430548218c4a) (w 0x96e12d83131047 0x1052189c3670839 0x15642b948258692 0x20a62c68808904f)) (q (w 0x155a415c4ad0f8d 0x2e4369455789be 0x20be11e81ee905b 0x1552418c3ff08f5) (w 0x17142ee44e589ca 0x1804325863c8b8b 0x9e22eec1df0736 0x9241954833834e))) (q (q (w 0x20de1b48014906b 0xcc241cc2d30ae9 0x15d20a9c1530602 0x43408584250552) (w 0x77c2e086028217 0xbe40d3827a821b 0x20ee16e85748c07 0x20b241ec55d03dd)) (q (w 0x7e40f7482d8166 0x210633e860a907f 0x1e8e39b87a30029 0x15e2421c28d0e9d) (w 0x1842422c4470a02 0xda420e48478ca6 0x11142ac883a9093 0x212e12b80149077))))) (q (q (q (q (w 0xc6a426c30503dd 0xcf441b484f9046 0x2146337866c906f 0x14fc13c48538c46) (w 0x180630081de90ab 0x215e3a482990f9d 0x6a41b5884b04f1 0x1bb437b80149097)) (q (w 0x5e40bd82788ddb 0x1836306867e8def 0xafc2b5885984be 0x19bc33f485b885a) (w 0x98c306856a90bb 0x213e427826290bf 0x19ea430c42d0ad5 0x201618b867b900a))) (q (q (w 0x218e2f9866f0c45 0xe42432c34f0925 0x217a433c34907ea 0x1aa2434c2bf085a) (w 0x16442a7486b8276 0x18c224fc49f10db 0xdfc318c64f0cde 0x134341486f88e6)) (q (w 0x21ce16d81ee90e3 0x21ca2f9c66f0be5 0x13cc2b442cb8596 0x1fde3fb856a90e7) (w 0x7ba43ac507091d 0x1222166c2cd05be 0x17042df4877830e 0x170612a85408b7f)))) (q (q (q (w 0xcb243cc25503dd 0x208418b487b85e2 0x20142b5482188de 0x97c4118316900b) (w 0xf3c28283ae90fb 0x21fe19e85310a56 0x14a23fbc7f708dd 0x1434440c53103fa)) (q (w 0x15840f748838a52 0x19ee33d8568910b 0x18d2443c0cd0b91 0x171c2eb46358ca6) (w 0xbca444c0f50baf 0x53c199833105aa 0x16e42db80009117 0x16e62e780f48b6f))) (q (q (w 0x1432446c7f101e9 0x223e2958531077a 0x224602784bd06f9 0x9da449c0c501dd) (w 0x22560bc81af10f2 0x17da44bc25104d1 0x171c30945f78b8e 0x22660cb88968b8f)) (q (w 0x77a318c63108e9 0x13c1be45fd8bfa 0x18ee31d839a9137 0x173a44ec2c503dd) (w 0x18ca33ec60b0cfa 0xa1444b46338cce 0x13c025868c913f 0x3d43f784749143)))))) (q (q (q (q (q (w 0x229614287f29147 0x229e0a581410da9 0x16c62d985b10001 0x174c2d9c6670be9) (w 0x199e0a0846e8beb 0x1062454c2fb0b0d 0x13c444248ab818a 0x22b609a8886910b)) (q (w 0x188c2e8c66f0ba1 0x161a457c0ef0cdf 0xa2c3ba48b18ab2 0x22d633e82609167) (w 0x182c12f48b781ea 0x182e32685c38b86 0x6f245cc3550925 0x21f245dc187097a))) (q (q (w 0x211c12f487d85ce 0x22f607788478baa 0x195245fc85b0db9 0x13c44648c19112) (w 0x2316308825e9187 0x155202cc0590125 0x4bc3fb48c78522 0x1cc02c48c9857e)) (q (w 0x22e10d808a80b3 0x2272465c22d0635 0xa142a8489d859e 0x22be457831a919b) (w 0x184e314861304c1 0x233e29883bd0a55 0x3d2468c21b0119 0x3407448d38bea)))) (q (q (q (w 0x90c17a48d58022 0x9a246bc32d0666 0x7f42b9853903f2 0x1006200838891b3) (w 0x3f607e80ff0bb9 0x227a07fc51903dd 0x104420e48db803e 0x102420e48dd81c2)) (q (w 0x238607087a291bf 0x12434b48e3806e 0x1fac44e48e5809e 0xb540f748e785a6) (w 0x205c37948e9858e 0x18b633c862c91d7 0x23ae06280cd11d5 0x794129819d04d1))) (q (q (w 0xe401d827883cb 0x27c00f87a291db 0x11f425148ef912e 0xccc17b88e891e3) (w 0x23a443d48f38662 0x23cc122823903de 0x23d61f9847a90f7 0x196247bc4df0f65)) (q (w 0x91417946598ca6 0x1bda47cc32d0666 0x127413a48fb81ba 0x9e224ec2fb0b0e) (w 0x3ea47ec1a1018a 0x130c2aa48ff8032 0xbdc12281ee9203 0x240e196833305e2))))) (q (q (q (q (w 0x19b2482c1af04e9 0x40c153466d90ba 0x241e21c857890bb 0x1eba484c2fb04e9) (w 0x15ca485c4bf096a 0x15cc3f5490d89f6 0x20fe10a883e921f 0x244625485350b0d)) (q (w 0x22722dfc5bf0001 0x6c413c49138472 0xcc417b889c922b 0x20c04c49178666) (w 0x145c28781b29233 0x213248dc58704ea 0x7a4171484d8612 0x161c10e827485c7))) (q (q (w 0x189a48ec5590612 0xbec3f946278c52 0x94448e82ca923f 0x24864428586923b) (w 0x9d232cc6590ba9 0xb240f74923806e 0x7a4172492585ae 0x86445842e583c2)) (q (w 0x14e42c34219924a 0x24a623e84a0924f 0xc622f1c6290bc5 0xaec371492b90a6) (w 0x35c40b492d8fc6 0x244c48140d784a2 0xcc4684903922e 0xce019808a91a3)))) (q (q (q (w 0xdca045c33d06e9 0xd0423f4373867a 0xdc619e837086eb 0x6ca1abc33b06ad) (w 0x13ac28641b382f2 0x6760bb819c88ff 0x67a0cdc1770335 0x9fc48f419f82ee)) (q (w 0x35e14180d68a1b 0x13e241fc177107d 0x13a427b44f989d2 0x68e0ba81a289ef) (w 0xd1a0c6c1730319 0x38c3014347866e 0x1660ab80588c07 0x21fa0abc2db11b1))) (q (q (w 0x7b40f2487f83ce 0x7b61d587fa83cb 0x23223fdc33d1095 0xc9410c484b885a) (w 0xc962de80008433 0x22dac5b50001 0x17e40ef40018b76 0x16f62fd81de8b77)) (q (w 0xe6a0efc5ff03bd 0x18f41cd45f98c72 0xe6e31f839a8bf7 0x17522f0c6810bc1) (w 0x18a42ef45d58ca6 0x179e33b85e68bbf 0x17e22ddc6770b75 0x19e432f45f98cee))))))) (q (q (q (q (q (q (w 0x16d633c85b48bff 0x17922dec6790b79 0x19a42f545e58cd2 0x18a633286448bd7) (w 0x77a000c6650001 0x192c32441df8cca 0xc9632583248c73 0x17ba2fdc64b0bf5)) (q (w 0x187c30445ef8c3e 0x187e3cf80148c13 0x521d2c3a50029 0xcec00a433f867e) (w 0x18f638c80148677 0x5231fc79d0029 0xcf400a4335866a 0xd061a08014867b))) (q (q (w 0x521cfc39f0029 0x1d0c00a43ab8756 0x19263c980148c8b 0x52325c7870029) (w 0x1e9c00a46538ee2 0x19963c580148cbf 0x52334c7970029 0x1e3c00a46778d6e)) (q (w 0x1a063ad80148cf3 0x5234ac6950029 0x4c1d740158db2 0x1ade38e83ae8027) (w 0xeba004c009075d 0x1ccc35b400f801e 0x187e399861e875f 0x18f21bac17d06e9)))) (q (q (q (w 0x1cc431f417182e2 0xcd638d83348c7b 0x180a1a0c17d0681 0x1c343224603850e) (w 0x191639586488c7f 0x194a324c7210c95 0x1cec32f464b8e2a 0x197e39286648ca7)) (q (w 0x19da332c72f0cd1 0x1c9c33c46698d5a 0x19e638886808cef 0x52340c68b0d29) (w 0x225413d40158d9e 0x7b61d081ec8d17 0x98210cc31d0431 0x61c12e431d830e))) (q (q (w 0xacc15a86ea8d2b 0x12fc25d87ac8d6f 0x1c6642086948db3 0x2400780130f45) (w 0x195c243471d8fce 0x36406987a28e87 0x13f41fc85288eb7 0x1e1e10285748ee3)) (q (w 0xc5a3c5c84d04ed 0x143c295478f90a6 0x12e437c4793899a 0x12e43b147978dfe) (w 0x12e43db479d8eba 0x13343fc479f8fb6 0x6a425147a78a1e 0x11f4464c50f112b))))) (q (q (q (q (w 0x11142bc48d989b2 0x245e17f83309227 0x245a10cc9250432 0x247e46b8925046e) (w 0x9a210cc2190659 0x794129892f803e 0x55c10a81ef03cb 0x20f20abc333065a)) (q (w 0x20f62bc857503fa 0x6720abc2d302ad 0x14e4134801f0402 0x6ea498c5790aea) (w 0x225c13a817f0342 0x8dc0f7493384a2 0x94c42e42438486 0x90e19782430aba))) (q (q (w 0x6ea129c42508dd 0x172a42ec17502e6 0x24ca068c0d10002 0xbe413b45cb84fe) (w 0x24ce128827f01ca 0x152c338c5b30ce1 0xca417c86fa926b 0x3ba49bc127026a)) (q (w 0x3ba47ec1bb11fa 0x117438e4939818e 0x24f645883db1277 0x1b8249fc5d101e9) (w 0x2fc3654941817e 0x251605f86dc9287 0x4d44a3c4671285 0x2b419d49498282)))) (q (q (q (w 0x6241a3494b86d2 0x23f24a6c485090e 0x94413f889702fe 0x253e060864a91fb) (w 0x19d42fb85d711f9 0x2fc37448fd8a96 0x15d24a9c14112a3 0x209c49e8955878e)) (q (w 0x10cc38e493d8ab2 0x15644138575078e 0x255e2208824878f 0x2400780130c95) (w 0x1cc02e809a92b3 0x2466028891880e7 0x229a4adc27f04ed 0x9fc49b495d9266))) (q (q (w 0x10406580f2926f 0x5cc243872892bf 0x258e07286f292c3 0x1b8a4b2c04f01e9) (w 0x1b2a4b3c6db06ce 0x25760a0813512ba 0x25a627485690fd1 0x1b924b5c5430fc5)) (q (w 0x2fc36a496d817e 0x2506216894092df 0x7042458045068d 0x2516216894492e3) (w 0x25ce03989190f45 0x23824bac42d12a1 0x9c0de48e181ce 0x17dc2eb804101e6)))))) (q (q (q (q (q (w 0x13e42ff8606804f 0x16ec30246078462 0x19024bcc23112ef 0x13e2320c3e90bf2) (w 0x874165497b83ea 0x194a4bec17909da 0xe6a4bfc0e701c2 0x13a42b346098c12)) (q (w 0x7ce0f9856e8acf 0x11ba2b7c4670de5 0x152c33986511292 0x205649988149303) (w 0x1baa4c1c04501e9 0x19d24c2c2d305a2 0xc044a149878bae 0x229a180c985065e))) (q (q (w 0x49c18087831076 0x119c38443018282 0x261628785309077 0x6f2080c1010239) (w 0xb4c44b4989809e 0xe541f4498b84fe 0x18741764395872e 0x47c08d82a103be)) (q (w 0x77e17d832a8237 0xa861da83b70915 0xbca176c1f50c0d 0x43433142f38a06) (w 0x1fa4405877c872f 0x162c2cc8782876b 0x88c09a83008c0f 0x20542b743018c0e)))) (q (q (q (w 0x99448e46638c0e 0x1c543bf85590aea 0x2056303850d0f06 0x2636106820f023d) (w 0x3cc4c3c9870a95 0x109440a898f818a 0x68c0de4991836e 0xbb42f380490102)) (q (w 0x25ec4c6865d0236 0x150c243866303ea 0x195c2f085b30542 0xed42e785cd0ba6) (w 0x25ba040c0ef084a 0x31440a411b8a1a 0xc044c884250102 0x202c38940819302))) (q (q (w 0x260421280810e72 0xbb61b384a08103 0x472180c50f0996 0x17f41748317053e) (w 0x3d208ec95f0b6e 0x152c33a85d7036e 0x122a14fc0810296 0x18b42ff834712f6)) (q (w 0x3ba1dac3e90c86 0xfa62a586750bae 0x68a1dac2a10769 0xed423945e78a86) (w 0xe2e201838a876b 0x20ea2ffc11d01a1 0x25f413e462d8b16 0xaa418b82e71162))))) (q (q (q (q (w 0x18b441d85590aea 0xf342ff80c704a2 0x13c1da839908e6 0x189c114842501ea) (w 0x19cc32885e30bae 0x19ac32b8675004e 0x8941f480c50a96 0xa7c4c1814b045a)) (q (w 0x19d42eb814b1302 0x15c2040c0810a96 0xa7e2c5855909e6 0x12121ccc73912c2) (w 0x20419b87a5053e 0x152c33586570732 0x122a040c981084a 0x18ac118834709ea))) (q (q (w 0x13a424342318c0a 0xd1e05f86d6853f 0x256a1ccc0bf0d99 0x31408d43b584a2) (w 0x19d42eb894901e6 0x46e0db842d0a96 0x6dc08d814b01e9 0x46e2a586750bae)) (q (w 0xe6c08e83cd08e5 0x4760a585bf01a2 0x251a0dbc0230675 0x109c215811d018e) (w 0x19442f185d70c4e 0x10b41cc8673068e 0x9c3358657053e 0x260c2a586750296)))) (q (q (q (w 0x152c33a814b0bae 0xab41748316823b 0x175c08e80ee879b 0x8a42a586750296) (w 0x2604040811b044a 0x16fe4998942823b 0x764106820f0201 0x42d885d90462)) (q (w 0x13c4b785bf018e 0x64c1839901ea 0x4080c04901e9 0x175c4a4802701de) (w 0xf9c1c040018bc6 0x46c08e800083b3 0x19d43358657068e 0x10ac213842d0a96))) (q (q (w 0x2504000c9810102 0xda405686448103 0x46e204841d0182 0x31408d89650f59) (w 0x152c33a85d701de 0x15e41798242823b 0x1bfc34e82dd0b4a 0x4d40a486e10ef2)) (q (w 0x47409381410296 0x1cac21280810fb6 0x1912040c0010fae 0x47607380e10182) (w 0x152c339865108dd 0x1432118c14b041f 0x8c43bc811d823a 0x7ca000c0010102)))))))) (q (q (q (q (q (q (q (w 0xf844a6408183ea 0x17742dd862b08e6 0x19cc328866b0cae 0xc6414e85f710ba) (w 0x152c33a86270636 0x7cc175894683e7 0x152c33a86270632 0x19d4313831b0572)) (q (w 0x10b42b2896d0a96 0x189c18d842b084e 0x179a0f9c54b0cea 0x17b40c181bb004e) (w 0x217430d861d0b7a 0xc6c14e82ef0bee 0x152c33a86270632 0x68c2f7862e804f))) (q (q (w 0x1140e0423192e2 0xd1c0f941898312 0x24e419241f3885a 0x13c11842438c02) (w 0x6ec0e082a10a86 0x257c121818303ee 0x19ac32b85d7004e 0xc6c18c829d10ba)) (q (w 0x19d42fb81890c4e 0xd0c20a40278a96 0x62627484850812 0x11ca118c39508e5) (w 0x18e4118842f0766 0xb0c30b86190c52 0x15642c5810a8463 0x90e20483128217)))) (q (q (q (w 0x424083810b1075 0x6fc02780490462 0x9640e982eb0422 0x19cc32885df0bee) (w 0x189c18d8319053a 0x13e2083c54b0cea 0xd1c24282b7072e 0x41c01383370726)) (q (w 0x195c21281f30312 0xa742fb885d0cd6 0x19d4313831b0632 0xed2013c0010a96) (w 0x175c4b782fb1126 0x41e216854b0cea 0x30420a894b0839 0x42638a87730812))) (q (q (w 0x304329410b876a 0x42c06283e88313 0x3844a7410b809e 0x6fa084c10901ce) (w 0x9f40d081d3926a 0x7020f9c98f04a2 0x702108c54b0ce2 0x5fc118c0f50bea)) (q (w 0x18d4339429d912e 0xb0e4c380f48543 0x109408482dd809e 0xb4c39d88e68213) (w 0x42c17b88fd05df 0xbdc177829c8217 0x42413f810b03e6 0x9c0008107084a))))) (q (q (q (q (w 0x41e28784a6804f 0x6da013c949004d 0x214c2a5410982ee 0x25620dbc31b0217) (w 0x9c10741f38efe 0xa761758318804f 0x209a177c4e90909 0xb6e16d82f38a06)) (q (w 0x9c0a581350add 0xbec16885ca868f 0x152c33a85f712ba 0x60008347004e) (w 0x9e07780c50235 0x9a1a3c58b1011 0x52c2a586750bae 0xe4e009833c8703))) (q (q (w 0x222402783810f59 0x1de40a5854b0cea 0x246432243818002 0xe02039c40300e6) (w 0xe3a000c001023a 0x193c015847307be 0x1744060809f0676 0x1024013811b082a)) (q (w 0x1f4c1b384ab0e56 0x425d86d9096a 0x11bc3f780f2804f 0x46e204841d018a) (w 0x1241c784030d39 0x9c212811b007e 0x12d43e983670956 0x9e00086d90976)))) (q (q (q (w 0x1a74054824d00e5 0x52437087790dfe 0x49c0a0814b026a 0x436c84bb004e) (w 0x9e2a187bc8003 0x22c2039c50f0945 0xaa428b831705ce 0x1f141a3858b0596)) (q (w 0x189c39287c1128a 0x12ec3ba854b0cea 0x47628b82ca8237 0x19cc328811b08dd) (w 0x180208dc4bb0a96 0x128a1c0c2250452 0x1eea1cac513035e 0x194412980010236))) (q (q (w 0x1eec25d854b0ce6 0x162c16d411b8002 0x202c4a287c484a7 0x12ec1074397884a) (w 0x197a1cbc7bb072e 0x1f040098009001e 0x41cb811a8733 0xb4412689368237)) (q (w 0x52436e87750d32 0x408d81410296 0x46e49f86228003 0x25ca1cbc00112e9) (w 0xaec4a8442f829a 0x6fa27cc0010fee 0x13e22d8c31910c6 0xe5e0008781072e)))))) (q (q (q (q (q (w 0x13e61b480e70839 0x2134458811d1279 0x1f9c39b858b05b6 0x2304239411d8fda) (w 0x1744311831685b7 0x1f0c1cb811c8b7b 0x139c467411d8002 0x23bc44e8323035e)) (q (w 0x118c48d871d0b02 0x240c48480e708ba 0x94413f82fb0a1a 0x6d42cc87e70e6e) (w 0xc8e000811d0f86 0x91411c82f51241 0x14dc20a43978b32 0xd161a2837c8b03))) (q (q (w 0xe222dfc4410e39 0xd341fa85cb8032 0x118c20d88e30e3a 0x9fc286890908ba) (w 0x143c46745d984a2 0x166428783970996 0x42ec87c28bbf 0x1c7208ec323023a)) (q (w 0xd9c1c743238a22 0xfd438e45d98996 0x254c08e45e387da 0x13242aa40018002) (w 0x179e2c88552823b 0x15742b945ed850a 0x62f680008bdf 0x6722ffc65901e9)))) (q (q (q (w 0x676142889711b6 0x2012300c42d0fed 0xc5a30bc42d0576 0x119c37c46198cf6) (w 0x1876264854e8c37 0x119c37a46298b22 0x18b62c488268c57 0x6fc2fac5f501e5)) (q (w 0x18e6216846e8c5f 0x190e122823903dd 0x193e0bd817704d1 0x11ca32cc5ab0aa5) (w 0xdbc20e46638fde 0x2fc06080148ce3 0xd841b483928cf7 0x19ee056867a8727))) (q (q (w 0xe1a1bac4ef06e9 0x154a00dc38f0036 0x1454441469d850a 0x1bfe28b85868d9b) (w 0x1c4e28084410ff9 0xc3628b830d0b0d 0x676142891d0339 0x6742b98201113d)) (q (w 0xa142c48559123a 0x16862d08552833b 0x762304c609045d 0xf8423941d98096) (w 0xa76113829c8e73 0x8ba3f7c3c306ad 0xdec3c2480592ee 0x14b21bdc339066e))))) (q (q (q (q (w 0x9d2296c4cd0a1e 0x6a4083480b834a 0x128240ac4e306ce 0x2322429c50f0996) (w 0x127c251485d899a 0xad42b448638942 0xf5420d83709107 0xf9c23948898072)) (q (w 0x167c2a948938292 0x23062c98552913f 0xc61ee80310119 0x15c2464c3d50115) (w 0x13ec2b848db8b46 0x86617d821891c7 0xdca1cbc50f072d 0x15fc13d48e7805e))) (q (q (w 0x1024477c41d0076 0x10b415f87f691fb 0x8662c782189233 0x107248dc58f1161) (w 0xcfa42ac0dd10aa 0xf541b9492180aa 0x12cc3a64933883a 0x16640a949378e8a)) (q (w 0x24e623e849082a7 0x164449ec4d50aa1 0x94449188a4927f 0x162448e85749247) (w 0x249c48449418ab2 0xcaa4a1c1af0a32 0x179431d41fd83fa 0x102420a4945831a)))) (q (q (q (w 0x25261a78414928f 0x247a4a5c2130365 0x39c46f491f82d2 0x206040831a929b) (w 0x10524a7c47d0a81 0x52c07740218042 0x254e2a2878892a3 0x25663c8834f0f09)) (q (w 0xdf24adc4bb0911 0x2419a495d8542 0x12fc1be495f8026 0x256a19cc3370672) (w 0x66a4adc337030e 0xb642ba49618402 0xce4150854a92df 0x1e5219cc04f097e))) (q (q (w 0x11142bb49718a86 0x25d616b857292e7 0x21da272c29909c9 0x15641864977866e) (w 0x25ee2e3865a861b 0x21b24bec3d50839 0x176c087498189be 0x133c2a745db84be)) (q (w 0x26364bd825c930f 0x11ba4c7c2b510bd 0x8b418c49918276 0x26562c9854e9327) (w 0x72a4cbc4c30a9d 0x12420e5c03f0496 0xdc20e499989f6 0x26761a7848e9337))))))) (q (q (q (q (q (q (w 0x255a4cfc2b304bd 0xfb41c849a18812 0x26961b5838c9347 0x17ba4afc00f12bd) (w 0x1e6c4af45ef89f6 0x269e10a852e92bf 0x15c241cc5a71071 0xef420a89a98a6e)) (q (w 0x10ec23d49ab8772 0x26be0538334935b 0x26aa4d8c4d10aa9 0xa642a949ab8776) (w 0x104620883129367 0x153a4d7c0b7135d 0x26de2ce89b589be 0x26a4dcc5470f11))) (q (q (w 0x26f61fe89bb80ee 0x2012186c58b0619 0xe1a38bc7990e2e 0xd841f684d7069e) (w 0x20160a283168f33 0x26fe029805f0669 0x237a4e0c34f128d 0x20fa4e1c0dd07aa)) (q (w 0x73c13c827b04aa 0x1d040d4828d039a 0x1e6c25984bf0f2a 0x271e20f8414938b) (w 0x103e4e1895f081e 0x1e9448c812f0c55 0x1b5c21b84410f1a 0x2e40598759082a)))) (q (q (q (w 0x9e2207c40f0812 0x1d040d489bf04ae 0x26fe25984bf0f2a 0x25862498961091d) (w 0xffc1c849c38a76 0xa442a287a09393 0x103e20789529397 0x23f21bdc63106f5)) (q (w 0x2dc19a89b901b2 0x24043ca8553014e 0x103e20787a08c63 0xa4420746318c62) (w 0x26fc4e246318c62 0x13ec2c5857091fb 0x16242a949018ab2 0x26fe0d489709373))) (q (q (w 0x1e842a3811d0f29 0x152a4e2c9cb0a8a 0x273632b89cb8cd6 0x1d044e7c4bb12b6) (w 0xa4414687590f42 0xad43fb49d18506 0x11043b787a513a7 0x109420f895f05f6)) (q (w 0x9ec07d8415024e 0xf544d7803b005e 0x102405c841d0eb2 0x27143c489d101ba) (w 0x9ea318c6310f22 0x6a43a049c585f6 0x274625684bb0f2a 0xa4431888c10f19))))) (q (q (q (q (w 0x25dc27087408c63 0x103a4bbc4ab0f22 0x61c4c6440f8c62 0x18c63a082b512b6) (w 0x1e262a284530f11 0x1ff24adc4390829 0x9e24eac4390b1a 0xbc42a49d78352)) (q (w 0x26bc4a98855805a 0xa2432c49d981f6 0x277638c89ca93b7 0x18c43d049df8976) (w 0xa44146876f0eb2 0x25da318c2890506 0x273c3d08555131a 0x25de3188481030e))) (q (q (w 0x25c24f0c4e10aa9 0x88c18a49e3899a 0x26fc13d81c905ce 0x189c32b848902fe) (w 0xcdc2a586750cd6 0x207c29e8278862b 0x1e143ca83510ff6 0xc5425c89d1095a)) (q (w 0x1d044f087a113c6 0x18c4207871b12ee 0xc5405c8758862b 0x14c4d743158ede) (w 0x1bd24bbc16701f6 0x1d6430186d71096 0x1e3405c89af0166 0x1fda301c63112ee)))) (q (q (q (w 0x56436b842d024e 0x276418a81670f1a 0xc5431886590f42 0x2e44e78758862b) (w 0x20b2301c6030e82 0x1e82425c2b50576 0x212c3b786590c06 0x25c218ac631062a)) (q (w 0x1e4449f87a10982 0x97c3ac4603862a 0x152c33a85c70172 0x103c1a7878511fa) (w 0x1e44425893f0f42 0xdea301c603062a 0x1b5c349842d07ce 0x59c0ac81630f1a))) (q (q (w 0xd3c3c289d9024e 0x1e4449f87a1081e 0xdee301876f062a 0xdec301c4ab11f9) (w 0xd3c3c2893f0f42 0xdee20783150f22 0xa0c3ac82b504bd 0x12fc2a586750b8e)) (q (w 0xd3c3c2828d0e82 0x1dbc20783150f22 0xdec14887a10512 0x257c22e8952862b) (w 0x161c2b883db0786 0x1e942c58559081e 0x12143c8437b862a 0xaa42bb84f30a12)))))) (q (q (q (q (q (w 0xc2c37a813b062e 0x1c6c1bd82e7109a 0x19d431383370f36 0x1e243c6866b0cae) (w 0xc543d285590a96 0x1b5c0a2846e866f 0x194419b8425088a 0x152c3c4878d0ce6)) (q (w 0x209a19bc3150f4a 0x87449281ef03fa 0x163c13b827b04aa 0x1dbc14482fb1236) (w 0x1e943cd871b066e 0xa444dc41fd862a 0x1e940fe87a1066f 0x1fec25241fd862a))) (q (q (w 0x9e43ca87410a7a 0x1e444e884ad0976 0x180c3c2834f06a2 0x103c38d85550f42) (w 0x256218ac1fd0956 0x1e843a084bb097e 0x7f418a8291051a 0x3644d741fd881e)) (q (w 0x136c46341fd83fa 0xdee2f581a2862b 0x9f2207c1ff0335 0xce435a45eb8616) (w 0xad418b433983fa 0xe741f786cc8c07 0x8cc41743ef8b2e 0xf5c017808a8467)))) (q (q (q (w 0x66a318c3870722 0x11f440f46938046 0x1b5e0a5886a8d9b 0x2400780130cd1) (w 0xfcc00746f58d8a 0x2134458471b87d6 0x81415181ee8f13 0x11ca102c5750ae2)) (q (w 0x1b323c6c3e70272 0x10dc41246cd898e 0x10b415d87f68f37 0x16f62de80ee8f4b) (w 0x202a3fdc2851181 0x44c04a480b85ee 0x37420e41138132 0x5cc0ba8988904b))) (q (q (w 0x20ce0738832905f 0x94441980ad02e1 0x151439141718502 0x5c62f6873502e2) (w 0x20ba419c5430e59 0x151439a486b926a 0x3040b848fd8bda 0x24d609f80ee82e3)) (q (w 0x23c24a9c12d062d 0x1c8a478c513035e 0x1ca423e85450602 0x1c7c25a872d0976) (w 0x1cd40b8870b097e 0x11f418049598bda 0x100c2ec883292bf 0x23f439185ed0e6a))))) (q (q (q (q (w 0x21ac024871f0d12 0x6f401f80b90d56 0x5d42a586750bee 0x1c2c2f6873502e6) (w 0x153a0b8c95902e2 0x143c45841758b1a 0x1a2623e82ec8bb3 0xdc2419c13d01e9)) (q (w 0x11ba435c4a307ae 0x143c43148fd826a 0x25c612a827492b3 0x24924bbc291113d) (w 0xf4423d49898a2e 0x26fe1458658935f 0x1cd42a386290e59 0x13244ac49cf8a8a))) (q (q (w 0x20bc14886aa92b3 0x1c7c130860f0b66 0x154c2a784ab09be 0x5c438781730b22) (w 0x20be270886c8d57 0x153a355c6ab0e16 0xa2c2d049d189c2 0x27662bd88628b43)) (q (w 0x9ea4d9c5891365 0x35420849e185ee 0x1c7c40a870a8823 0x273c39184b90976) (w 0x1c7a4f1c6ab0e6a 0x23644af870b097e 0x150c39689e30e52 0x1cd44e787230a96)))) (q (q (q (w 0x1aae420866b0d56 0x982309c6130ce9 0x5c438781730d56 0x5ce0fe86b482e3) (w 0x248a018c1230061 0x162c2ec4123850a 0x7b621981ec83fb 0xfba14ec1370539)) (q (w 0x9fc48143ef8752 0x185e0a286168bb3 0x240a355c2851281 0x169c48f46b58b32) (w 0x1bc00180708e17 0x1c61d185de80df 0x1f4a2efc3091285 0x1a8a25ac4b50976))) (q (q (w 0x262a387c75300ce 0x242c49b471f831e 0x239443886b88e47 0x1cb61e185788e53) (w 0x1cd6130897b0911 0x1514438c5470fc1 0x240e2ac854091cb 0xffc21d816108f5)) (q (w 0x151c3f1491f8b5e 0x24de09786009247 0x1ee44a0c5450f9d 0x257e2a287b89287) (w 0x180636e86010f89 0x25ee34381430d95 0x25ec09781390d09 0x12a427680fe92f7))))))))) (q (q (q (q (q (q (q (q (w 0xa1c0d4890881ff 0x33409980f2939f 0x11cc1d9846e93c7 0x3f60b880fc8767) (w 0x16da2dac1710b69 0x5c419245b782e2 0x4360b8810c864b 0x16ea2fec1710bf9)) (q (w 0x5c406845bb82e2 0x17760b885dc81a3 0x25e21c0c1710701 0xf7c299417182e2) (w 0xf842ee49798446 0x279e055863e93cb 0x1a224e8c59d13a1 0x8ac2ee4689898a))) (q (q (w 0x1fe413c422b8c82 0x6a426384a293d3 0x61c3a349eb88fa 0x3c33b49ed8f76) (w 0x27be3e680130012 0xcba31cc1450c71 0xf0439649f182ba 0x26264c4891a8e5b)) (q (w 0x7a60f081e905c1 0x12924f9c281112d 0x21e20d5c1ab06de 0x21e613d8277034a) (w 0x1d422e5c3510b95 0x26724fac4bf0492 0x27de27784eb098a 0x1f024fcc02f06e1)))) (q (q (q (w 0x27f617689fb8a8a 0x225627784ed1129 0x7024ffc4c10945 0xec2504a01830e) (w 0x280e27784ed0946 0x1f02502c0dd04f1 0x150c3ef4a078a8e 0x13bc275899c9413)) (q (w 0x282e2a187e6933b 0x3c24cec99d0f65 0x16542c34a0d8bae 0x2846053861e941f) (w 0x13b417d8a0f1415 0x26743eb4a1389e2 0x13c42048540933b 0x1f7a50ac25109de))) (q (q (w 0x11ea50bca130992 0x285c4314a1982d2 0x284c3ef84ef09da 0x9f41ac88aa942f) (w 0x13c42c348ab8952 0x286e29282fb09da 0x25ce3f589730dcd 0x13c0df81a10945)) (q (w 0x19d42fb82490ea2 0x13b411189f50a96 0x1bd450b87e709de 0x1f7c1d183a9075a) (w 0x1eca4faca1b1426 0x13bc50d89f513fa 0x1f9c50987df09da 0x27dc3d949f5942e))))) (q (q (q (q (w 0x151450787e693ef 0x27f617d84ed09e2 0x23fc42a82570c3d 0x37419380fb04ee) (w 0xbec27684f10b0e 0xea41d6839913ea 0x27d414489fd0746 0x1244349848e864f)) (q (w 0x13bc2768862875b 0x218e06e80fa90ab 0x13b420285970a51 0x7ac0f3824f09d6) (w 0x13b425048ff864e 0x15143f349f589de 0xcf2507c85513fb 0x1faa051c0af0146))) (q (q (w 0xc6c17381fd0576 0x28c37381450632 0x17dc0df804f0d8a 0x12fc2a586750c4e) (w 0x283c3e083670f66 0x27d42518a030342 0x21543f388ff0f9a 0x88c277873309da)) (q (w 0x2be19387510efe 0x5140dfc92b0a95 0x114c2c387cd05ce 0x12ac11184ed09e2) (w 0x2bc26487e70a4a 0x8423f5c3270efe 0x1b9a108c769030e 0xdbc39987eb0146)))) (q (q (q (w 0x88c00082108e67 0x114c3e642118fae 0x1ccc362804f0422 0x132c3d984ab0ea2) (w 0x2bc26487e70982 0x13c1084733882e 0x61c05c87688423 0x1b1433a85f70376)) (q (w 0x1f5c11182110a96 0x234402c41bb882e 0x1fac22a861f0dce 0x149c12783a911ba) (w 0x6840dd87cd0362 0x13bc27687330952 0x132c3d984c90fce 0x7ac19381e70982))) (q (q (w 0x1663a880af0956 0x164362804f03a5 0x13b439984a90342 0x12ac3a8822309de) (w 0x13243f384cb0f66 0x13243f389fb015e 0xacc4b94059815e 0xaa427584f1056a)) (q (w 0x6ee204895a815f 0x74e21c84090041 0x1640f3c4cd1129 0x7ae05b8a1080b3) (w 0x2672108c0591411 0x1f9a127c4ad0966 0x177222ac21110da 0xa442a945278572)))))) (q (q (q (q (q (w 0x61c2f687688c3f 0x88c31185f30382 0x52c18c804f0fae 0xb9c193877f0446) (w 0xc9c30f86c4864f 0x13b427884d50b0e 0xc62193c4550956 0xc9c50545f38296)) (q (w 0x282a193c0590fbe 0x1643ef832711ee 0x13843f3432788aa 0x115419387510422) (w 0x281a108c4550a4a 0x1f7c10887cd08a6 0x37413d405980b2 0xc9e02781c08423))) (q (q (w 0x13c415482b5121d 0xec4cd445589d6 0x1b9e01d83728a4b 0x1cce20a80b30891) (w 0x189c3b48455062d 0x11cc1ae86550002 0xb9c255814b10de 0xf7c26487df09aa)) (q (w 0x1dfc02c84eb0a5e 0x179c2a6858705f6 0x23dc02784ed09e2 0x115643684e10ea2) (w 0x1c140a3835d110d 0x114c22d86a10f82 0x13c22a87cd080a 0x164275852f11ee)))) (q (q (q (w 0x13243ef84e10ea2 0x15342c382fb0efe 0x13b4278886d0bce 0x115414886c488ab) (w 0xd41b944558bce 0x166427888a88a9b 0xd743e044f189da 0x101c025845306fe)) (q (w 0xf7c1d483a30d42 0x13c43bf43a38f66 0x101e22a8a0a8753 0xb72278c2b50d29) (w 0x79c3a882dd897e 0xea40a584070fbe 0x79e36284550fce 0x197227ac4f51289))) (q (q (w 0x8a40e047058b76 0x165c3e641838306 0xc044fd41e783ce 0x1f9c27784070fbe) (w 0x79e0f387b308aa 0x51c3e684050d41 0x101c3ef43018296 0x13b429587b30996)) (q (w 0x175c4b2805909d6 0x11543f3854b0cea 0x14bc180852b0956 0x101e02c84eb09da) (w 0x19cc31a84050745 0x12ac22a87e70a96 0x1d4426687df09c6 0x164295852f080e))))) (q (q (q (q (w 0x1f321d1c4eb09da 0x19cc32883a308e6 0x12ac1ef83010a96 0x13b40f3852b0a5e) (w 0x1b141d4805909d6 0x27f202cc4550fce 0xabc2b441e788aa 0xe8e01c83708603)) (q (w 0xea622a89fb0fcd 0x1f5a203c14b0c05 0x10b4333460393ee 0x79c50a87c08ccf) (w 0x165c202852e8d43 0x1e3e3c7854a8d8b 0x152c33a85c704bd 0x1a843b484550fce))) (q (q (w 0x1fae20d84a88f9b 0x1772350c6a10ed1 0x1a8214ec29d07c6 0x2be3e6877f015e) (w 0x164350c2891389 0x14940f580588ed3 0x1f0405784090ed2 0x1f0402c80dd03ce)) (q (w 0x12fc30140af83ce 0x1f9c12787df0976 0x79e05784ab08aa 0x123c24880a70211) (w 0xbb43d984b90fae 0x79c3a883a90356 0x2bc255824f0fbe 0x13bc22a87e700b2)))) (q (q (q (w 0x68a02cc4ed09d6 0x2be0de81c10416 0x68e16985a71261 0x132c0f3c3ff070d) (w 0x93e265838683d7 0x9da176c37b0bf9 0xea6144837b85f6 0x7ba22ac1b10949)) (q (w 0x9e417882f702f2 0x41a178c05904ee 0x17a405744eb8996 0x13042878928815f) (w 0x13be0ad883089db 0x16417d87151099 0xabc12e45e984fa 0xba417585fc855f))) (q (q (w 0x180e16c832e8bfb 0x103e24a801d081d 0x1d460bd817904e9 0x1da623e850f13fd) (w 0x123a3bfc2891211 0x14240cd47b38982 0x1ece23e87b28a13 0x7ba17ac05905e9)) (q (w 0x16434541ef80b2 0x1f0602c888a8d17 0xb323e6c059111d 0x16444e42cd80b2) (w 0x1f7e02c88e88faf 0x23e23f3c05911e5 0x1642ec485580b2 0x20fe02c883e8bb3))))))) (q (q (q (q (q (q (w 0x2492426c0591099 0x164165488780b2 0x222e02c891c8597 0x223c5c0590f15) (w 0x1640ab400980b2 0x223e02c88d682af 0x3a41ec0591079 0x164009400f80b2)) (q (w 0x190e02c86428027 0x1aaa0cec0590339 0x16435a46ab80b2 0xe5e02c83968d6b) (w 0x21ea10cc0590431 0x1641c9487b80b2 0x1c2e02c870a8727 0x1e22102c0590409))) (q (q (w 0x164119478980b2 0x1c6e02c871a8467 0x21e244ac0591311 0x1da4397405980b2) (w 0x176243cc1790e56 0x2433c489d8b5e 0x234606b86ca9153 0x199246bc0130ca5)) (q (w 0x23a60048013001e 0xe1a479c251139d 0x133408344d389a6 0x4c00788a891ef) (w 0xccc11e82f49153 0x5e43bf423d865a 0x4c31f477f82f6 0x8cc19848f98012)))) (q (q (q (w 0xb5c16488ff85ea 0x3c46b42c9847a 0xaec36848d78012 0xb1c16a88fe921f) (w 0xba42ee423d847a 0x8d412081ee858f 0x24760c989f291ff 0x2496183830303dd)) (q (w 0x24ae45883db08d5 0x19a202cc84d00b1 0x2a635380a90176 0x2ee230846913dd) (w 0xdee062837b11d5 0x133428782410a55 0x23e600788f891d7 0x207a498c25113ad))) (q (q (w 0x1cea40fc9d70a7a 0x21ea4a2c1771316 0x133440f487b8b5e 0x38c06f87a2903f) (w 0x21ae43584a481bf 0x8124b9c5470ec9 0x7ec42649898612 0xfcc1a683889337)) (q (w 0x94440587d6933b 0x20262c48808939f 0x1c724f9c9f9039d 0x27d622b844d087a) (w 0x168c4fbc40508f5 0x27ee22c871c93f3 0x27f627d84d90921 0x1c724ffc5950ef5))))) (q (q (q (q (w 0x8f2501c46108d2 0xd2c24b4a0782c2 0x115c38e4a0989fa 0x23fc4f94a0b889a) (w 0x207c12a87f907ae 0x22a40fc1a913ae 0x27ce1c68391079e 0x275c13d857d0ff1)) (q (w 0x19f4077457d8352 0x2846476833c941f 0x27122bec4d10af9 0x1c1427b49c5850e) (w 0x284e2db85fc8e0b 0x11ea183c30704f9 0xa1c5034a1587f2 0x46e08d8316940f))) (q (q (w 0x9e250bc13301dd 0x1f7c1994a1b81a6 0xdc42544a1d82b2 0xdfe1f3837e943f) (w 0x285a4bbc9770f91 0xb342ba4a17819a 0x85610a883c9443 0x20f626484d50fa5)) (q (w 0x288e2ac83db0b0d 0x2132512c50305e9 0x3c2513c1fd0a06 0x28944134a298cfa) (w 0x14442984a2b83fa 0x157438e85e30c86 0x1a4c4ba87370ab6 0x13ec24784910696)))) (q (q (q (w 0x1c722adc4c508fa 0x14242494693883e 0x28942954509891e 0x28961cb850f03fa) (w 0x1afa516c5191235 0x12ec39e4a2f8976 0x132c5124a318ec6 0x28ce0668706944b)) (q (w 0x221c16b82f51459 0x1c7e38f82f4945b 0x4c004800f0c91 0x28de33e8262946b) (w 0x23aa2f7c5ef0c85 0xd2c43a48eb8a06 0x28e628181ee90eb 0x28ee26484cb0f69))) (q (q (w 0x28f628181fb0a55 0xb3416f85170f11 0x1e2428a8692947f 0x209c2ba85030a02) (w 0x1a4e2c585590e6e 0x1b7a28dc51b0f11 0x7e42484a41827e 0x140c28d41f9875a)) (q (w 0x12464bb86c0875b 0x1a2a28cc5190f11 0x51c118451b924a 0x111c2b8468b8092) (w 0x10407944478a0e 0x249602782da8083 0x972183c1af060d 0x87c50f49778302)))))) (q (q (q (q (q (w 0x24c2044c089010e 0x135c504421f8502 0x21de25888769263 0x21ea4e7c293139d) (w 0xa1c11e487b82c2 0x15f6147857c847b 0x28fa164c2870591 0x14841d64a098b16)) (q (w 0x2ee22d80ba875b 0x207a044c21b0111 0x157451c4521899a 0xb3440fc5750af2) (w 0x27f60c989fc859b 0x287e0a3804b01e9 0x9f251cc28b113d 0x113c4fd4a3f8a72))) (q (q (w 0x14841eb83a293f7 0x20621d1c9eb0d9a 0x25943a9452189ae 0x20664aa88268d9b) (w 0x25560a2814b0d4d 0x1d124b2c59d0c39 0x28bc35749eb8db2 0x94c42681fc945f)) (q (w 0x27ac25c874a84a7 0x28f42b949eb8db2 0x7f4287884d0a06 0x21322b9c5590b16) (w 0x23ae2c581fd11d6 0x2176475817d10b9 0x23ae3b184ad0ec9 0x1b02415c82b0f91)))) (q (q (q (w 0x1b8251ec6bf095a 0x12b43974a43895a 0x12b43d74a458e56 0x12cc3e94a478972) (w 0x1ca523ca470f5a 0xd02039c17902fa 0x292600780130012 0x173c525c8410639)) (q (w 0x22da526c04f01ea 0x22de0c3804f0296 0x1ba428d81e10599 0x3c409f8707018a) (w 0x292c2e786cd142e 0x22dc3e785a30872 0x1dac3a987d9009e 0x15cc2648a3b0536))) (q (q (w 0x259439b451b861e 0x13242b9451b8a36 0x132628d86c70d5a 0x3260648a0f04c1) (w 0x98639b84c10ae5 0x98228dc45b0e0d 0x23e2130c4c912ca 0x288a264c4330882)) (q (w 0x28b417e46cd85f6 0x1cdc51287b4916f 0xd4c1914a17949a 0x123c0fc852b03da) (w 0x11f42ad84c109f6 0xbe4126860283f3 0x50438386a30dd2 0x285c09381350292))))) (q (q (q (q (w 0x1b1c3b581f90fb2 0x158c40341f98ea6 0x9843c081f90647 0x7c45c41f992ca) (w 0x1f3c21c88b68a57 0x25940fc87370f02 0x1e1c3fe41f984c2 0x111436742618ab2)) (q (w 0xaae15583808ab7 0x180e23e84c510c9 0x85619682150665 0x37a0fcc54503f1) (w 0x21740fc40df817a 0xcce21985be83f3 0x22e22dfc2a904bd 0xd5a0cac47d032a))) (q (q (w 0x14dc46d46cf8772 0x30a3c3c50112ae 0x252429b840d12de 0x19e23fec5a70872) (w 0x2ac3d148db8156 0x98c0f8831a92af 0x171c18e41f18562 0x285e2228a208563)) (q (w 0xcea510c22d0381 0xd4c1d7800f0026 0x52c3c7435586aa 0x8560b08214944b) (w 0x102057c5b5015d 0x4d43784041819e 0xb642d38214819f 0x98428c8a16842b)))) (q (q (q (w 0x211228cc559088a 0x198c07945b59412 0x15ce03985728cc7 0xe861ce83a108d5) (w 0x19da527c5450d8d 0x24a528c0a7016e 0xf4c00740838106 0xcec4ad43d38772)) (q (w 0x2400983af067e 0x26bc0f683f9001e 0x168c21c883108f6 0x29560c3848694a7) (w 0x26c252bc35712b5 0x1b341e342998532 0x10cc2058414878f 0x28ae5168a2a94b3))) (q (q (w 0xccc28a83d10a5d 0x2134102850303f6 0xc2434987370ab2 0x28b61ea83708d27) (w 0x5f403984a90996 0x240a52dc00d02f2 0x9841ba82e1054a 0x2976219840b1202)) (q (w 0xcaa349c69303f9 0x1ed2149c2490526 0x225252fc6a30096 0x150244ac2d705ea) (w 0x5ec0be83af0816 0x298e2e3869494c3 0x24aa481c2551205 0x199252ec1fd14ba)))))))) (q (q (q (q (q (q (q (w 0x10cc2354a658a8e 0x28240f48a5d040a 0x1c4c530846d082e 0xa942a041e98ab2) (w 0x10cc426892a88d7 0x7a431685750a06 0x1564236841714c2 0x7ec29741e98e26)) (q (w 0xd742e44a678a06 0x3452d8a6494d3 0xb845048011000e 0x288c20b82a314ce) (w 0xa8e0f4851507a2 0x145c2ba8a1714b9 0x156449588b10866 0x285e1e88a669257))) (q (q (w 0x3c0f7833f08d5 0xdd41d780130012 0x15640fe846908c2 0x11a4530446b861a) (w 0x9842ba846b040a 0xc3438985591202 0x25642a388e8840b 0x4c004800f0682)) (q (w 0x1c4c102843308d2 0x4c00480c2840b 0x1052235c507061b 0x141e2b880210fde) (w 0x296e0a08a0f0639 0x3d252eca630c6d 0x29861598a37946e 0x25424b7c44512dd)))) (q (q (q (w 0x21b24a8c2b3108e 0x25643974a6389aa 0x59c529495982fa 0x7b41fc830c94cf) (w 0xc84418847b135e 0x7b6533843905b2 0x24aa186c3db0a5d 0x1c4c39380bb109a)) (q (w 0x1e2205dc41704c2 0x278a190c515142e 0x221c40f43db809e 0x10cc22089ee903f) (w 0x24ae06688bc8867 0x285e21c802114ad 0x30a2cdc1670b35 0x9fc0d14a57813e))) (q (q (w 0x1c9c35580ba94d7 0x1aae38c85f08177 0x29b609f818714c1 0x285a537c28b0aa5) (w 0x241c2ba85010a6e 0x27520f6c43903da 0x27e434f49d5875a 0x704380822d02a2)) (q (w 0x173c2f886e313c6 0x13c0c38a4b14da 0x10e42a387af0e9a 0x26a44ad415192ca) (w 0x26a621c835508d6 0x3c4fcc3af067d 0x2ac05e8537088e 0x111e1aa89a912b6))))) (q (q (q (q (w 0x1e224adc28703bd 0x26a615488270a06 0x285e37181410d81 0x7ba510c04d1441) (w 0xa24198423b8476 0x16042ba4a7182c6 0x193e32787108b03 0xade15b82290635)) (q (w 0xe42539c1fd0fb9 0x29d61a7806909ba 0xb4c38f85a50525 0x11d44bc831a94ef) (w 0x240448684250552 0x189c2c5855909f6 0x25e633986510cea 0x29e63bd84b30ee5))) (q (q (w 0x1d7253dc009067d 0x1ae253ec7650966 0x226a53fc6c10966 0x10e43c3489b86ba) (w 0x2a0605b89c28f0f 0x2a0e1c8802f070d 0x254a071c0e304f9 0x30433449538566)) (q (w 0xfb41fa8008950b 0xd160238344950f 0x1c82071c1b101c5 0x22ba395c72b0972) (w 0x231c47248af8446 0x2a262a387c8918f 0xcde463833709cd 0x151c3f085a10ef5)))) (q (q (q (w 0x156c4d444e78a8a 0xb9c21288210566 0x1b5c5118515068e 0x239410281e90546) (w 0x7a619b84e7061e 0x29b436f84450175 0x1d243e786bd009e 0xcdc2a281e90f8e)) (q (w 0x1d3205dc4e7061e 0x16243f041e98a8e 0x2ee05d85450a8e 0x25cc05d85470f5d) (w 0x1dec0a884908177 0x167c44f84bd03da 0x151c3f087d30e9a 0x81605d846d0a8a))) (q (q (w 0x1dcc30f81510d71 0x167c44f84b103da 0x1ed43d787ad0e8a 0x25cc05d8545040a) (w 0x1f84397819c8177 0x2ee2a380bb0a8a 0x54605d85450d25 0x5420cec0b30dd1)) (q (w 0x54605d89650b16 0x1efa102c8230d29 0x1d3c3ee87b1102a 0xa8e2a285430976) (w 0x7ba189c0dd0625 0x15841ca84a110fe 0xe5c2c385350abe 0xcde17d85990a1e)))))) (q (q (q (q (q (w 0x1f2a1cac7310956 0x10b4160449188a6 0x121c4b48567030e 0x152c33586570fea) (w 0x114c3ea874f0f96 0xcdc3f484c1099a 0xc3c17d839514e6 0x75c0ee873109d2)) (q (w 0x1d9a0eec7dd0f7e 0x25a444182bb12da 0x1df42748a730fd2 0x220c44c87668583) (w 0x1da44bc826d0fd2 0x1cc442684e90982 0x1c0c09d83170552 0xb9c33a86270616))) (q (q (w 0x185c05886e484db 0x94c00087e90d86 0x75c3988767031a 0x1fa442e874e8163) (w 0x5c0588883030e 0x9b43ea82ef090e 0x1f7427482c105ce 0x1df42a5866b0cae)) (q (w 0x1d3c25f87b0802f 0x2c628788d90d12 0x2c43ea84b90545 0x152c33680168163) (w 0x39c060863c802f 0x1fa20c6c7bf01c2 0x19ac3fa888303a6 0x1df400b87cb0a96)))) (q (q (q (w 0x384073863d09d2 0x1f7c19540178f7e 0x296c0d782710dca 0x1f543a787cb1222) (w 0x130426684530836 0x16642878397066e 0x6343b3801705f6 0x3143ee80b10e62)) (q (w 0x5e3df80dd0d86 0x7743be813307d1 0x1b0c00b85e50c2a 0x31407280dd0e06) (w 0x5e3df87dd0162 0x9b400080b90d85 0x152c33587f50582 0x1df43a784530f96))) (q (q (w 0x1efc3ee850d043e 0x9b452a87d4831b 0x19ac32b87f50582 0x1df422987cb0a96) (w 0x75e3df87dd09d2 0x1f540c389cd053d 0x1cc40eb83370982 0x1e9c13e41d78fba)) (q (w 0x1fa20eec74f0352 0x124451282b510ba 0x1e9c4eb88430d86 0x1d3c0d489c50efa) (w 0x1d9c0eb81dd05ce 0x1efc0588017031a 0x15f42a840178fba 0x153a058c4d1051e))))) (q (q (q (q (w 0x1f920c6c7f90af6 0x18620ebc0170a9e 0x75c2c487e9056a 0x1c0c3be86c30266) (w 0x17ac17382fb0522 0x13a40c6827d04f2 0x63600b87e50fba 0x171c3a7831d0fa9)) (q (w 0x1f540c3829f0cb6 0x1d3c0c681d78986 0x1f7400b87e50162 0x75e0eb874e831b) (w 0x10742a7853b13b1 0x2c40c6849f03ae 0x5c3f287dd0f7e 0xa7c506865a8163))) (q (q (w 0x1ec43a7804f030e 0x130c26784d10faa 0x31406e86c310da 0x1f943ee87bf0162) (w 0xa1408e40b1802e 0x1f943ee80b10ece 0x12ac43640b1802e 0x5e00b87e50162)) (q (w 0x5a058c6e704f5 0xeb4316411d8a86 0x1f920c6c8cd1116 0x196a08ec11d0bce) (w 0x1f540c3829f0562 0xa143b3828f0e9e 0x16442a784ab09aa 0x75c2a187e483af)))) (q (q (q (w 0x1df200bc017023a 0x24a208ec7671106 0x6c19d41d78a22 0x7762d487d08037) (w 0x9f210fca810829 0x11941b9425381ba 0x5f42a0426d883a 0xec13e427182f6)) (q (w 0x140c16b8578853f 0xac62a287248547 0x55e164827f02ad 0x169c21c88310175) (w 0x169c164815703f2 0x65c17a832c8177 0x55e4c5827f05a6 0x25bc2b889af08d5))) (q (q (w 0x113405d81570872 0x1cda05dc5590b4e 0x16020abc5451472 0x262c1698907091a) (w 0x172a160c4390b4e 0xbbe3fe83eb07aa 0xbbc3da804b14d1 0xb040fc84470fc2)) (q (w 0x28e4363844d0b4e 0x7e4472404b8a8a 0x8cc19542ef9472 0x29ac169871f0aba) (w 0x12c177883904fe 0x200c36386a3019a 0x11b42a284391472 0x5a409385a7061e))))))) (q (q (q (q (q (q (w 0x68a025c1570176 0x2ee13f82c10872 0x6ec48382430fdd 0x9e40f082d70366) (w 0x142d380e105e2 0x207a002c2570016 0x6f406281a113c2 0x292c2e785f101da)) (q (w 0x1b74076c4bb027a 0x28e402482150f86 0x1a643dd89ed0872 0x143af86bb0e8e) (w 0x1c2c05d804b0b4e 0x4f60e980c2800b 0x1b744f6804901d9 0x1d1c34c87bb0f86))) (q (q (w 0x85409e875f0d76 0x1c2c00284391472 0x1605d804b0b4e 0x58439689af075d) (w 0x6ec09e843905b2 0x1262d380110e4a 0x13e41c988dd0675 0x6ec0e981ed1342)) (q (w 0x3b622685a70812 0x55e2a188b70f79 0xa2c21c80ed0f86 0x22ec10581c081db) (w 0x120b4c187009e 0x12c05d804901da 0x11442234005889a 0x28e40ab87c301db)))) (q (q (q (w 0x169c21c844d01da 0x113405d8049000a 0x10e40ab40058096 0x12c51c87c30e4a) (w 0x158c4a28a768177 0xc7c396801281db 0x95c070827708a2 0x12450382c9027a)) (q (w 0x169c05d81bb01da 0x14143804b089a 0x12624d8374800b 0xcea002ca670009) (w 0x97a025c0e701c2 0xec3b440bb857e 0xa2443d40ed89da 0x55e15e8976827b))) (q (q (w 0x19020d1c1431231 0xa9424e41c1844e 0xcb40fd81ef110a 0x74e17d85df0662) (w 0x232a0f6c09f01d1 0x5f425241fb828e 0x82e392836702f2 0x856231845d1151)) (q (w 0x10441c385250035 0x15143af401b86ce 0x8ce2d4861c844f 0x9c2152c4d512c1) (w 0x1cec138c5590812 0xb0614885e6857b 0x197a164c6ad0e6e 0x1cec2a282d784e2))))) (q (q (q (q (w 0x94e173825285b3 0x1cba177c4530e4d 0x34435431f80e6 0x1e3a196c17d02f2) (w 0x212c17783738276 0x119c37682710e76 0x3400880070c96 0xac40bc817b04a6)) (q (w 0x1ab42a1831f0956 0x37449942538592 0x162c48642c98812 0x13ec24a42ef8ab2) (w 0x219218fc17d02ee 0x5f60be817709ae 0x1ab21cac43711e9 0x193a1d6c2530efe))) (q (q (w 0x23ea1eac71105a6 0x19ec38844118512 0x11ae0c38742888f 0x272a243c5430cc9) (w 0xaec223448d9496 0x16b45374447856a 0x1cb408a847a8923 0x111e00684468937)) (q (w 0x40224ec5450f45 0xcf44124101828e 0x10ec20a4147867e 0x130e1288540893f) (w 0x9f214cc29903f1 0x2862267c039109a 0x2422268c5af080a 0x94413f850d006e)))) (q (q (q (w 0xf94215847489cf 0x1446027866288eb 0xdb40eb4515826a 0xdb609f8a6083af) (w 0x28da2a8c2bf10bd 0x24f22adc14b056a 0x1f7a2aec28b0b56 0x9540f74237846e)) (q (w 0x17d445d455f85e2 0x10dc50a4567809e 0xc9e25f83268af7 0x20322bec1870e69) (w 0x28419e458189aa 0x23043e845a1803e 0x264a2d3c46d1372 0x165c4c245ad826e))) (q (q (w 0xe741d384488bbf 0xe4c1b08008874f 0xf441dd88a886c3 0x5944fb4393883e) (w 0xa644c3815087a3 0x162424085470eca 0x265c4b942998eda 0x1db42c482990ec6)) (q (w 0x16062c0876c8533 0x9bc2a080490839 0x154c2a7855904d6 0x1604204876d0b12) (w 0x268422085068093 0x124511845d1152 0x16242ac84090b02 0xa643af40498eda)))))) (q (q (q (q (q (w 0xc06140498092 0xa6626a899484d7 0x1dac14586590ed5 0x16063ef832e8a0f) (w 0x17960ac89171439 0x1f7c16a85130f99 0x215411c87de8bcf 0x223a2fac7c1029e)) (q (w 0x17ba11bc7e7046e 0x20b22f7c239110e 0x108c2a04615820a 0x11f4050c4090142) (w 0x150627e87b28847 0x75c454861d86aa 0x6ac0ca86790846 0x29f425f847d0e7a))) (q (q (w 0xe1a0cac4ab0eba 0x1d920d5c3670726 0x27040d584238a86 0x6562558195069e) (w 0xd9c26983490429 0x6ac1fa82148357 0x6543ce88eb1462 0x6ae0a082dc832b)) (q (w 0x10e02380430b6d 0xdc627680ed06e1 0x134e2bb851d0ae9 0x1d9228ec5a50bdd) (w 0x1dac3888543116e 0x8522bbc5630092 0x18449045ef9342 0x1dac2f782268c5b)))) (q (q (q (w 0x27c22f7c5630092 0x13040eb4641849a 0x193e2c5871283af 0x1243b58227042a) (w 0x4d440740498ac6 0x95c07082788cc7 0x19e620488488cdb 0xd241c483930829)) (q (w 0xda433c802b042a 0x10721c9c4090eba 0x1db233cc409005e 0x4bc237842d0092) (w 0x1d941b780a30da6 0x105c40887110a86 0x10242298761083a 0x126339865101ba))) (q (q (w 0x12602481950a95 0x12602482c10ed5 0x15ea051c0bd11b5 0x2c13546898b5e) (w 0x114c331876084d7 0x1db2331c0490d62 0x1b4c212842d0aee 0xe4e1c980a28aef)) (q (w 0x39c39e81a91389 0x150c3b280a305ba 0x141c02486b10cc6 0x114c3b085770726) (w 0x1b4c216876c8aef 0x1d843ae83930bde 0x1ce427a439388a6 0x12142448891068a))))) (q (q (q (q (w 0x175c32b86330caa 0x121625785cf0ba6 0x1cf411f828f00b1 0x3d4347804f0226) (w 0x1d942428711143e 0x19c41ac8035005e 0x12c1dc894d0ec6 0x1054051834306a6)) (q (w 0x1c443b387590042 0x109410a814b0762 0xe4c20480490d62 0x1b4c2bb8757084e) (w 0xbe2298761085a 0x88c1c0852d0e79 0x149a02cc7570ece 0xf342f9831b05d6))) (q (q (w 0xf0c20a40a38296 0x17ec05183df00b2 0x19cc328847307c2 0x109c3ac83b10726) (w 0x19d431383cd0ece 0x102421282150a96 0x52c23386f1032a 0x1dac3ab84530ec2)) (q (w 0x1243588577005e 0xbe017876b0846 0x854017864f0ed9 0xd440258242805f) (w 0x10741c288e680b3 0x12fc2a5421592fa 0xd46444827c847f 0x40c13e80330249)))) (q (q (q (w 0x103c1e5403384aa 0xe4e52786ba870b 0x235a1e1c1450f49 0x32c509440f889e) (w 0x3cc1148423818e 0x19d431385d70636 0x12fc099823f0f1e 0x31c06585b681e7)) (q (w 0xbac17485ba889f 0xcb60be832c890b 0x122624988b90675 0x12840d8833d0332) (w 0xcb4056847d0946 0x143c25041b18a1e 0x2b42448199067a 0x257411f419988fa))) (q (q (w 0x1da2196c04f097e 0x11520ccc19902f2 0x6c40cc845586de 0x286c508419988fa) (w 0x6c612880b50506 0x1aea244c5450ea5 0x15143a344af8a8a 0x149e2a287a889eb)) (q (w 0x66206cc0d91229 0xd5424741998982 0x15de2a287c48a5b 0x14fc20a844304d5) (w 0x29c05b83a48bdf 0x18ce12a883e8be7 0xe32331c0ad1509 0x19c619e833b0996)))))))))) (q (q (q (q (q (w 0x11bc239842713c9 0xa1c405468f8766 0x10c421b871c8d27 0x1b362c786cc8da7) (w 0x1682219c4390865 0x2e433145a182ee 0xbce2c582f28cc7 0xc82372c58f1455)) (q (w 0x16240c643218b16 0x12de25b889a831b 0x15f200dc1790035 0x8b434545898962) (w 0x8ac0ed81c08d17 0x3ce02780f28383 0x26c04982170119 0x1edc25987e28127))) (q (q (w 0x1f8c25687da83b7 0x8ae1ff85de842f 0x150208ec4e90239 0x21344b845418696) (w 0x221410984a28bbf 0x78417142138a6a 0x1ec28283ca85c7 0x35406d867680f7)) (q (w 0x26bc22688e881ab 0x15143f0859f087e 0x167c4d584790f7a 0x1b9e3de85450fc2) (w 0x1b9c23d81151051 0x15143f0843f0b3e 0x26ac24d459f8f7a 0x10fc0dd845111d2)))) (q (q (q (w 0x10fe2c6859f0896 0x9f224dc2a91089 0x137c4ca458d81ce 0x1d544d889228b3f) (w 0x1d5414784530f8a 0x1b9e25e8a00851f 0x26d22d3c2910b4d 0x2004537470383ba)) (q (w 0xfec207470b8f06 0x10ec23d89af0e12 0x1bac09381330d4a 0x61c53682310d16) (w 0x1b24027869d0eda 0xa3c3ed84bd0b4e 0x8c6236870b0f6e 0x1bac0af84051359))) (q (q (w 0x1db41168a6d0d4a 0x13c0ee869d0462 0x169c364828f0f6e 0x776236870b0fb6) (w 0x7742c989971245 0x77422987c483bb 0x774236870283bb 0x102c218894883bb)) (q (w 0xa3e11685b08463 0x2612202c4cb0115 0x94413c440f8b32 0x164e0cc87bc8863) (w 0x169e46189810eb9 0x81e10383c908fd 0x33e23380cf08dd 0x1d7a1e4c4530ec1))))) (q (q (q (q (w 0x91c11d45b188a6 0x16c411989728477 0x1242d386b08467 0x1d8423386f10276) (w 0x152428387570466 0x8ce417873d005e 0x8cc3af862912e5 0xf841ad886e8467)) (q (w 0x16bc0aa8830848f 0xd6e260833682ab 0x141e0f788850b81 0x152c3398651019d) (w 0x124358802f032a 0x89c1e482330ed6 0x103a017c2330ed6 0x1dc2024c249099a))) (q (q (w 0xf642a640cf8c62 0x14740f28642832b 0x164a0f2c24905a6 0x14ba113c7c30a86) (w 0x8ce28085791336 0xe621e4c7d7005d 0x8ca1ecc41f0882 0x115c1cc847908ee)) (q (w 0x1c940fe844d0a1e 0x113422b83988467 0x6260568188881f 0x11062258451001d) (w 0x7ca23bc4631275 0x19f441941f38c3a 0x283c05d44798176 0x15361b283868a3b)))) (q (q (q (w 0x7bc17d8885054d 0x164e05c802e854f 0xba2d3c0c1005d 0x1fcc01745b189ce) (w 0x4961ee81248c63 0xe221eec27f005d 0x9a01dc03b005a 0x10144ce467d8a8a)) (q (w 0xe7400180611392 0x1c40454061869a 0x1c1ff839d0b96 0x22001c4530006) (w 0x7aa1a6c44d08ae 0xc1a641eb86c6 0xd362ec802e8007 0xb6016802b04f5))) (q (q (w 0xe1a202c545081d 0xd8400780130676 0xd822e5c4510896 0x121a1b0c8dd0896) (w 0xffc2e583610996 0x112c1d743618882 0xc202836108a2 0x1016265820a86c3)) (q (w 0xe7a220c4090f35 0x139c07445cb81c2 0x5540b3809f14ae 0x16bc48f8437072a) (w 0x1d3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,123708548587653),(2,16980385985),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,876630),(13,574474001627545014367587459225),(16,14765670533),(19,126458199482454),(22,104465953792135),(23,1474612),(24,11678179471),(25,510088727061811315073701036176),(29,936859236566360199),(32,10330568516987066195975),(33,14647043593583743614985),(36,127007553233065),(37,968382232652865668),(44,1040449724913066146),(48,8301998716202987495557),(55,900812294652559497),(56,1040444227354894498),(57,15571148963),(61,8117504253867792375965),(64,940931148534558564588571697184),(65,62870046294216368882516103),(68,69823804974946434722029711),(69,1035945575865442438),(73,515045321926098099812703469702),(80,124259512541331),(81,3568289390562598732611920067987327424508715033),(84,815235104430587928),(87,49183545467200383874201322732220628996),(88,69520835587228885514125462),(93,169333179719709),(100,3209972179399069605907),(103,42540001953666992496906763517642219716),(104,25994340227052891329839108),(106,8265109703064537825376),(107,12148007065),(108,1040432680938971271),(111,1116980129299619960),(113,1040435979473903751),(116,68009973483134876248105092),(118,15504023687),(121,20106723552424035064771149813984206852),(126,2150128559605231334346751075393563),(127,69823804902881143901438114),(128,1261043632543309841),(131,127558852591782),(132,108312969494662),(133,21542936680),(134,1842030525603495980),(137,7674638254518985408648),(141,2398355985746635202568),(142,1711473423597674603),(145,136901949825159),(146,7637807818416556556438),(158,1013416029903364249),(163,7932829618957179732100),(168,1139536063473451095),(169,869295894964723865),(171,1387177408263987241),(180,732891939054826197901163962393),(184,32038895664264827462058000),(185,548888),(186,139104932921569),(190,15369576611),(193,89464348029149190027550728),(196,138550612902012),(198,1139547607271907490),(202,126457260597391),(204,15504023733),(205,810742502202318980),(206,136349710483484),(207,1026919682362613892),(209,563003283292266513),(213,4464548955136492544025),(216,896315842790441113),(217,1035923583082487942),(219,4464580475937112850464),(221,139103322169540),(223,4464580475937247068192),(224,17614096561584327188257083269163991089),(229,8560050449808729710601),(233,77379849678512244976271520),(235,127008962699471),(236,99135754568056224505602065),(237,9298194951023394496617),(238,138555177050236),(239,1153027620096901296),(242,9334921797192333533346),(243,1044958822098583748),(244,126455112196136),(245,1040455222873891012),(246,963857191877664902),(247,102266259734690),(248,11807303351597028188192),(249,8523427206229074116672),(252,1139537711398584407),(253,11806208974137992618001),(254,16980435134),(258,1445711009750097961),(259,138554371768461),(261,1044962120633180246),(263,544992736026787872),(264,968378385838686361),(265,75868876875959185482023074),(266,8597218684474540343433),(267,9298194966416557285481),(268,1139516820946174112),(271,70126147137333933349601433),(275,1117018616032043094),(277,1044962122244104368),(280,125909182669001),(281,77380587548292787557638230),(283,77378373727300121684844689),(285,102266460979345),(286,9445602253386978427037),(287,206716306792489),(289,127008023060630),(291,31435650370187261385113608),(295,1040445876622377156),(297,12886237208),(301,19647332235247981995261984),(304,140754468700333),(309,98966516727943),(310,69521167673658756234920070),(312,16980304035),(327,257511175503508768520681955336),(329,9445602264933595521193),(332,16711983329),(334,3568263527607189246879915393821370851401130001),(335,896320791397974151),(336,3088713),(337,1153060607593291949),(338,75264081897717705106325636),(339,58337607573913975198597274),(341,122105418783588687511167017),(343,1387177408666705956),(344,14362632313),(347,11806208965891655467037),(350,14429741180),(352,2039961),(353,544992731664162824),(355,17614096554156082120668585983056642079),(356,1035946125218226310),(357,1139514621721690274),(358,9445872497402972487837),(363,9334786668309637005398),(364,6014296167251048366201),(365,436893146467737608),(366,544975689837969433),(369,1135012671898640540),(370,1135011022027219100),(374,32040297616812779986280454),(375,16980418748),(376,869295895099048086),(377,16980082861),(378,106115691282594),(382,139102986444988),(384,1711436585125765173),(387,1040429382202810518),(390,1153051260939264176),(393,1040449725517078681),(394,136904567234713),(398,169331569106985),(399,139103590449315),(400,139102113996962),(401,141304223694912),(402,1823994134176776196),(403,89464975092337560468619289),(406,4464440867097980248089),(409,1139547059999326328),(410,80273342496835),(411,127558852550818),(412,66525352976425),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(418,99135754586070623149301765),(419,16980345020),(422,1153027618351874100),(424,900829339633205414),(426,125908712800453),(427,1026932878649892996),(429,127008962519202),(432,1013422079834857593),(438,2398315440155648008200),(440,1040457422366949576),(441,36573843402994766265679903),(442,15436906723),(445,6789203507691837923351),(447,99135754568056224639754248),(448,14905446628855839596585),(450,4787215711312213236697871265726632),(453,8560194582591139094664),(457,136353804386328),(458,1153045213423935648),(459,127006546469026),(460,981902380337037398),(461,15053020595190753755202),(463,923326993851793540),(464,123159665287326),(465,69823915655410877583401122),(466,932334193106534532),(467,1135030266232430748),(468,106114818711702),(469,986377388634980484),(470,1335320),(471,119860593524899),(473,193520556679200),(474,106115624247446),(481,68725986828317),(483,9445872512797410558072),(484,869298643609600052),(486,11806479192865621934111),(488,1153045214430175377),(489,1076480171736342663),(490,1139516820946182196),(492,1139532216122589270),(493,84628017435291377369079833),(494,12953526324),(500,544992731664162838),(503,1135034664748851407),(512,8301940165559205372040),(514,127007083225174),(515,96718677692073663508422681),(519,123709421092950),(520,118210453332121),(529,2150098845719631791801134525636612),(535,5030552625516973389041000359534712),(536,101167217819798),(537,139103053660256),(543,1139537164662710374),(544,123709488210121),(547,89618586804285),(551,14647012049144898576388),(554,1044962122311327879),(565,15385071003414905135145),(570,12987070831176427577376),(571,136353871921272),(572,4611924725152235003912),(575,1135037413527748780),(578,14352044306644888551455),(579,1035908187637710969),(580,136350716846120),(582,544992736294903849),(584,16711950529),(589,1153060606586363965),(590,1116972980930379863),(591,123709152592029),(599,117657945710616),(602,1035953266741813289),(603,99135717629532080812924953),(609,137454121795765),(612,1139532215585407016),(615,7342605876639214878855),(616,123709823656081),(617,1139548160719028412),(626,136902687924377),(627,12953493639),(629,127007083511974),(630,15504023750),(631,9445746396615218012313),(632,11363757354888204820521),(634,117659019452456),(635,1639370194458083372),(636,118211594494087),(643,1017928976185000098),(644,626467786025566774630070681732),(646,12953493654),(648,29319402933491865948987414),(650,29319402933491865881878550),(652,1153060608331235485),(653,136354542321694),(654,4611924726801770946582),(656,1139536614974365892),(658,118211594215559),(659,117661166936136),(661,127558718603397),(662,8707908163813708087502),(672,127008962617545),(678,8560226112736668975239),(680,563000534513254429),(683,140754200109240),(685,37782510824070576615923720),(686,16711983297),(687,7121271970452378763414),(691,250085952787394322802864758806),(695,118210385412126),(697,16980443367),(699,138552827412601),(701,140752589529248),(702,468429891147571241),(704,633883637795466583818462560413),(708,463926291520200745),(710,968378385436033159),(713,1253428),(717,1013430876397641881),(719,16711950537),(720,109413420802182),(723,1089588),(726,11806208975237504294929),(728,12953116724),(729,3481897),(730,1153060606586405021),(731,1787965337157812228),(732,228700566265864),(733,1751958533056086060),(734,2398355985746635202582),(735,20671078453),(736,137454121795771),(737,27984887861),(738,3514653),(739,3547445),(740,3210048738393241862152),(741,7933023278689294532740),(744,3449113),(746,3514649),(747,3547417),(749,3394471154679405584410),(750,262470492037476332793191841836),(751,842274296932122786),(752,3383583),(753,1117012568382709880),(754,77378373727307818400456857),(755,42540407606811430260952449279627378845),(756,801735302813237312),(757,97867676246166),(758,2039989),(759,7564047874715941011591),(761,113810326364294),(762,9445602261633315627165),(763,3547433),(764,14352044320389790793794),(765,14942340130748496445506),(766,14610298723676822274079),(767,196264973246472),(768,76170222544800059650179104),(769,127008962584740),(771,17247993920),(772,17614096554156082120596519043035627536),(773,23689920565),(774,3121461),(777,25300475940),(778,10537345076),(779,563003284097843229),(780,4612172442925433061408),(781,118210922348574),(782,1040457422635385037),(783,17181909145),(787,3547457),(788,2040039),(789,14428954654),(790,7785431311701242953865),(791,257506036793998641153001570312),(792,104465953898548),(793,105015374389413),(794,3514697),(796,1585335794821242909),(797,14610298737421724516418),(798,80273342496875),(799,756685010740740136),(800,9445602264933595324561),(801,106115355779234),(802,1026900988382969956),(803,3383639),(804,900800198816596040),(805,864771401797632064),(807,2072781),(808,3514721),(809,1134987379439861884),(811,3416421),(812,16711688376),(815,963850593599782998),(817,12147802136),(818,1035908187637710950),(819,1585335794820947993),(820,684627416702812184),(822,118209849376915),(823,2629913),(824,69822882403525879189782660),(827,1008886589873487968),(828,118207567437959),(829,12147802140),(830,15436791929),(832,657604719426961424),(836,123708817023136),(839,58488567378209362339718681320772436000),(841,106114818891945),(842,1387164214594281513),(846,17181909173),(848,106114013405334),(853,1337624618693206057),(858,869295895300292768),(859,1134992872366907445),(866,1071986468787191953),(870,16980238529),(871,1026935627428962436),(873,1117016417478754424),(875,711652310518341665),(876,1026930674324283433),(882,139103724642466),(883,89464237222577361335427080),(886,711649014467035166),(890,981897982155882520),(891,12349366422),(895,140754267127983),(898,32947139744644019507281964),(903,9150490359409638965264),(907,20251647521559262446026768),(908,1878056573977665577),(909,1013429776953188487),(910,1117012568181407864),(913,1035937876733272169),(916,900803498021822473),(917,1026930677142986857),(921,76170591758966841065111705),(924,1585320400450560032),(936,12752191651),(941,1116976830361927800),(948,15504023718),(952,9445804950009323200717),(963,139103322087625),(964,1153060608801079458),(965,828760199515095190),(966,1585320400047562769),(967,4464580475937247166496),(969,1153051262482514089),(971,8412616104406569263134),(972,125908511482057),(973,123709152665801),(975,9298185943824139755625),(977,1116972980930379896),(985,129757876101316),(1003,869298644079460514),(1007,869298643609600157),(1013,8781690634858912858263),(1016,154487894016032),(1018,3416445),(1019,563003285909766176),(1020,1071984270166614182),(1021,16711950517),(1023,139104932954332),(1025,9150310206077084893214),(1026,11806353092076257116189),(1027,141295566651456),(1028,139104932823228),(1030,16980582632),(1033,140754267463870),(1035,101167016435862),(1036,1153060609606656188),(1037,8707894651363880632489),(1038,101709120864280),(1040,3579082717203660242976),(1043,140754468831420),(1045,8486529217774857560160),(1047,2039977),(1050,9445602264933595545769),(1051,7933005284632488460420),(1053,138552894521374),(1054,136904834859108),(1055,105015844151461),(1056,3416373),(1059,18858082357),(1062,12819202210),(1063,2398346974700163596320),(1064,3449209),(1065,127008761258182),(1067,8264974595073636040744),(1068,25568968757),(1069,68725986730013),(1072,1711436584387575837),(1073,968375085693083784),(1074,1044961022799585444),(1075,127557107785864),(1076,563003283292323869),(1077,70126220951341722898841734),(1078,2040040),(1080,136354877866071),(1081,208923115102268),(1082,9335097462319832735945),(1083,13134545706772720951337),(1084,10939580516),(1086,860223266982633504),(1088,1153052362061512877),(1089,1711436585125814325),(1091,1139516821281816738),(1092,13423403159),(1094,436899743537504264),(1097,1585320400047513617),(1098,139101174472866),(1099,103366442524836),(1102,1013416031178473632),(1104,756683907134595081),(1105,3579082725447983898632),(1106,136901949825174),(1107,864776896871931929),(1109,846822926480880858502045941847),(1110,3579060201952221798408),(1111,6530440169056456876054),(1112,140754468847806),(1113,1121513967375269952),(1114,18858024996),(1117,89464237222577360865640456),(1118,270245116848054294),(1119,7895909093815544889397),(1120,16711950520),(1121,3579082721600297238553),(1122,28723085365),(1124,126458200121478),(1127,1153052362061488304),(1128,815237304728928284),(1129,163279624413192),(1130,963859941059395735),(1131,1135026966690889852),(1132,15504023721),(1135,14430027926),(1136,1117010915222388856),(1137,1153060609606852828),(1138,16644882519),(1140,1035947774888738918),(1142,109413756452999),(1143,9482594843267664363655),(1144,127558852845743),(1145,127006546501801),(1147,127006881947814),(1148,981897982156013608),(1150,1585320401322631193),(1151,102266461036706),(1152,16980418780),(1153,139103389237435),(1154,1040435979876712623),(1156,106115221569702),(1157,1035937873579024425),(1159,6198808639032118452264),(1160,9445804949457486725286),(1161,1153060608666992797),(1164,563003283292291101),(1165,139104194404542),(1166,125906699329705),(1167,123708548587677),(1170,3579028678404768792601),(1171,140753461821619),(1173,3210003713942310084633),(1174,9298194926832661831741),(1175,846777897163571333),(1176,125907840344228),(1177,8486470663288422318214),(1178,1261043631738003478),(1179,563003283762044957),(1180,1062977070912282788),(1183,16711983288),(1184,136354475016279),(1185,136354475982944),(1187,14765711556),(1188,125908847050953),(1189,1035925232349929606),(1190,14430027911),(1191,1126026915805282482),(1192,3578961113414436593686),(1193,11806208975238309601309),(1194,702645111263600673),(1195,1116979028244332664),(1196,16711442534),(1197,1153027620096835753),(1199,123159664599136),(1201,968379483134885918),(1203,7932996253789706584092),(1205,138553901154425),(1210,9445872513899807908013),(1213,711654512695975969),(1214,118211594543254),(1215,1135025313731870844),(1216,2040009),(1217,1261030437799796741),(1220,9445872513898734149794),(1222,196266852524068),(1223,563000535318700068),(1224,1585320401322909727),(1226,16712007905),(1228,1139538264443338916),(1229,105016045478050),(1231,169329153187869),(1232,139102650998985),(1233,1044948926493917320),(1234,8560329692229227577479),(1235,9445804952206936891567),(1241,139104932405401),(1242,17181909193),(1243,16980582601),(1245,62871706577752443885592712),(1246,7563957791726800871560),(1247,2040001),(1248,125908847091913),(1249,70126147096801536703266948),(1251,14698561732),(1255,869298644079419554),(1256,16980582569),(1257,4612122918173140230176),(1258,139103859122338),(1261,16711688345),(1262,4464580495728322191401),(1263,544991084275998761),(1265,10330568530181138620424),(1267,756691058054692904),(1268,8781695141205238923414),(1269,1026930677478531177),(1271,1008926177124515936),(1273,70126184003803232857030790),(1274,1117016417478353016),(1276,65894242622850078675615876),(1277,1117016416337518712),(1278,1139536614974202025),(1279,1157562008867749952),(1281,136353133355128),(1282,968375086901149849),(1284,139100905816221),(1285,136354543009912),(1288,7342632901535245418628),(1290,1153045214430601376),(1291,8486204919017993150497),(1295,1261048032200433681),(1296,89464347903048400192700433),(1297,140754468593854),(1298,36573843402994766265679897),(1299,139104127606946),(1300,169876224393224),(1302,117661167575174),(1303,8412471985919958523928),(1305,9150296695277598482455),(1306,981897982156275784),(1307,2213847999418753818632),(1309,128108607766600),(1310,8486529178192438960152),(1311,138001461330070),(1312,8264843959344669401113),(1313,8412417925680926089244),(1314,1035953269560516713),(1315,1035953272043544681),(1316,124809201172684),(1318,3726571094801937334297),(1319,136349643104280),(1320,123155571064928),(1321,16980385952),(1323,810733705035440260),(1324,16980336836),(1326,1481739806769061929),(1327,9150485859658302169097),(1329,2040037),(1330,1035908187637710935),(1332,31133049917325893372657672),(1334,30527775260712291088408584),(1336,9445602264932789985425),(1338,1031438677367398553),(1340,8486403099393105141824),(1341,65894242622850079749456006),(1343,8486403077402872586264),(1345,1044949476249731207),(1347,119860794826885),(1348,126458870366295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1434061840d0f35 0x3a448f839502ce 0x16bc00183610882 0x150c3d740038a4e) (w 0xe229800281d3 0x16640aac1d3066d 0x1eda0e9c2890e42 0x1b6c17d81fd0346)) (q (w 0xbc0b1869702b2 0xc3d581d30172 0x2fc017416381d2 0xbec0fe80e88347) (w 0xd86143883483a7 0x1c842a1835b0f5d 0x176616189eb0883 0x1d1439486b9026a))) (q (q (w 0x1ca40a485d88d17 0xd843a286410d2e 0x10b436d86b905f6 0xd863d581d30f6e) (w 0x12ac39188f113d5 0x6d439482c30bb3 0x1d1408a823c8d4b 0x1b6c39087df0d4a)) (q (w 0x5240e987b7085a 0x45635c87ab0d2e 0x1d143d689eb13b9 0x4541b046978882) (w 0x57411e8696822b 0x1c841b082a9022a 0x74c3db842d0db6 0x166400187ab02c6)))) (q (q (q (w 0x4d42ec820e822b 0x1f7c2cc864086c3 0xbec39083610d16 0x186c29343618d72) (w 0x58c00187ab06c2 0x13342f34115822a 0x11043d7859912b6 0x45412487210a86)) (q (w 0x74c3db885b0db6 0x1fda08ac0030f56 0x5b4126832b0552 0x166435a850d0242) (w 0x1b6c0a0842d04fe 0x1edc08a802f017e 0x58c35c82fb03a6 0x2fe00187210f56))) (q (q (w 0x252a05cc0b90d91 0x4561958293072e 0x2541d0805d0b95 0x14bc26b820708fe) (w 0x3dc0b684030a62 0x166435a850d0242 0x190c16782d104fe 0x87410d81ad058a)) (q (w 0x9fc48481790fae 0x1d4408a405d84a2 0xbec2cc84e71212 0x9fc05f800300ba) (w 0x77a02ec02f04a2 0xf542d282d303ca 0x176017827f00ba 0x1eea05fc5450f79))))) (q (q (q (q (w 0x7743e840f78a8a 0x58e3068882822b 0x1b520d6c3fb08f5 0xae408641d38166) (w 0x77609081ec821b 0x1a3a0efc2f71209 0xf3418d8229044a 0x1c642dc41e58276)) (q (w 0x401741ed809e 0x81e06685148003 0x13c0c388b501e1 0x86e05986e081e3) (w 0x1dda10ec0b30da1 0x7e43d4427f937e 0x1c642e742938f6e 0x210415742c5856a))) (q (q (w 0xb4e42c856c85a3 0x17543fa86250101 0xe3a040c2b90b9e 0xae61c684a707a6) (w 0x29ea17bc0b30dbd 0xd861f983eb0e36 0x1d521c7c00913f1 0xdc15c43a1921e)) (q (w 0xe8439f42b98056 0x6b60af81ac8743 0x9721c7c00f071d 0x6b20b1c2b502c6) (w 0x22841bf41ad887a 0x13242ba437f8d1a 0xf562a3874687a7 0x23e20f4c62903d1)))) (q (q (q (w 0x7a43a343eb88ba 0xa5614a86b483d3 0x9a2094c1290a39 0x251a0cbc197059e) (w 0x9344dd426986aa 0x26fc24442cf82ba 0x3be22780ee87e7 0xfee25583370e45)) (q (w 0x4d4097821d0d5d 0x145c439852e843b 0x1b4432082a90fbe 0x9342cc870d085a) (w 0xf4e44a83d2887b 0x10f43aa85590d9a 0x87423983df0b32 0x1fd417d878d0d1a))) (q (q (w 0x152c33986510cd6 0x1d4c3a2870d07f6 0x119c27a421d937e 0x87437789bf0ea6) (w 0x163c38683d2843b 0x268447c43d38ab2 0x1d4c36684f508ba 0x2f44f3443d937e)) (q (w 0x11ee20484f90883 0x10b436883f30e8e 0x87610e843d0eaa 0x152c339865111f9) (w 0x8da1f9c9bf0ea6 0x5643c6868d0b32 0xc3c1f986af103a 0x152c3398651043a)))))) (q (q (q (q (q (w 0x11ec3a2870d07f6 0x1bba10ec9bf0ea6 0x87610e823788ce 0x18fa1e9c6cd07a5) (w 0xed427380e10182 0x1d5417d885b005e 0x30610e86d107a6 0x13d210ec92f005d)) (q (w 0x3064df87530182 0x1d4c1dac45309e9 0x3060608749137e 0x3ba1e9c4530e91) (w 0x97c01740ef808e 0x118c32783ea87e7 0xb9c09183f287d7 0xd3c10f43118622))) (q (q (w 0x8ae265822a843f 0x158c1d082b50345 0x25f447c43f38e7e 0x269c2c343fb88ba) (w 0x182c4c8443d8a2e 0x101c188831a88ff 0xc4609d86270b8e 0x18ec089844f115d)) (q (w 0x195439c834506fe 0xd640ca83110c6e 0x2ac46f82150c7e 0x251c36886cf0096) (w 0x1094213842d0042 0x187c01786af08fe 0xfcc377813b0bda 0x13543a284670e96)))) (q (q (q (w 0x153c20489b50956 0x1c343a787410b22 0xec44df873f0c52 0x18a43a683d50eaa) (w 0x10e02180f48097 0x18e2089c2b5108d 0x112210ac5c30c9a 0x18fc05e802108ba)) (q (w 0x1024236809f01ce 0x12c20483fb0096 0x27e452802e8097 0x1fda025c04b03d1) (w 0x169415141e9884e 0x63e0c7802e8547 0x30a142c285005d 0x29401740c384b2))) (q (q (w 0x2b6056802e814b 0xba05ac0b5005d 0x99c017426584ca 0xa06140802e84cf) (w 0xba141c283005d 0x964170425184a2 0x64e0c9802e85c3 0x66a14dc2590535)) (q (w 0x9640cf419b84b2 0xc4644b802e833f 0xba1a2c50d005d 0xb2c01740d781ae) (w 0xb9612c82e48597 0xba1bfc67b005d 0x9644e141238246 0xfee4e7802e87e7))))) (q (q (q (q (w 0xba23fc8f3005d 0x247401740a98152 0x132644e802e8913 0x1422273c8d1005d) (w 0x27f401744f584b2 0x7e612c81f88a13 0xba0c6c18d005d 0x964152450d8d3a)) (q (w 0x145612c8a56854b 0xba261c4c3005d 0x1fec01741998332 0x47612c811c8a3b) (w 0xe122b6c2590bdd 0x198c017438584b2 0x9ae12c826a8aeb 0xba0d8c1b1005d))) (q (q (w 0x89c01744318862 0x2e605c802e844f 0xa4a0c4c189005d 0xa54017429384b2) (w 0xbe0cb802e852b 0x19f20cbc259043d 0x16fc320421f88fe 0x1bec16e81310d32)) (q (w 0x4f435d82fb08b6 0x16bc0b0823d0e8e 0x1c942a586750b8e 0x2ec36e41318006) (w 0x19d42e380050f8a 0xe8a05dc1310a96 0x1ef43a387bb050e 0x1c9425984bf0972)))) (q (q (q (w 0x2ee00180bb06ee 0x1aec16e821f0e8d 0x2ec264812702ce 0x22ca001c7250006) (w 0xc3dc40bb861e 0x4c424887c28263 0xab408641318f72 0xe2401588de821b)) (q (w 0x87e05e8956827b 0x8f605e80ab073d 0x1de212cc1990001 0x18a43c084b903e6) (w 0x13f426b848e83e7 0x16644ad42ad8696 0xedc27b43a38492 0xad42b58883076f))) (q (q (w 0x166411c832a88ff 0x135c54383908473 0x13de05986dc8993 0x2ee3e180bb0cb1) (w 0x1f0a2c7c9b50f51 0xa4449f45b98582 0xc040c383b68b7f 0x19d42e381d5055e)) (q (w 0x18020eac66b0fea 0x49c0ac832b0552 0x1c940aa839703fa 0xa2417d81310b32) (w 0x4c63ba85b90cfa 0x1f7c0aac8bf0f89 0x19f20acc725110e 0x194444943018a1e))))))) (q (q (q (q (q (q (w 0x1ea432086730d32 0x12ac26586dd0a96 0x96419b815910b6 0xc0448d87c5004e) (w 0x1d1c17d85990e4a 0x28fa013c7b90d76 0x6bc26584a91112 0x14d42a187bd066e)) (q (w 0x1c9401385170b0e 0xbec00181310b32 0x249c34940278eea 0xe8c1fd81590a2e) (w 0xc17d87b9004e 0x2ec3ba85990e4a 0xd942f940038eea 0x29c316834f0712))) (q (q (w 0xec0d8402782fa 0x131420480270116 0x18b41a783890722 0x22a05dc0a702fa) (w 0x104c1c2850b099e 0xe3c045803b0176 0xe441c484c5004e 0x14ec29f834f14ea)) (q (w 0x5f431684090816 0x5fc4344027814e 0xb4c27984950077 0x1f3c37482bf085a) (w 0x2dc1f984db0fda 0x9c1b0853b069e 0x2ee053840b02fa 0x178a098c3bb0891)))) (q (q (q (w 0x566013840b09ca 0x2ee0ac80b30175 0xe3a0acc3cf0011 0x102c01383bb07da) (w 0xafc2e141b1814e 0x65c262867c85a7 0x2ee05d84090362 0xe341de83cf071d)) (q (w 0x14ec1a784dd1036 0x29c0be862d0816 0x21d40ac4197804e 0x135c29d838d07e6) (w 0x9c316834f0176 0x65c053840b02fa 0xb4c3e240278b26 0x13144d240bb8dba))) (q (q (w 0xe1c02a833c82b3 0x1a415241978722 0xcf43d18341071a 0xd3c2c980a702fa) (w 0x16e20d8c4d7016e 0xe341b4831511ca 0x135c0d8805502b2 0xda433e41b1869e)) (q (w 0x135c02a8159071a 0x13d202ac34f0362 0xd041c6844900d2 0xffc02a833d0756) (w 0x2dc26b81970776 0x9c2c980b31292 0x9e1a7817d014e 0x112452484fb0a59))))) (q (q (q (q (w 0xffc1f6841f00ab 0x135c1a783870776 0x10842d0894e82b3 0x150422481978816) (w 0x6c61d3808b0c06 0x1b02152c5430dc5 0x296402a43018a86 0x1e6426b834f1342)) (q (w 0xa9442d896b062b 0x19f21b0c46d06ce 0xd840aa84fb0f66 0x5560ac834f0a8a) (w 0x5621b0c43912bd 0x6c60aa83610362 0xd3c1cc81eb0cf9 0x6c421b85450462))) (q (q (w 0x7ae2a187c88363 0x5540d8845306ce 0xec498415582b2 0x114c18a841f0892) (w 0x26043f686e90f9e 0xee0aa8453062a 0x6c61ce85410115 0x8c601d88c902b1)) (q (w 0xd8c369819700a9 0x5640d884d70462 0x23220aac03b02aa 0xec0ac81550c06) (w 0x13ec2ce852882ab 0xe0c1eb859f074e 0x55431489f30116 0x135c1a781590076)))) (q (q (q (w 0x30a01dc02704d6 0x105429d840d0a56 0x135c013834f0076 0x15c4d1800e8077) (w 0x102c1f9833f055a 0x105405e80ab0a76 0xec26b834f02fa 0x3c1f6854c80af)) (q (w 0x56624387a282ab 0x7140e18557094e 0x100c28f852300d6 0xe341c38865091e) (w 0x5f4055833d0682 0x110c21a8155004e 0xd3c26b803b00ae 0x1ac00c84c880d7))) (q (q (w 0xd3c01d8057086a 0x15202bc1a30077 0xcfc1c3841507fe 0x5f419e839f074a) (w 0xd3c01d80ad09ae 0xfd4541405580ae 0x169c1a7805502aa 0x271a01dc4d70076)) (q (w 0xee1a7803b0816 0xe3a02ac5450db9 0xa7a02bc40d0816 0x166437f406b8072) (w 0x5f6426858682ab 0x23920cbc5470f85 0x26220d8c7ed03f2 0x6320e1c5590afe)))))) (q (q (q (q (q (w 0x21843a4418d850a 0x30439f82b5076a 0x11ec39c8744838b 0x7d421584270bba) (w 0xc5c10688830ad6 0x1d3c09d83cd0636 0x1d1c1da87490e82 0x30439f82b50a8a)) (q (w 0x193431081c50da2 0x8c62a28747046e 0x120c27989390e95 0x974441874d02fe) (w 0xad42a585430956 0x8c442080c10e7e 0xc6c0fa88828463 0x1d3c34741f5856a))) (q (q (w 0xad418d820d0e82 0x1d240a581f5080e 0x8da12ec0c10e7e 0x8ba11bc73f079a) (w 0x11cc1d981c107c6 0x16ec12e860503d2 0xc6c10681f5046e 0x2cc357814b080e)) (q (w 0x19d433986270ca2 0xad40e286d10462 0x1d043a780c10e7e 0x15143a383b50e92) (w 0x152c15081d88383 0x7060e081a2838b 0x70436883a110c1 0x158c1da87490182)))) (q (q (q (w 0x3041e1873e8383 0x1102060c3b50e92 0x152c23d89eb01da 0x30436885430e9a) (w 0x1d1c0e0867f10a2 0xfac3aa40c18a8a 0x3062a287470182 0x1d4c1f5804b07a5)) (q (w 0x18a43a683d50182 0x542025c0c10ea6 0x16744db854f09aa 0x23c048831a8183) (w 0x1c7431488e8811f 0x12cc01d86b88123 0x1ae20e0c499147a 0x18620ecc6bf0972))) (q (q (w 0x12a118c2bb025a 0xd9c25742378912 0x12e40d488f70d72 0x12a12ec6bf145e) (w 0xec46c86b9097e 0x704360425d84ba 0x68c35341c184ba 0x13cc36286bc84bb)) (q (w 0x8ec12e82310c2e 0xc1417d86b305ce 0x143c18586a90d5a 0xfd444042318602) (w 0x118c22e857f0dea 0x143c356884d0996 0x12c026828e853f 0x16b2147c1a10352))))) (q (q (q (q (w 0xa040e4410b8216 0x12c26688ff031e 0xa7c35c828f0216 0x1aec1188683026e) (w 0xbec35982e70a8a 0x213418586a9060a 0x42e18081c10d5a 0x1aec1b984530d79)) (q (w 0x70408582b50a8a 0x1acc173830b0d52 0x27540ba410b85f6 0x1c9450441378e4a) (w 0x13c3dd8a6d0dba 0x135400084df0f52 0x1ee42a485b90d76 0x1b742228809026e))) (q (q (w 0x137c3d4804f14da 0x1eec09b87b90002 0x15242dc86bb09aa 0x5d60228a36826f) (w 0x12a09bc1371019 0x4de001813713a2 0x8ca0e0c30f0005 0x294c2dc867d0b46)) (q (w 0x7460e8804a8463 0x1a6a0c9c1930095 0x25ec37e86df0256 0x14e029804a8467) (w 0x36e06d85250d41 0x29c07583ad028e 0xa7e2088146851f 0x14c20e6c1cd0095)))) (q (q (q (w 0x143c1b88397079e 0xa86260859909da 0x75c26088cf13dd 0xef423189ee83af) (w 0x1c9c1cb87930092 0xf22024c59908ba 0x77e1ee832b03be 0xcc413b80dd02d9)) (q (w 0xa2451b86bc855b 0xaa416a8233055a 0x82400f819e8467 0xff434d804d0466) (w 0x61c282852f077e 0x9f20cfc7c70096 0x67c28381af0fd6 0x14d429b853903be))) (q (q (w 0x1eac1cb81d70b0e 0x12423189ef00e2 0x1c9c287859908ba 0x2502024c2fb08ce) (w 0x12602487b90c52 0x8420cfc64f13dd 0x140c4ba41d78512 0x15c48181ee83bf)) (q (w 0x7f4280851706ea 0x8ce30a84e68423 0x2a618581230151 0x2a43638467095d) (w 0x51409d82330dae 0x2a422d86bc8153 0x1aa4096825c8153 0x1b2a054c5930152)))))))) (q (q (q (q (q (q (q (w 0x2a409f813308b6 0x119c4a142338346 0x8cc37e830b013e 0x27e05481330296) (w 0x1b2c07285470db9 0x4fc04f81a30dc6 0x1ba204fc0a90266 0x27c314813f00aa)) (q (w 0x15604f86290726 0x1b5c37e81330d79 0x51409d86ca8153 0x255452086bc8467) (w 0x9f4229805484fb 0x4b437640558346 0x185405a80a5002a 0x15406b828301b2))) (q (q (w 0x1b1a02ac251013e 0x20a04fc7070266 0xce43c2408380ee 0x2d62ac8818814b) (w 0x54406bc9d10e6d 0x297425b40d98a8a 0x147441789590096 0x127438a844704a6)) (q (w 0x191406c86530686 0xd24324833b06a6 0x235206cc4530cbe 0xc3c2cd85e908b6) (w 0x78c1e083b901b2 0x114c19d817902f6 0x115c22683ae81b3 0x1cda06cc0d90676)))) (q (q (q (w 0xb5c39d412d936e 0x82c522417b8676 0xdf20f1c4ab0e56 0xcb431a804b0396) (w 0x7141ac86730d02 0xd0c1a084a50a96 0x19dc19d81790212 0x7dc0b8410981b2)) (q (w 0x122c157816909e2 0x171c32b8719064e 0x19d433581870bee 0x12c11f8001038a) (w 0x10143248109099a 0x5ec32283430c7a 0xcec0f180d90cee 0x111c1314109890e))) (q (q (w 0x196c4df85c70e2a 0x12c0008877030e 0x36433b8343105e 0x1cdc31486650c8a) (w 0xcec15e833b0212 0xa7c12940d98cbe 0xcec32f80d90d5a 0x2992084c54501b3)) (q (w 0x42439b81718c52 0x197a06cc0d90676 0x298c06c410982e2 0x5ee2a1887882f3) (w 0x1e8c06c833b0902 0x4b40a840d982f2 0x36418f865f0562 0x35a096c65304e2))))) (q (q (q (q (w 0x35e096865305b2 0x22c41778211104d 0x15640ef82f5112a 0x194c2d280d7074a) (w 0x546000804a825b 0x5e62a281470cbd 0x3020a3c0d7028d 0x197c2a2871d1366)) (q (w 0xe7c1d583a5028e 0x242060c65301ae 0xe941d585450a8e 0x30a048c0d7073e) (w 0x5440a3c415088a 0x16742a784d509c2 0xb742908a3482a3 0xb6a0e2c14b0002))) (q (q (w 0x19c41c3803f07be 0x12b425c88e9146a 0x1424322820f0956 0x105421281c50096) (w 0xeac1d2833d0682 0x5443d1814b073e 0x35c19f80c10cd2 0x4b432581bb0cee)) (q (w 0x24432f865301b2 0x194c06c80c1028e 0x12a048c0d7067e 0x4406b40c189c6) (w 0x4b631489fe81af 0x18720a3c453081d 0xff41674151873a 0x71617f82388377)))) (q (q (q (w 0x5a20aac2ff02a9 0x1bdc2af4169897a 0x77e27487048397 0xca0f1c2b50b85) (w 0x138402540338606 0x83e120804a83ef 0x12a0c8c1910095 0x924025418f831e)) (q (w 0x8e626c804a8423 0x12a120c4c70095 0xa5c0254249899a 0x9f6143804a84e3) (w 0x12a125c24b0095 0x19c0254235846a 0x1a6034804a80cf 0x12a02fc05f0095))) (q (q (w 0xa34025405b80b6 0xa06140804a8507 0x12a0d2c1a50095 0x18c02541a98352) (w 0x69e0d3804a80c7 0x12a0e4c1c90095 0x73c02541c7838e 0x6ce0da81b28097)) (q (w 0x1ba0cdc1b50335 0x6d4036406f836a 0x6d60da829a80db 0x11ba0e7c49f0185) (w 0x13040ac4287884e 0xcf4276415989aa 0xa5e01d8648851b 0x124a146c28d090d)))))) (q (q (q (q (q (w 0x58c325429b8326 0xa6c2a780910b56 0x124c0bf848f09e6 0x3641a0828d0f46) (w 0x99c2aa416382b2 0x124c10081630336 0xd0414687a3091e 0x66a0acc15901b2)) (q (w 0x58e24784930402 0xe32100c1a90949 0x1094451428d80d2 0xa6e19f80d9082a) (w 0x19e06080670715 0xe1c01f83df0535 0x19c3408149071a 0x79c4f7828d0cd2))) (q (q (w 0xcf406c86490182 0x19e1d283ab073e 0x197a0f3c2390925 0x249c13a428d8a8a) (w 0xa7e14f865e8537 0x12ec25f82970c89 0xa7c1298178852f 0x1cca0bcc54501d6)) (q (w 0x158c06c82911182 0xeb41d5839f067e 0x5e43d1809101d6 0x58e26a816282f3) (w 0x143c039833d0941 0x7dc43640738682 0x156c4df864a84a7 0x21b426f8649009e)))) (q (q (q (w 0x94c0b18645030e 0x244061849f0cee 0x5e4334834101b2 0xb743d141638812) (w 0xa460bc866902c6 0x1c64235856508dd 0xa44324803b0c8a 0x152c33586730ca2)) (q (w 0x58c3d18091052e 0x30410584868523 0x1e8c20b864900ce 0x9ea033c29102c6) (w 0xbe4105c1a904fa 0x113c2a186ed0cca 0x19a431e83350c76 0x1ce214fc0c502f2))) (q (q (w 0x12e42a586730ca2 0xab60b187a300ce 0x19442378427053d 0x2441f4854b0ce6) (w 0xab425c81790cd2 0x58c3d180670522 0x194423a86130316 0x19c25c854b0ce6)) (q (w 0x19e04881630f46 0x19140f3817702b1 0xd0406c829100ce 0x19140bd815880cf) (w 0x12320bdc1630f46 0x5ec0b187a3052e 0xca40d287de82f7 0x39417c86f704f6))))) (q (q (q (q (w 0x524340824d04fa 0x5409381350dda 0x192c0bd806710b6 0x560bc86690122) (w 0x121c033c24900e5 0x1e8c00a814b0522 0x560bc866902c6 0x5e420480d9039d)) (q (w 0x42400ac0150cee 0x5600a865f093a 0x844039c27d0661 0x4260b887a28123) (w 0x124a0b1c2530f45 0x3640ac84d502ee 0x19da06cc7a30682 0x19a414288c10002))) (q (q (w 0x42400a87a302f2 0x19a06cc0d902c6 0x105c2a1866504b2 0x5e4334801501b2) (w 0x36414684530cee 0x6a41b584ea8213 0x1e7c3b481da82b3 0x25fa0b8c03b02c7)) (q (w 0x164121838d00c6 0x58c39d857706ce 0x5c43ed84bb042e 0x58e1418a0480b3) (w 0x1620b8c1a70211 0x152c0dc84ab0352 0x188433580f50636 0x1f8c30888410baa)))) (q (q (q (w 0xacc09f8543133e 0x83c11a81ee80b3 0x102427c821e827f 0x5e62c585b482ef) (w 0x5ee0d4827d1211 0x62e27e8353092d 0x6e622d8a330b91 0xa604d8029012d)) (q (w 0xf2c0ff801d0335 0xfe427e801d892a 0x6600c806c812f 0x1b605e80ab0211) (w 0x9ea04dc191038d 0x2c20e7c1a701ce 0x2c620488df12fa 0x6ca039c2fb00e5))) (q (q (w 0x79e33682770612 0x19620ffc0b30d79 0x18a4544421f84e2 0xbf42318432846b) (w 0xafc15987d10eee 0x37405842718552 0xa362a387b88163 0x2dc52880d511dd)) (q (w 0x1f2414685530812 0x3563e788570c52 0x21f2146c3fd0129 0x29442c981cf04e2) (w 0x7aa138c6df0506 0x102406d40498092 0xa3e204828e81b7 0x58c0258255027d))))))) (q (q (q (q (q (q (w 0x253406c41638506 0xff404142919422 0xa5e20489328107 0x18a4204867904d9) (w 0xab60158678853f 0x79e12b80e103cd 0x3ee07d805314a1 0x9ec13c86330095)) (q (w 0x9ec0d281ee8563 0xaf63c5884d04aa 0x12a11ac2351281 0xea2025c1a90492) (w 0x98a167c0d304ae 0xec3d542d79452 0xb663e4882b0966 0x6ca177c3f10619))) (q (q (w 0x9142ef81cb006e 0xcac0e282110c86 0xeec21e403785f6 0x140405a85710596) (w 0x11744af40b58ab2 0x1f444af8463033e 0x1c00680d6833f 0x72e13e803681af)) (q (w 0x91617d827d039d 0x35c038845d11ad 0x1edc231896b0597 0x4d446981bc85fb) (w 0x61c36481a1009e 0x12fc1a283a9147e 0x14e406b835b0fb6 0x6f628782fb0b0e)))) (q (q (q (w 0x4d417fc1a10acd 0x106c364891104b2 0x20ec0de80c501ba 0x35c17d835b0fb6) (w 0xbf44b5850f082e 0x161c28781b281af 0x3741d4853902aa 0x7220dec2fb03ae)) (q (w 0x69414d41d7831e 0xec0ed42598a2e 0xb940e24217842e 0x8241df852e838b) (w 0x8c0cd42098a0a 0x13fc10785328047 0x64c24b419b8472 0x25c0cd429b8472))) (q (q (w 0xf2c2c9853b00fa 0xf441aa84fd082a 0x15ec0ad83f9016e 0xd5427e829a80fb) (w 0x66e2608770812f 0x1602109c8810425 0x24084429b82c2 0x14ba004c013001e)) (q (w 0x52007c3f90a0a 0x4e0088007001a 0x1144225857b0011 0x21c05e801485cb) (w 0xa6c28981af0442 0x4e17c80130156 0xe5422b844d0011 0x14c02f8014810f))))) (q (q (q (q (w 0xac40c8817080bf 0x69c073843082e3 0x8d43dc40e78502 0x8d608e87e88323) (w 0x1baa158c28310c5 0x2202cc6c900b2 0x21400442fd8a02 0xaf40b881d0810b)) (q (w 0x72c12c87de82e3 0x117400441d185f6 0x5e623181790607 0xc26139899b038d) (w 0x1a416780dd02e1 0x4fc025406984fa 0x9d4069830500be 0x6a43fc828313d2))) (q (q (w 0x3a025c50f0492 0x14d40be8147041e 0x92428781a90946 0x14f410040d38b2e) (w 0xe4435417182f6 0x6a417d827b02e2 0xe60bd853d04fa 0x5c622e84630011)) (q (w 0x118c2c580b50605 0x9244678170816b 0x5c610885990a1e 0xc14426813f03ad) (w 0x94414081a904ea 0xaac3c7417b8492 0xc940f885fd037e 0x11431385c70b6e)))) (q (q (q (w 0xb0c33a80c70196 0x11609a854b07d2 0x32e2b781350d65 0x6da0bec2fb14e1) (w 0x6fe159819f028a 0x204c11584cb0425 0x75e1ff85970a1e 0x1b82100c0490eed)) (q (w 0x51a109c7db02f2 0xba434741ad835a 0x3c4cd85788557 0x289c3c484390012) (w 0x143c2cb845703fa 0x66c00442cf889a 0x66e2878597089a 0x259a058c2830161))) (q (q (w 0x194431c43038a86 0x34084430d8ce6 0x20da003c011000e 0x3600380bd0156) (w 0x3442d8a430dc5 0x1ce2cc80728023 0x4220c4c0e70311 0x252070c0e10b4e)) (q (w 0xc34353431580b6 0x216c18143178d66 0xc9e006896b063f 0x432079c98301e5) (w 0xe040db831905d6 0xf3439c839b0bf6 0x19d431384bf050e 0x8fc339865108ea)))))) (q (q (q (q (q (w 0x2c40d4827a821b 0x22058c28301ba 0x118c22e83198c9e 0xdcc05986b68653) (w 0x2c402582e703b6 0xca422987d11076 0x19a0edc00706ee 0x41c1b780bd0156)) (q (w 0x1644b582490352 0x25aa033c32903b6 0xca4033878302e2 0x19c194818880cf) (w 0x626229804880cf 0x1fd432881f50d1d 0x19cc17582e90c4e 0x152c1b986750cd6))) (q (q (w 0x2cc08541db856a 0x115453f41cf839e 0x2a40ed43298956 0x163429e8329065b) (w 0x73c141881d0216 0xddc2338453034e 0x5cc20b801700ce 0x1c02582c88217)) (q (w 0x29fc0a881d88653 0xca4359832d03b3 0x119c229810b065b 0xddc231845d0012) (w 0x5cc20b801700ce 0x76c48c86d48217 0x76402981628663 0x118c22e80090956)))) (q (q (q (w 0xac20ecc007034e 0xcc418b812700a6 0x19c1bb81d90a96 0x42c0b98417002e) (w 0x242338453065a 0x19c1bb846308ba 0x14e0b98417002e 0x73c0ec82330f1d)) (q (w 0xa0c058832905ce 0x14c2b786a9056a 0x14e033837708ce 0xf340fa82eb0e2d) (w 0xad40ed8373036e 0x19ac3fa86750c4e 0x13f429640b18a96 0x11740048455148e))) (q (q (w 0x233a085c4ab08c6 0x16142bf8305027e 0x12ac085853d0b1a 0x69c231845d0012) (w 0xf84304410b800e 0x7d423981e9041a 0xad40548a25036e 0x119c229862b0ade)) (q (w 0x118c22e80090762 0x3ac20b801700ce 0x19ac3fa86750c4e 0x152c33986511126) (w 0x4d407a41cf80a6 0x1dbc31d80ef03b3 0x224c39c82870162 0x19d433985d70ca2))))) (q (q (q (q (w 0x11fa058c1350a96 0x17543fa862503ea 0x17e40ec865d0b9e 0x12e4239873906f2) (w 0x3be09a82b503d2 0x7d444182eb03bd 0x189c3fa8407079a 0x76609a86550c9a)) (q (w 0x76e3ca81510f21 0x3be25c81d901dd 0x76c07781f314f1 0xec405884b30972) (w 0x1c02058c3770012 0x73c259879702a2 0x2423380530162 0x19c1bb846308ba))) (q (q (w 0x9c2029c417002e 0x3740ff80fb024e 0x2c622986bd0506 0x12143028a1f045d) (w 0x175c3fa831b03ea 0x19d433582eb0c4e 0x4cc15a854b0f1e 0x12e40a887c681df)) (q (w 0x1ddc05880ef05b2 0x119c22980530dfa 0x19c231845d0012 0xa92029c417002e) (w 0x62412c87df10b6 0x8440b885990656 0x19c029827d05f6 0x3843184053800e)))) (q (q (q (w 0x5ec1ba84c30b06 0x102404b828101ce 0x14c231845d0012 0x4bc0e94053800e) (w 0x2cc11940678276 0x32a033c0670ade 0x16c42ba40b18296 0xadc11282c68197)) (q (w 0x19d431381bf12a6 0x181c06b40e18a96 0x1174004864f0f06 0x10a407040d788c6) (w 0x11bc39c80b30dd6 0x20ec3f480d70276 0x193c1d884530d92 0x5cc231845d0012))) (q (q (w 0x12fc2a586730ca2 0x2cc19840e180a6 0x152c33587f5046a 0x243278053097e) (w 0x6da07dc46308ba 0x1aca09dc2b50702 0x75409d86f301f6 0x8d42fc85fb0cba)) (q (w 0x2432783b108ce 0x1fd40b9846308ba 0x109c23983e10cd6 0x152c339865108de) (w 0x3ee0708053097e 0x1a1409dc24d02f9 0x11cc1f389190166 0x12fc2a586730ca2))))))))) (q (q (q (q (q (q (q (q (w 0x620bec59900a6 0x57400cc0770052 0x1a0c014c24d0376 0xf9c07d817d0d4e) (w 0x24239891907be 0x19441bb846308ba 0x14c25f854b0ce6 0x2a4359407781c2)) (q (w 0x4ec4bd406780ce 0x3862cc84670166 0xff412680190375 0x4bc34186a70033) (w 0x19c07086a90f1a 0x19cc3288077024e 0xddc23384530a96 0x11740048053097e))) (q (q (w 0x434359406788c6 0x14c06586c302e6 0x2e423385930d52 0x1174004864f00ce) (w 0x4bc12e407788c6 0x19c2c986a900ee 0x64365406788ce 0x50409a80b10d0e)) (q (w 0xb740758009024e 0x152c33986511126 0x119c22e846300ce 0x6602984bf06ee) (w 0x67a033c2b305ed 0x152c335877703c6 0x6402984bf0b26 0x64024407788a6)))) (q (q (q (w 0x6435e807708a6 0x14c16e804988a6 0x1dc099820080ef 0x6402484670dfa) (w 0x1814117401988a6 0x6dc3c782eb090a 0xad41e681f5053a 0x19ac3fa86750c4e)) (q (w 0x152c3398651050e 0x1de32787b68093 0x1dc4d0831312d5 0x118c22e80090812) (w 0x54436c40b98032 0x246418140cb9216 0x6420480dd083a 0x93a05cc0b30172))) (q (q (w 0xfd418080e186ce 0x2400c86b90692 0x2e605c846308ba 0x118c3db82cb042d) (w 0x4bc37940fb8032 0x1b6a086c2330daa 0x6430d812f0166 0x1d405380148277)) (q (w 0xfdc1c483690126 0xd24059897b00ca 0x117400484670276 0x52032c12708c6) (w 0x2f446f83890056 0x1a9c1fb800d0156 0x4e409783490d06 0x2e403286a90d72))))) (q (q (q (q (w 0x118c22e800908ce 0x4c409e40158032 0x10540d18575106e 0x169c4d08349015a) (w 0x102400a85930d72 0x118c22e800908a6 0x41a00ac0070032 0x12403b40658352)) (q (w 0x152c339865108e6 0x118c22e80090762 0x643d887850c36 0x42c03686da8093) (w 0x12432787b710b6 0x118c22e80090ee6 0x3041c840498032 0x11cc1ef82c3007e))) (q (q (w 0x542a586730ca2 0x118c22e80090692 0x18c11e85148127 0xd9c121838d0572) (w 0xe1a031c0070692 0xfd401d82170022 0xd2404984ab00c6 0x117400480491342)) (q (w 0x4600a80eb08c6 0x32c3d887850089 0x1174004861b0ee6 0x11600a801908c6) (w 0x3418f80590f05 0x10241f480c5083a 0x268400a80eb0032 0x11740048011008a)))) (q (q (q (w 0x38425a404988c6 0xd2402483f50076 0x11740048011008a 0x5c4074401188c6) (w 0x1072022c0190022 0xfa40628243064e 0x268400a80190812 0x117400480450093)) (q (w 0x290c4b3405988c6 0xec42d8387001a 0x16425580fb07ea 0x2402289a10692) (w 0x4400c846308ba 0x4440aa82a6808b 0xf2c29a853d022e 0xd5427e807b003a))) (q (q (w 0x1c231845d0012 0x7418e87ac803b 0xf7c06b885b0db6 0x19442378473084a) (w 0x152c33a86730b8e 0x114008830f0032 0x118c22e80090196 0x24024801d808a)) (q (w 0x12d2024c46308ba 0x7402480710076 0x11740048011008a 0x4f2008c00708c6) (w 0xd24006823d07ee 0x4d430d86cb0d0e 0x2423381410292 0x36003846308ba)))))) (q (q (q (q (q (w 0x152c073830d06fd 0x3400887b70ee6 0x243278019002a 0x4402e846308ba) (w 0x7600c8015001a 0x2404b817b148d 0x34008846308ba 0x1c00e8019002a)) (q (w 0x1b6c3338076803b 0x152c33986510346 0x5400680110012 0x32c231845d0032) (w 0x118c22e8009003a 0x20dc09e8108803b 0x105405681a30262 0x742d389a10692))) (q (q (w 0x102400a800d0022 0x118c22e800908a6 0x7aa006c0070032 0x1eac1a483f501c2) (w 0x242298019001a 0x17a006c46308ba 0x9240d481630cda 0x26f404280988023)) (q (w 0x221a00ac24b029a 0x171c0f84019834a 0x1c008401d8c4e 0x1c3c00a86a28023) (w 0x193c23b40158bc6 0x297c1f382da808b 0x1c1a024c7b50d46 0x7dc2a7405988ce)))) (q (q (q (w 0x1ffc22e82fc80bb 0xdd4050405f88c6 0x26844e080638012 0x9ac061829712fa) (w 0x112038c4090a2a 0x1b1a03bc42500be 0x216374807b8166 0x18ec2de80c70085)) (q (w 0x18942e886510e72 0x52c15a84070c46 0xee404a80488087 0x9542b6813f078a) (w 0xa5c0ca82ad00d6 0x11dc05e88e111be 0x10c173800701d6 0x1f943da84670e0e))) (q (q (w 0x1ba4213842b0f42 0x1fb421680850296 0x1fe41a8404980ee 0x10c17381a9020e) (w 0x9243da87a10fca 0x1fe42f540938a1e 0x24c38381a901ca 0x5dc02482490a1e)) (q (w 0x1ba4213842b010a 0x94c03b87ed085a 0x14444c184228093 0x177432a83e10bae) (w 0xba4175814b0556 0x60442740438086 0x1f9415a80430452 0x1ed402c814b0f42))))) (q (q (q (q (w 0x166374817700f6 0x61c0218a630f21 0x10e027855b0302 0x1de0c3898d10ed) (w 0x117423183550f5a 0x105c00b80430f5e 0x5e1a18629056a 0x13c021c11301e9)) (q (w 0x52c4a380170df2 0x10ac213805908ce 0x26042128049085a 0x10b4215842700b2) (w 0x2cc36040178092 0x86c35f407b8dc6 0xd0c03d807714c6 0x1ee31482b5128e))) (q (q (w 0x10ac2138059002e 0x5e0248425085a 0x16600b80450fd9 0x1f8a042c3430af9) (w 0x18a400b842500be 0x1624109409380b2 0x251c2a7834309aa 0x25e00381050b22)) (q (w 0x14d44cc8023091d 0x25c049402391c6 0x1094024801700b2 0x10240108070812f) (w 0x145414b40718c52 0x1024010803b04d6 0x1c631480710fb6 0x1c402f85bf0fb5)))) (q (q (q (w 0x12c4042894680e3 0x124212809700e2 0x5e0498059002e 0x167426a84fb0045) (w 0x12622987c68047 0xd0c1ab849b00ed 0x26dc20489470042 0x167416681e10046)) (q (w 0x7840118049000e 0x126003859d059a 0x17202cc43f0f91 0x18a402c859d0092) (w 0x1f1a024c017084a 0x1c6229805d94c6 0x12ac0af8a210d3d 0x16a417285b30f5e))) (q (q (w 0x1f24307859f132a 0x1c40c3807704c6 0xad431489470686 0x1094024811504a6) (w 0x19bc0fd4049802e 0x2c0f340718202 0xd24031400b8c52 0x30c14b897d1382)) (q (w 0x251c010826b0a2a 0x12421286290812 0x1f2403b805c8093 0x3541a180670c52) (w 0x10940248453128e 0x114c3e74049802e 0x17fa00bc0170092 0x1dcc1298877009e))))))) (q (q (q (q (q (q (w 0xd5400487790692 0x2c422e84630686 0x18a4212877b128e 0x15f435f4049937e) (w 0xd0c2a783550956 0x87c2ca845d08c6 0x109402486b3128e 0x12600b827f002e)) (q (w 0x2f4374405d808a 0x1f3c02e87ed085a 0xb540e540638092 0x19e00381710b32) (w 0x19c13e88e10579 0x1fb421686e900c6 0x5c3c087cf00ba 0x1ed2031c0070092))) (q (q (w 0x1c1c09a8177124a 0x19e21686e908ce 0xf7c1f380290d45 0x5c3c0847700ce) (w 0x1b1c03181770f6a 0x1743f6842d0dd2 0x9a2014c0490f9e 0xa2024c44b08a2)) (q (w 0x84147402988a6 0x1e0401484250812 0x17c3c14021802e 0x1ddc21286d5085a) (w 0xa401089db002e 0x5e22980290166 0x6613d80190655 0x1c13e80e505f2)))) (q (q (q (w 0x1c13e80188043 0x140c17783328033 0x84400c82f50546 0x66003830f0646) (w 0x221c0d2801f038d 0x238402d827d0422 0x26a00fc0070032 0x7c19582f504e6)) (q (w 0x84400c88e100b6 0x1c187832304fa 0xc3c191802102da 0x1c13e82190422) (w 0xff404683148033 0x80c23b846301b2 0x1c13b82bd04ae 0xff403a8094803f))) (q (q (w 0x238402d84770062 0xbec0e2816d003e 0x16640398037048a 0x6413e821108ce) (w 0x74200cc171000e 0x1c13e859902e2 0x2742ed40198032 0x5c3f8401f81a2)) (q (w 0x5c20b801e8043 0x108c402401f8f42 0x11bc32a8627003a 0x3d40128047003e) (w 0x1f9400b8021126a 0x1e04159814b0f42 0x1f3c36380190dd2 0x52c4e9401d8f6a))))) (q (q (q (q (w 0x1e040bc87ed002e 0x6400e80070f9e 0x219c23b401d8d8e 0x52c01080f5007e) (w 0x1b1c00e80c10f02 0x3d200cc0190f9e 0x643da804f0042 0x7636387cf0282)) (q (w 0x61c02285510fd9 0x1ba400e803b0fb2 0x230a00ec019002e 0x1ed42338707026a) (w 0x643e786c7002e 0x2200cc01d02ee 0x6200ec46508be 0x1c0f7401988a6))) (q (q (w 0x8600387de803f 0x2132012c0070699 0x1c3214029800e 0x11e00383968063) (w 0x1b9202dc00701fd 0x1c504405d800e 0x18e003851880bf 0x632033c0070641)) (q (w 0x1c19b4073800e 0x1de00385e480eb 0x141a042c0071335 0x1c11d408d800e) (w 0x25600385f48127 0x70a04bc0070529 0x1c1504099800e 0x1a600380688137)))) (q (q (q (w 0xda025c0070095 0x1c1484037800e 0x286003829a813b 0x34a053c0070611) (w 0x1c15e40b1800e 0x30e00381d68173 0xb3a05ac0070169 0x36c1644007800e)) (q (w 0x16640de40c78032 0xa24063801101b6 0xa32063c7810032 0x2e40b7820f00f2) (w 0x1e606e82830562 0x11c415b83e101f9 0x194431082eb021e 0x231416986170b8a))) (q (q (w 0x1e405cc1450566 0x119c23b87070762 0xab401a80450fda 0x1f9400b82c911be) (w 0xc3c3da86e90f42 0x1f3c00c80dd018e 0x641418010806b 0xec405c4011806a)) (q (w 0x5c233870708ee 0x1ba43da87e50f42 0x31c02287ed0022 0x1a2008c4530f9e) (w 0x6400880c10422 0x79c3d140358f02 0x6414480db016e 0x1fb201ac0350f02)))))) (q (q (q (q (q (w 0xacc00b80450fee 0x1f3c01a86e9028a 0x14ec2f1801a806b 0xd9c42984eb08ba) (w 0x6400880350996 0x2cc00c401188a6 0x10dc00440118022 0x1dea00cc4510092)) (q (w 0x6e31487c90922 0x293201ac2530021 0x20c00e4045942e 0x258c348826d053e) (w 0x4d40a488a70de6 0x762048629024e 0x42024c4630631 0x745264069937e))) (q (q (w 0x298c3bc84530eee 0xd403487730d66 0x29b4371401d8022 0x263a01ac7d300b2) (w 0x230c3d687b7030e 0x1f1c52687aa80b3 0x119c22980a900b2 0x298c22e81f70092)) (q (w 0x4400e801710da 0x1a9c221807a80b3 0x2435e83b10172 0x118c36486a908a6) (w 0x11740fb804908ce 0x1ae4361817310da 0x4400b801d00b2 0x4416080111302)))) (q (q (q (w 0x1f8400bc1970023 0x6a412084a2803b 0xe744fd404988fa 0x1f64078824880b3) (w 0x1ed43c0809b00ea 0x1a600e86c70022 0xc402c80df0065 0x4e2d78013049a)) (q (w 0x28dc0c3809b0fb1 0x7e43f682bf0282 0x1ed402780110f86 0x14f404440598d8e) (w 0x144c0d783070442 0x53c17c832f0042 0x40c09280328043 0x53c17c824d0062))) (q (q (w 0xc42cc80208063 0x7410580590dd2 0x4403482f9018a 0x11e435140218f02) (w 0x116436984d10d8e 0x13c00e80130dd2 0x142d787ed0122 0x46401087cf1006)) (q (w 0x1e0436382f90f6a 0x8651d80748027 0x1e0400e801306ee 0x1e0412480388027) (w 0x1f62018c011003a 0x143c17d891105fe 0x22b41ac85990136 0x1ed400e8031009e))))) (q (q (q (q (w 0x1b1c09a80cd0f02 0x443e180130e0e 0xddc010801c8063 0x4a2010c7810062) (w 0x4c3838031819a 0x143f680110f86 0x1b1c3c080210f9e 0xd7c0ab82ec8067)) (q (w 0xabc20c88bb02d2 0x174c42086470b66 0x61c02785cf0b9a 0x17a4444805a8073) (w 0x14e42b082d5035e 0x161c19780a10a6a 0x742d7850f05f6 0x1e0401986e902c2))) (q (q (w 0x7402380210f9e 0x247c37440338f02 0x4c38380cd0252 0x1fb436380110f86) (w 0x1e0401087cf000a 0x193c50140058066 0x1fe40358a2c8027 0x6a418581070043)) (q (w 0xce00882490a1e 0xad4019892b0e0d 0x1f0c00e81f90fda 0x143e7814b0022) (w 0x17c1a340338d8e 0x440d887c280b3 0x52c216888c80b7 0x3b405e87a280bf)))) (q (q (q (w 0x52c0f687d90156 0x17c374801d056a 0x1ed4019804f00b6 0x7636380050f9e) (w 0x924032403388b6 0x17241ac835d0fc2 0xcc383809f019a 0x1b1c00887b50f86)) (q (w 0x13b43ec405f800a 0xd641ae87e10072 0x27c06683db0b92 0x1f9402f80330e0e) (w 0x443da80050f86 0x146a019c05b0d8e 0x1f0c37480318062 0x74363805b0022))) (q (q (w 0x57c4de8a0a8073 0x297c027824b0072 0x1ed400e8033007e 0x4c383401d8d8e) (w 0x143748951019a 0x4e36380110f86 0xacc00982150fd9 0x282a009c6e9000a)) (q (w 0x4c3e7801d0f0e 0x4401887c28067 0x4c3e786e90d8e 0x10a009c0330fda) (w 0x23c23940318296 0x184442086510c42 0x7400a803104be 0x334383801308c2)))))))) (q (q (q (q (q (q (w 0x16c15a814b117a 0x1b1c00887c3000a 0x954049842e802b 0x6d403888170d46) (w 0x2ac23085e3002a 0x22f406280cd0e0e 0xc3c00887c30296 0xad4009801d0d8e)) (q (w 0x24aa009c00500b6 0x1f0c22d8707013e 0x16c15a86c70022 0x1600987cf000a) (w 0x17447240138512 0x1fb400887c30f02 0x760598004802b 0x1a8c21681430fed))) (q (q (w 0x54c04a824d0dd2 0xce00980050b32 0x11c03b89370dd1 0x142cc80170fc2) (w 0x5401987070026 0x201c1e340138f02 0x1e043f680130552 0xafc00e86e8802b)) (q (w 0x2392009c013002a 0x443e180050096 0xdd42e0801e802b 0x15c28b890104c2) (w 0x7f451188b10666 0x5e327858b0ab2 0xb9c04c84251041 0xacc1e187ed002e)))) (q (q (q (w 0x140ce8013028a 0x7622280588027 0x55c2b4822503bd 0x1fd41e6831b0d2a) (w 0x195432686270b8e 0x55c23f401f856a 0x21043fa86610d2a 0x79439c86210bf6)) (q (w 0x7a43fb842b003e 0x19c199401f856a 0x5c014809905e6 0x59c3448a0a802f) (w 0xce00987cf000a 0x1f201cc6ab0dcd 0x1f642cb8a0b089a 0x1ba415980050072))) (q (q (w 0x5411687b5009a 0x1f3c22b80330f02 0x115c36940338026 0xce00987cf0066) (w 0x5942cb857b1415 0x14019803f8d46 0x282a019c0130f9e 0xcc0ad8597142a)) (q (w 0x10ec00280130f9e 0xce00987cf0066 0xb9c13b853f0f35 0x4ac0c380f904b6) (w 0x282c030875b0566 0x59c3c0822d0022 0xcc22d8707002a 0x1437480130f9e))))) (q (q (q (q (w 0xd2c0cd80ce802b 0x115c00a87d909ae 0xcc1ff80111416 0x21c00987cf0b2e) (w 0x4c3e780330b2e 0x4c3e78005007e 0x544fa84ee802b 0x4c3e780330b2e)) (q (w 0x6140ba4005800a 0x151c2dc86ba8027 0xce09b87c4802b 0xa01fc2530009) (w 0x13c01840438022 0xfc2c889b50f52 0x4400280330086 0x8b40d686988063))) (q (q (w 0x16a401982b50072 0x1b72019c011000a 0x61c027803306da 0x10c2a784d50f76) (w 0x1401887b90b52 0x16a42c7803f0022 0x4400280310f72 0x1c0404a80448063)) (q (w 0xfc01880eb019a 0x15743e9828b0b56 0x8a019c0050c52 0x1674222891305be) (w 0xb5a011c4fb000a 0xdc3e982a9030e 0x4b4145855d0066 0x13c00286290ef6)))) (q (q (q (w 0xce0188547007e 0xcc00dc5470035 0x1dca019c0050062 0x1401989bf1302) (w 0x1f8c0bf855a8067 0x1184004864f0316 0x1f4c41e803308d2 0x1f8a01bc0050c52)) (q (w 0x25443718023003e 0x1f4c01b8701019a 0x52c01f804f0062 0x18a43ee87950066) (w 0xb441c0401f800a 0x2bc18d83250be2 0xb1400982050082 0x1b8c00e87e3056a))) (q (q (w 0x61c25e8a6d0192 0x18a43ca87dd003e 0xfc0278031000a 0xc42a380330296) (w 0x1c642e783da8027 0x45415a845b0e02 0x1f2414c80350fa6 0xcc00280310c52)) (q (w 0x151c009803f009e 0x26043d740138062 0x4c2a3801f8c52 0x54009c031000a) (w 0x187c36040118022 0x142c880130c52 0x2a0c04540058022 0x6ac0024011870e)))))) (q (q (q (q (q (w 0x562a280048027 0x12ba011c00d0009 0x3435d4031801a 0xd602987bc8067) (w 0x92401185730f89 0x1ef201ac005006a 0x343e24037801a 0x142a280348073)) (q (w 0x162c03186dc806b 0xd4011895f0026 0x1c0028039006e 0x5400280370072) (w 0x4e00686fa800f 0xd6002800d0005 0x143c032830b0041 0x9241bb81a9001a))) (q (q (w 0x1ee2010c005006e 0x1243dd4039801a 0x1efc077850f0972 0x84009800d000a) (w 0xdc2010c005006e 0x8c38c87bb08d2 0xad401b83770026 0xd4010823f0cd6)) (q (w 0x3ca009c005000e 0x1fd408e80130266 0x8fc33a866b0bae 0xc3c15a8021014a) (w 0x1c0028377006a 0x142a180050a8a 0x142a280050066 0x4e00687ba800f)))) (q (q (q (w 0x15ca010c15900d9 0x8c05f82930996 0x8c2bb8007000a 0xd60028543000a) (w 0x1b7201fc00d0f51 0xdc01f8021001a 0x1401a885b000e 0x142a180050a8a)) (q (w 0x441a481468043 0xffc01d83ef0162 0xd42b184530182 0x5401c8007007e) (w 0x4a008c0050042 0xad4002803b13be 0x4401a800d0006 0x15140028007007e))) (q (q (w 0x8c43e24007800a 0x112c00c40118322 0x19f402580068027 0xdd44814015800a) (w 0x15c480826105c2 0x22c451183d909a6 0x1b74159880505ce 0x1dd4327858b003a)) (q (w 0x3400a40198ab2 0x440034015800a 0x7f400c40118046 0x1e3c33a82e70c4e) (w 0x1b740a282b30a96 0x1400181c1003a 0x6601181910f8a 0x4200ec02701ed))))) (q (q (w 0x13da008c01908da 0x19aa00cc0070046 0x8c002854b0176 0x4400c81050ac6) (w 0x149a008c0050a8a 0x12fc0118007003a 0x5400280110976 0x89a003c593000b)) (q (w 0x68a008c5490a8a 0x140084015800a 0x662a2803e8023 0x1fb2008c00d0021) (w 0x2d400ec01114c6 0x6643f04021800a 0x4401087c30a8e 0x21800a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(1,14362001472),(2,53),(3,153),(4,14631420108),(5,1121514517064474665),(6,1761401),(7,9445804946159421489325),(8,1876089),(9,15369773271),(10,157),(11,16980574328),(12,13422764104),(13,136895640821824),(14,16913309820),(15,16710942792),(16,16644874364),(18,140750441676852),(20,1564844),(22,104465953792135),(23,8449478081654073696308),(24,10201538584),(25,83571004588056),(28,123153423269974),(29,1876169),(42,4362502177),(53,109414159106183),(55,900803498022608937),(57,16980582452),(64,10367633169960086642720),(66,12819341489),(67,140752589496480),(70,124258908225708),(73,12483698833),(75,136902150979636),(78,7932928711892877213816),(81,3568289390562598732611920067987327424508715033),(83,57733181584610906826932264),(86,1204276),(97,127008694149310),(113,1040435979473903751),(132,9798992004),(134,864778000343506977),(141,2398355985746635202568),(145,136901949448244),(193,89464348029149190027550728),(199,95118829191208),(201,125905154768936),(204,15504023604),(211,11208286248),(217,1035923583015108649),(220,614086265990512368583971119112),(228,8560118009300832780328),(230,8560118003803140194344),(238,963858841145106566),(259,29319661219451688064376857),(260,77380034028856642444304548),(270,846777896961876020),(277,127008694149296),(283,125906698272808),(284,15638241320),(291,31435650370187261385113608),(296,1466420),(306,12685090868),(307,12416491572),(320,12415565864),(322,16711622708),(323,1585335794821455904),(352,2039961),(366,544975689837969433),(369,1135012671898640540),(376,869295895099048086),(392,103366442385460),(418,12953239604),(445,6789203507691837923351),(481,68725986828317),(486,11806479192865621934111),(494,12953526324),(512,8301940165559205372040),(646,17181909044),(654,16711950388),(723,1089588),(728,12953116724),(729,3481897),(746,3514649),(747,3547417),(752,3383583),(788,2040039),(791,257506036793998641153001570312),(803,3383639),(830,15436791929),(839,58488567378209362339718681320772436000),(977,1116972980930379896),(1033,140754267463870),(1035,101167016435862),(1055,105015844151461),(1080,136354877866071),(1109,846822926480880858502045941847),(1136,1117010915222388856),(1138,16644882519),(1142,109413756452999),(1174,9298194926832661831741),(1216,2040009),(1265,10330568530181138620424),(1285,136354543009912),(1319,136349643104280),(1329,2040037),(1332,31133049917325893372657672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x74011c00500e5 0x142d3401d8042 0x9e00280ac8043 0x7240e680850059) (w 0xb600281a70502 0xd600880070d8d 0x169c3d182390059 0x440c98237004e)) (q (w 0x1954347402d800a 0x175c04082eb05d2 0x10b415d80f50236 0x1f3c02a80150dd2) (w 0xd4016804f0026 0x1f943d0803b0f6a 0x1c1c002801d0022 0x4e00887c308ce))) (q (q (w 0xbc17885a711c1 0x1f0c009878107ba 0x2394002801104a2 0x4653180050332) (w 0x99a009c00504c9 0x14128401d800a 0xbe0028310805b 0x9201ac0050689)) (q (w 0x140004025800a 0xde00281228003 0x143201dc0050439 0x142d8403f800a) (w 0x10e002851c8083 0x25a022c0050509 0x1402a4047800a 0x12e00282808093)))) (q (q (q (w 0x6ca002c005031d 0xec084404d85c6 0x84084403b804e 0x8404e4027804e) (w 0x1140058549005a 0x9d4026803a8017 0x1140168629006e 0x14053802e8043)) (q (w 0x9e413a802b0052 0x12c0168027034e 0xae0208026800b 0x1ae2019c0330d8d) (w 0x1c01940378582 0xcc0038a4e8067 0x155426f80368067 0x2019c033008a))) (q (q (w 0x26043e740378a8a 0x1401b80328077 0x151401c40378022 0x5c3f64037806e) (w 0xf0c37440399302 0xdc01c8981002a 0x12e01587808073 0xe401d404d9302)) (q (w 0x201cc037009a 0x7c3d580330a8e 0x1401c80370f6a 0xc14049401f8022) (w 0x5ac33e80c30456 0x114c019830f01d6 0x116c00a8597010e 0xd245054037803e))))) (q (q (q (q (w 0x161404982088073 0xa4009801d1416 0x100403588ed060a 0xdc01380510072) (w 0x21c00a845b02d6 0xb401980eb0b2e 0x4e187801f0086 0x13400ec5450005)) (q (w 0x4e00f84530026 0x4c02180190f69 0x1c0184013803e 0x7e2c8803e8033) (w 0x64003c0070d8e 0x6416e80128033 0x28a018c0050092 0xf34143868f044a))) (q (q (w 0x16cc31286550306 0x174c2ea85d707ca 0x12f44f18207048e 0x1f643d087070fda) (w 0x14000804f0fca 0x151c49640338022 0x13c00080490236 0x8417380050022)) (q (w 0xc3c0198629002a 0x5a019c0050092 0x7c3e740178046 0x9a00fc0170066) (w 0xc2c01688e501c6 0x440028001003e 0x8e00a80208003 0xc2c00b830f0002)))) (q (q (q (w 0x1f3a000c005003e 0x7c18580010046 0xc3c00c8031002e 0x72000c0050026) (w 0x1c000800d801a 0x1e040058004800f 0x774012400b8056 0x1e0401a80410b32)) (q (w 0x434534401d8016 0x14314804f0ef6 0xb4022837b0056 0x840908046803f) (w 0x114016830b102e 0x7c00d4021800a 0xc00e80150042 0x3ac00680170016))) (q (q (w 0x60098001000e 0x21c2001c223001d 0xc04640078086 0x22ac0d081af0c5e) (w 0x204c00485350a6e 0x143c016859708ae 0x9a001c005089a 0xbc0d0826f007a)) (q (w 0x20fc042862f00de 0xd6403f82230126 0x282c0dc811f001e 0xc17383050052) (w 0x278c2e685e10c8e 0x143c22d8707019a 0x12f422987c3000e 0xddc02180310fb2)))))) (q (w 0x4c00c804f01d6 0x1402480010b2e 0x3402540038022 0x80030086) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h64 h74 h91 h106 h108 h111 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u47 := (R u111 Z2382 111)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1109 85),Z2055,Z3524⟩,⟨Z305,(R u91 Z1422 91),Z2541,Z3881⟩,⟨(R Z643 u5 5),(R u127 Z1589 127),(R u120 Z2793 120),Z3974⟩,⟨Z894,(R Z1844 u44 44),(R u127 (R u111 Z3251 111) 127),Z4076⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1180,(R u101 Z2310 101),Z3615⟩,⟨(R u74 (R u65 Z440 65) 74),(R u21 Z1461 21),(R Z2641 u123 123),Z3913⟩,⟨(R u111 Z757 111),Z1644,(R u120 Z2896 120),Z3994⟩,⟨Z936,(R u101 Z1891 101),Z3303,Z4097⟩⟩,⟨⟨Z149,(R u120 Z1221 120),(R u106 Z2372 106),Z3689⟩,⟨(R u106 (R u74 Z505 74) 106),Z1521,(R u120 Z2674 120),Z3933⟩,⟨Z790,(R u101 (R u65 Z1704 65) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4020⟩,⟨(R Z1015 u28 28),(R u101 Z1936 101),Z3328,Z4128⟩⟩,⟨⟨Z182,(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),(R u127 (R u111 Z2424 111) 127),Z3816⟩,⟨(R u91 Z554 91),Z1547,(R u120 Z2691 120),Z3953⟩,⟨Z819,Z1796,(R u127 (R u121 Z3144 121) 127),Z4041⟩,⟨(R u85 Z1060 85),Z2016,Z3460,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1128,(R u121 (R u106 Z2093 106) 121),Z3551⟩,⟨Z346,(R u91 Z1426 91),(R (R Z2565 u49 49) u58 58),Z3898⟩,⟨Z691,(R u127 (R u91 Z1597 91) 127),Z2797,Z3979⟩,⟨Z899,(R Z1866 u108 108),(R u127 Z3291 127),Z4083⟩⟩,⟨⟨(R u65 Z115 65),Z1193,Z2333,Z3620⟩,⟨(R u74 Z491 74),Z1500,(R Z2646 u123 123),Z3919⟩,⟨Z778,Z1653,(R u120 Z2906 120),Z4001⟩,⟨(R u91 Z971 91),(R u101 Z1896 101),(R u120 Z3307 120),Z4104⟩⟩,⟨⟨Z158,(R u120 Z1226 120),Z2379,Z3747⟩,⟨Z516,Z1530,(R u120 Z2678 120),Z3938⟩,⟨Z795,(R u106 Z1749 106),Z3052,Z4025⟩,⟨Z1037,(R u101 Z1941 101),Z3341,Z4134⟩⟩,⟨⟨Z187,(R Z1336 u122 122),(R u127 (R u111 Z2428 111) 127),Z3854⟩,⟨Z560,Z1556,(R u37 (R u21 Z2710 21) 37),Z3958⟩,⟨Z823,Z1800,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4045⟩,⟨(R u85 Z1066 85),(R Z2034 u56 56),Z3500,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1140 21),(R u121 Z2106 121),Z3569⟩,⟨Z372,(R u91 Z1430 91),(R Z2589 u122 122),Z3903⟩,⟨(R u74 Z702 74),Z1608,(R u120 Z2838 120),Z3984⟩,⟨Z921,(R Z1870 u108 108),(R u127 (R u120 Z3295 120) 127),Z4087⟩⟩,⟨⟨(R u65 Z125 65),(R Z1206 u56 56),(R u106 Z2356 106),Z3654⟩,⟨(R u74 Z497 74),Z1511,Z2651,Z3923⟩,⟨Z782,Z1657,(R u120 Z2910 120),Z4007⟩,⟨(R u91 Z982 91),Z1905,Z3317,Z4108⟩⟩,⟨⟨Z174,(R u121 (R u91 Z1265 91) 121),(R u111 Z2413 111),Z3762⟩,⟨(R Z538 u27 27),Z1538,Z2682,Z3943⟩,⟨Z807,(R u106 Z1753 106),(R (R Z3100 u122 122) u123 123),Z4029⟩,⟨Z1041,(R u111 (R u101 Z1986 101) 111),Z3434,Z4139⟩⟩,⟨⟨Z193,(R u91 Z1375 91),(R (R Z2459 u47 47) u64 64),Z3862⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R u91 Z1580 91),(R u101 (R u85 Z2746 85) 101),Z3964⟩,⟨Z830,Z1813,(R Z3205 u122 122),Z4066⟩,⟨(R u21 Z1077 21),(R u120 Z2047 120),Z3509,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u85 Z1159 85),(R (R (R Z2192 u41 41) u44 44) u47 47),Z3603⟩,⟨Z404,Z1440,Z2594,Z3908⟩,⟨Z724,(R (R Z1631 u28 28) u64 64),(R u127 Z2850 127),Z3990⟩,⟨Z929,(R u37 Z1880 37),(R u127 (R u120 Z3299 120) 127),Z4091⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1217 120),(R u106 Z2367 106),Z3661⟩,⟨(R u106 (R u74 Z501 74) 106),Z1515,Z2661,Z3928⟩,⟨Z786,(R u37 (R u1 Z1672 1) 37),(R u121 Z2941 121),Z4013⟩,⟨Z1008,(R u101 Z1932 101),Z3322,Z4124⟩⟩,⟨⟨Z178,Z1288,(R u111 Z2417 111),Z3782⟩,⟨(R u91 Z546 91),Z1542,(R u120 Z2686 120),Z3948⟩,⟨Z815,Z1765,(R u127 (R u121 Z3132 121) 127),Z4036⟩,⟨(R u21 Z1050 21),(R u101 Z1997 101),Z3446,Z4145⟩⟩,⟨⟨Z289,(R (R u91 Z1391 91) u123 123),(R u111 Z2470 111),Z3868⟩,⟨(R u74 Z603 74),(R u91 Z1585 91),(R Z2777 u56 56),Z3969⟩,⟨(R u85 (R u65 Z868 65) 85),Z1837,(R Z3210 u122 122),Z4071⟩,⟨(R u85 Z1103 85),(R u120 Z2051 120),Z3517,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1110 85),(R u120 Z2056 120),Z3525⟩,⟨Z331,(R u91 Z1423 91),Z2554,Z3895⟩,⟨Z647,(R u91 Z1591 91),(R u120 Z2794 120),Z3975⟩,⟨Z896,Z1851,(R u127 (R u111 Z3253 111) 127),Z4077⟩⟩,⟨⟨(R u65 Z71 65),Z1182,(R u111 (R u101 Z2316 101) 111),Z3616⟩,⟨(R u74 Z486 74),(R u85 Z1475 85),(R Z2642 u123 123),Z3915⟩,⟨(R u111 Z768 111),Z1646,(R u120 Z2899 120),Z3997⟩,⟨(R Z962 u27 27),(R u101 Z1892 101),(R u120 Z3304 120),Z4098⟩⟩,⟨⟨Z150,Z1222,(R u106 Z2373 106),Z3690⟩,⟨(R u74 Z506 74),Z1525,Z2675,Z3934⟩,⟨Z792,Z1712,(R u59 (R u57 Z3001 57) 59),Z4021⟩,⟨Z1018,(R u101 Z1937 101),Z3331,Z4130⟩⟩,⟨⟨Z183,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u127 (R u111 Z2425 111) 127),Z3817⟩,⟨(R u91 Z555 91),Z1550,(R u120 Z2692 120),Z3954⟩,⟨Z820,Z1797,Z3158,Z4042⟩,⟨(R u85 Z1061 85),Z2020,Z3467,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1130 21),(R u121 (R u106 Z2096 106) 121),Z3564⟩,⟨(R Z349 u69 69),(R u91 Z1427 91),(R Z2567 u58 58),Z3899⟩,⟨(R Z692 u10 10),(R u127 (R u91 Z1598 91) 127),Z2798,Z3981⟩,⟨Z903,Z1867,(R u127 (R u120 Z3292 120) 127),Z4084⟩⟩,⟨⟨(R u65 Z116 65),Z1196,Z2343,Z3632⟩,⟨(R u106 (R u74 Z492 74) 106),Z1501,Z2647,Z3920⟩,⟨Z779,Z1654,(R u120 Z2907 120),Z4002⟩,⟨Z972,(R u101 Z1898 101),(R u120 Z3308 120),Z4105⟩⟩,⟨⟨Z159,(R u120 Z1227 120),(R u111 Z2409 111),Z3756⟩,⟨Z517,Z1533,(R u120 Z2679 120),Z3940⟩,⟨Z796,Z1750,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4026⟩,⟨Z1038,Z1957,Z3427,Z4135⟩⟩,⟨⟨Z188,(R u91 Z1368 91),(R u111 Z2430 111),Z3859⟩,⟨Z565,Z1561,(R u101 (R u85 Z2736 85) 101),Z3959⟩,⟨Z824,Z1801,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4047⟩,⟨(R u85 Z1068 85),Z2042,Z3501,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1156 85),(R u106 (R u74 Z2150 74) 106),Z3570⟩,⟨Z401,Z1431,(R Z2591 u122 122),Z3904⟩,⟨(R u74 Z708 74),(R Z1627 u28 28),(R u120 Z2839 120),Z3987⟩,⟨Z924,(R u37 Z1874 37),(R u127 Z3296 127),Z4088⟩⟩,⟨⟨(R u65 Z126 65),Z1213,(R u106 Z2361 106),Z3656⟩,⟨(R u106 (R u74 Z498 74) 106),Z1512,Z2655,Z3925⟩,⟨Z783,Z1658,(R u120 Z2911 120),Z4008⟩,⟨Z985,(R u37 Z1907 37),Z3318,Z4109⟩⟩,⟨⟨Z175,(R u121 Z1268 121),(R u127 (R u111 Z2414 111) 127),Z3763⟩,⟨(R u91 Z541 91),Z1539,Z2683,Z3944⟩,⟨Z809,(R u106 Z1755 106),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4031⟩,⟨(R u21 Z1044 21),(R u101 Z1987 101),Z3436,Z4141⟩⟩,⟨⟨Z284,(R u91 Z1384 91),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3863⟩,⟨(R (R Z590 u28 28) u44 44),Z1582,Z2753,Z3966⟩,⟨(R u21 (R u1 Z836 1) 21),Z1814,(R Z3206 u122 122),Z4067⟩,⟨(R u21 Z1078 21),Z2048,Z3510,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1167 85),(R u111 Z2214 111),Z3608⟩,⟨Z405,Z1446,Z2623,Z3909⟩,⟨(R Z746 u47 47),(R (R Z1632 u28 28) u64 64),(R u120 Z2886 120),Z3991⟩,⟨Z930,(R u37 (R Z1888 u5 5) 37),(R u127 Z3300 127),Z4092⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1218 120),(R u106 Z2368 106),Z3665⟩,⟨(R u74 Z502 74),Z1516,Z2662,Z3930⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),(R u121 Z2942 121),Z4014⟩,⟨(R Z1011 u28 28),(R u101 Z1933 101),Z3323,Z4125⟩⟩,⟨⟨Z179,(R (R (R Z1309 u10 10) u25 25) u28 28),(R u127 (R u111 Z2418 111) 127),Z3783⟩,⟨Z547,Z1544,Z2687,Z3949⟩,⟨Z816,Z1770,(R u121 Z3137 121),Z4037⟩,⟨(R u21 Z1052 21),(R u111 (R u101 Z1998 101) 111),Z3454,Z4146⟩⟩,⟨⟨Z293,(R (R u91 Z1392 91) u123 123),(R Z2487 u108 108),Z3874⟩,⟨(R Z616 u108 108),(R u127 (R u91 Z1586 91) 127),(R u120 Z2790 120),Z3971⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1839 u44 44),(R u127 (R u111 Z3245 111) 127),Z4072⟩,⟨(R u85 Z1104 85),Z2052,Z3519,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1111 85),(R u120 Z2057 120),Z3545⟩,⟨Z335,(R u91 Z1424 91),(R (R Z2562 u49 49) u58 58),Z3896⟩,⟨Z671,(R u127 (R u91 Z1592 91) 127),(R u120 Z2795 120),Z3976⟩,⟨Z897,Z1854,(R u127 (R u111 Z3257 111) 127),Z4079⟩⟩,⟨⟨(R u1 Z90 1),Z1187,Z2329,Z3618⟩,⟨(R u74 Z488 74),(R u85 Z1478 85),(R Z2644 u123 123),Z3916⟩,⟨Z771,Z1647,(R u120 Z2903 120),Z3998⟩,⟨(R u91 Z967 91),(R u101 Z1894 101),(R u120 Z3305 120),Z4099⟩⟩,⟨⟨Z155,(R u120 Z1223 120),(R u106 Z2374 106),Z3692⟩,⟨Z512,Z1527,Z2676,Z3935⟩,⟨Z793,Z1728,(R u59 (R u57 Z3002 57) 59),Z4022⟩,⟨Z1029,(R u101 Z1938 101),Z3337,Z4131⟩⟩,⟨⟨Z185,(R u74 Z1326 74),(R u111 Z2426 111),Z3823⟩,⟨(R u91 Z557 91),Z1551,Z2693,Z3955⟩,⟨Z821,Z1798,Z3178,Z4043⟩,⟨(R u85 Z1062 85),Z2022,Z3491,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1131 21),(R u121 (R u106 Z2100 106) 121),Z3566⟩,⟨(R Z352 u69 69),(R u91 Z1428 91),Z2586,Z3900⟩,⟨(R Z693 u10 10),(R u127 Z1599 127),Z2804,Z3982⟩,⟨Z904,(R Z1868 u108 108),(R u127 Z3293 127),Z4085⟩⟩,⟨⟨(R u65 Z117 65),Z1199,Z2345,Z3633⟩,⟨(R u106 (R u74 Z495 74) 106),Z1504,Z2649,Z3921⟩,⟨Z780,Z1655,(R u120 Z2908 120),Z4003⟩,⟨(R u91 Z979 91),(R u101 Z1901 101),Z3309,Z4106⟩⟩,⟨⟨Z160,(R u120 Z1228 120),(R u127 (R u111 Z2411 111) 127),Z3759⟩,⟨Z519,Z1536,(R u120 Z2680 120),Z3941⟩,⟨Z805,Z1751,Z3096,Z4027⟩,⟨Z1039,(R u37 Z1962 37),Z3432,Z4136⟩⟩,⟨⟨Z191,(R u91 Z1372 91),Z2435,Z3860⟩,⟨(R (R Z586 u10 10) u28 28),(R (R Z1575 u27 27) u63 63),(R u101 (R u85 Z2742 85) 101),Z3962⟩,⟨Z825,Z1808,(R (R Z3182 u61 61) u64 64),Z4048⟩,⟨(R u85 Z1069 85),(R u120 Z2043 120),Z3503,Z4165⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1157 85),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3601⟩,⟨Z402,Z1433,(R Z2592 u122 122),Z3905⟩,⟨(R u74 Z709 74),(R (R Z1628 u28 28) u64 64),(R u127 (R u120 Z2840 120) 127),Z3988⟩,⟨Z925,(R u37 Z1875 37),(R u127 Z3297 127),Z4089⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1215 120),(R u106 Z2362 106),Z3658⟩,⟨(R u74 Z499 74),Z1513,Z2656,Z3926⟩,⟨Z784,Z1659,(R u121 Z2939 121),Z4011⟩,⟨Z989,(R u37 Z1910 37),Z3319,Z4111⟩⟩,⟨⟨Z176,(R u121 (R u91 Z1274 91) 121),(R u111 Z2415 111),Z3764⟩,⟨Z542,Z1540,(R u120 Z2684 120),Z3946⟩,⟨Z813,(R u106 Z1758 106),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4032⟩,⟨(R u21 Z1046 21),(R u111 (R u101 Z1995 101) 111),Z3437,Z4142⟩⟩,⟨⟨Z286,(R (R u91 Z1389 91) u123 123),(R (R Z2461 u44 44) u64 64),Z3864⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),(R u127 Z1583 127),Z2771,Z3967⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,(R Z3207 u122 122),Z4069⟩,⟨(R u21 Z1080 21),(R u120 Z2049 120),Z3512,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1168 85),(R (R Z2220 u108 108) u123 123),Z3610⟩,⟨(R u1 Z417 1),(R u21 Z1449 21),Z2627,Z3910⟩,⟨(R Z748 u47 47),Z1634,(R u120 Z2887 120),Z3992⟩,⟨Z932,(R u101 Z1889 101),(R u120 Z3301 120),Z4093⟩⟩,⟨⟨Z139,Z1219,Z2370,Z3668⟩,⟨(R u106 (R u74 Z503 74) 106),Z1518,Z2663,Z3931⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),(R u121 Z2943 121),Z4017⟩,⟨(R Z1013 u28 28),(R u101 Z1934 101),Z3325,Z4126⟩⟩,⟨⟨Z180,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u127 (R u111 Z2420 111) 127),Z3810⟩,⟨(R u91 Z548 91),Z1545,Z2689,Z3951⟩,⟨Z817,Z1773,(R u121 Z3138 121),Z4038⟩,⟨(R u21 Z1057 21),(R u111 (R u101 Z1999 101) 111),Z3456,Z4148⟩⟩,⟨⟨(R Z294 u69 69),(R (R u91 Z1393 91) u123 123),(R u121 Z2516 121),Z3875⟩,⟨Z621,Z1587,(R u120 Z2791 120),Z3972⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1842 u44 44),(R u127 Z3246 127),Z4073⟩,⟨(R u85 Z1106 85),(R u120 Z2053 120),Z3521,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1112 85),Z2059,Z3546⟩,⟨Z343,(R u91 Z1425 91),(R (R Z2563 u49 49) u58 58),Z3897⟩,⟨Z681,(R u91 Z1596 91),Z2796,Z3978⟩,⟨Z898,(R Z1865 u108 108),(R u127 (R Z3259 u123 123) 127),Z4080⟩⟩,⟨⟨(R u1 Z102 1),Z1190,Z2332,Z3619⟩,⟨(R u106 (R u74 Z489 74) 106),Z1496,(R Z2645 u123 123),Z3918⟩,⟨Z777,Z1652,(R u120 Z2904 120),Z4000⟩,⟨(R u91 Z970 91),(R u101 Z1895 101),Z3306,Z4100⟩⟩,⟨⟨Z156,(R u120 Z1224 120),Z2375,Z3716⟩,⟨Z513,Z1529,Z2677,Z3937⟩,⟨Z794,(R Z1734 u42 42),(R u59 (R u57 Z3013 57) 59),Z4024⟩,⟨Z1036,(R u101 Z1939 101),Z3339,Z4133⟩⟩,⟨⟨Z186,(R u74 Z1328 74),(R u127 (R u111 Z2427 111) 127),Z3830⟩,⟨(R u91 Z558 91),Z1553,Z2697,Z3956⟩,⟨Z822,Z1799,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4044⟩,⟨(R u85 Z1064 85),Z2029,Z3498,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1132 21),(R u121 Z2102 121),Z3568⟩,⟨Z371,(R u91 Z1429 91),(R Z2588 u122 122),Z3901⟩,⟨(R Z694 u10 10),Z1606,(R u127 (R u120 Z2837 120) 127),Z3983⟩,⟨Z920,(R Z1869 u108 108),(R u127 Z3294 127),Z4086⟩⟩,⟨⟨(R u65 Z118 65),(R Z1205 u56 56),(R Z2354 u42 42),Z3641⟩,⟨(R u74 Z496 74),Z1507,Z2650,Z3922⟩,⟨Z781,Z1656,(R u120 Z2909 120),Z4004⟩,⟨(R u91 Z980 91),(R u101 (R Z1904 u69 69) 101),(R u120 Z3310 120),Z4107⟩⟩,⟨⟨Z161,Z1229,(R u111 Z2412 111),Z3760⟩,⟨Z521,Z1537,Z2681,Z3942⟩,⟨Z806,(R u106 Z1752 106),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4028⟩,⟨Z1040,(R u101 Z1985 101),Z3433,Z4138⟩⟩,⟨⟨Z192,(R u91 Z1373 91),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3861⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),(R (R Z1579 u27 27) u63 63),(R u101 (R u85 Z2745 85) 101),Z3963⟩,⟨Z827,Z1811,(R (R Z3184 u58 58) u64 64),Z4065⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2045 120),Z3506,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1158 85),Z2170,Z3602⟩,⟨Z403,Z1438,(R Z2593 u122 122),Z3906⟩,⟨(R u74 Z714 74),(R (R Z1629 u28 28) u64 64),(R u127 (R u120 Z2841 120) 127),Z3989⟩,⟨Z927,(R u37 Z1879 37),(R u127 (R u120 Z3298 120) 127),Z4090⟩⟩,⟨⟨(R u65 Z128 65),Z1216,(R u106 Z2366 106),Z3660⟩,⟨(R u106 (R u74 Z500 74) 106),Z1514,Z2657,Z3927⟩,⟨Z785,(R u37 (R u1 Z1666 1) 37),(R u121 Z2940 121),Z4012⟩,⟨Z1001,(R u37 Z1913 37),Z3321,Z4112⟩⟩,⟨⟨Z177,(R u121 (R u91 Z1277 91) 121),(R u127 (R u111 Z2416 111) 127),Z3776⟩,⟨(R u91 Z544 91),Z1541,(R u120 Z2685 120),Z3947⟩,⟨Z814,Z1761,(R (R Z3103 u108 108) u123 123),Z4035⟩,⟨(R u21 Z1048 21),(R u101 Z1996 101),Z3439,Z4143⟩⟩,⟨⟨Z288,(R (R u91 Z1390 91) u123 123),(R u111 Z2465 111),Z3866⟩,⟨(R u74 Z592 74),(R u91 Z1584 91),(R Z2776 u56 56),Z3968⟩,⟨(R u85 (R u65 Z862 65) 85),Z1818,(R Z3209 u122 122),Z4070⟩,⟨(R u21 Z1085 21),Z2050,Z3515,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u85 Z1171 85),(R u111 (R u101 Z2304 101) 111),Z3613⟩,⟨(R u74 (R u65 Z434 65) 74),(R u21 Z1455 21),Z2630,Z3911⟩,⟨(R Z749 u47 47),Z1635,(R u120 Z2888 120),Z3993⟩,⟨Z933,(R u101 Z1890 101),Z3302,Z4094⟩⟩,⟨⟨Z141,Z1220,Z2371,Z3670⟩,⟨(R u106 (R u74 Z504 74) 106),Z1519,Z2667,Z3932⟩,⟨Z789,(R u101 (R u65 Z1703 65) 101),(R u121 Z2944 121),Z4019⟩,⟨(R Z1014 u28 28),(R u101 Z1935 101),Z3327,Z4127⟩⟩,⟨⟨Z181,(R (R (R (R Z1311 u10 10) u25 25) u28 28) u58 58),(R u111 Z2421 111),Z3811⟩,⟨(R u91 Z550 91),Z1546,(R u120 Z2690 120),Z3952⟩,⟨Z818,Z1774,(R u127 (R u121 Z3143 121) 127),Z4040⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,Z3458,Z4149⟩⟩,⟨⟨Z300,(R u91 Z1421 91),Z2537,Z3876⟩,⟨Z622,(R u127 Z1588 127),(R u120 Z2792 120),Z3973⟩,⟨Z883,(R Z1843 u44 44),(R u127 (R u111 Z3247 111) 127),Z4074⟩,⟨(R u85 Z1108 85),(R u120 Z2054 120),Z3522,(R u85 Z1108 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
