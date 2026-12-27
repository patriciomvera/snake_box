import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2743080 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408153) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 12214362166) (lf 99517413499013) (lf 99517413499013)) (lf 69823216672799) (lf 140202699579551)) (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 12685025453) (lf 136354743648356) (lf 12685025453) (lf 12685025453)) (lf 1859779) (lf 2056427)) (node (node (lf 2080563207) (lf 3375485) (lf 2080563207) (lf 2080563207)) (lf 1466419) (lf 6375989319) (lf 974931)) (node (node (lf 86441664369572614550765582) (lf 131951999451166) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1116998273120780456) (lf 122060220809366) (lf 14093884496544902529086))) (node (node (node (lf 4630585349) (lf 3309861) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 125357211287616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015642808479) (lf 1153045214564843680)) (node (node (lf 9961593105863934074886) (lf 3490139) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 7449468967) (lf 17047576702) (lf 7449468967) (lf 7449468967)) (lf 13893165191) (lf 8855504637150434525356)) (node (node (lf 819742003734659206) (lf 9663963152) (lf 819742003734659206) (lf 819742003734659206)) (lf 11363716799950764785700) (lf 1712209) (lf 8389599349)) (node (node (lf 6509830175) (lf 14362632278) (lf 6509830175) (lf 6509830175)) (lf 68723839311931) (lf 16846151899) (lf 141304358969585))) (node (node (node (lf 1105927) (lf 3522861) (lf 1105927) (lf 1105927)) (node (lf 1333091880732508196) (lf 1925187) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1441187618913386528) (lf 13208400238163494748198)) (node (node (lf 7674638256168252850316) (lf 3408231) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189333009) (lf 647245) (lf 140203907735759)) (node (node (lf 50029859659795) (lf 86871887822876) (lf 50029859659795) (lf 50029859659795)) (lf 1499191) (lf 14027432081) (lf 2039929)) (node (node (lf 106113677910161) (lf 17046683683) (lf 106113677910161) (lf 106113677910161)) (lf 106115557187741) (lf 2072733) (lf 9482770506747171700960))) (node (node (node (lf 13355901063) (lf 3277119) (lf 13355901063) (lf 13355901063)) (node (lf 1925293) (lf 131955757547606) (lf 1925293) (lf 1925293)) (lf 141300197695665) (lf 2040037)) (node (node (lf 29139004465171) (lf 3539313) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783057) (lf 7315529805) (lf 1657386792662171728)) (node (node (lf 88521223397525) (lf 136349911810076) (lf 88521223397525) (lf 88521223397525)) (lf 855785096552530070) (lf 14698569875) (lf 9372081034554964132026)) (node (node (lf 1466531) (lf 139649252048936) (lf 1466531) (lf 1466531)) (lf 9298023808193998979228) (lf 105784551419033653416149022) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 125356540198966) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 106115691405495) (lf 9371954918371161129118)) (node (node (lf 9887797121270329483268) (lf 3244363) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11611185293) (lf 15772467302) (lf 11611185293) (lf 11611185293)) (lf 1679557) (lf 62129722662957)) (node (node (lf 5838659591) (lf 3473789) (lf 5838659591) (lf 5838659591)) (lf 3959873587) (lf 7449731087) (lf 1007667)) (node (node (lf 105014166282383) (lf 11274616867) (lf 105014166282383) (lf 105014166282383)) (lf 4094124059) (lf 8120967255) (lf 115457101795695841518534718))) (node (node (node (lf 4630814725) (lf 3408169) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360903) (lf 131954281152576) (lf 100617059360903) (lf 100617059360903)) (lf 7084410014100092207262) (lf 1876069)) (node (node (lf 96217938927759) (lf 3375457) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819243183) (lf 138555109113976) (lf 12819243183) (lf 12819243183)) (lf 127008023109831) (lf 69826572574823)) (node (node (lf 1543675913) (lf 105562780467216) (lf 1543675913) (lf 1543675913)) (lf 11363716799950764670996) (lf 62127843418129) (lf 8389566517)) (node (node (lf 4362346525) (lf 15302156388) (lf 4362346525) (lf 4362346525)) (lf 35738221977645) (lf 15101288605) (lf 141304358904001))) (node (node (node (lf 4764852231) (lf 3424565) (lf 4764852231) (lf 4764852231)) (node (lf 11342766245) (lf 16107724912) (lf 11342766245) (lf 11342766245)) (lf 141300197744829) (lf 16040911047)) (node (node (lf 1812111379) (lf 3539303) (lf 1812111379) (lf 1812111379)) (lf 26941055115281) (lf 1695949) (lf 140203773452463)) (node (node (lf 102815008792731) (lf 98966515908636) (lf 102815008792731) (lf 102815008792731)) (lf 11437512784544503578662) (lf 16174948497) (lf 2056315)) (node (node (lf 123708011454621) (lf 105564391079976) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138605) (lf 69825498701915) (lf 9482770504547611443392))) (node (node (node (lf 1140924423) (lf 3440961) (lf 1140924423) (lf 1140924423)) (node (lf 1532067) (lf 125359358771296) (lf 1532067) (lf 1532067)) (lf 9445602264933595545760) (lf 16712081577)) (node (node (lf 29139004465157) (lf 3473779) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766673) (lf 12249124497688531337228) (lf 16175194349)) (node (node (lf 12684861595) (lf 10940039198) (lf 12684861595) (lf 12684861595)) (lf 106115288719541) (lf 14094467220) (lf 14020088513050675347516)) (node (node (lf 55528357437477) (lf 13087703092) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956091) (lf 123710025195679) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 131953610063926) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372703) (lf 6510338081)) (node (node (lf 112711552868493) (lf 3211601) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218125) (lf 139653412798566) (lf 15906218125) (lf 15906218125)) (lf 15369543813) (lf 68726792429613)) (node (node (lf 47832447049751) (lf 3383707) (lf 47832447049751) (lf 47832447049751)) (lf 12550840499) (lf 14027448463) (lf 111830139851395718072385586)) (node (node (lf 8191210140627843072142) (lf 12214255651) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8254873627) (lf 189124053827670) (lf 1153061709118554302))) (node (node (node (lf 11074084997) (lf 3522857) (lf 11074084997) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 14362001475) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356260913) (lf 13134604253569890156580)) (node (node (lf 927837191354310790) (lf 3514795) (lf 927837191354310790) (lf 927837191354310790)) (lf 11745419407) (lf 8486466157489704943750) (lf 69826572574767)) (node (node (lf 188425) (lf 123154966773776) (lf 188425) (lf 188425)) (lf 103916265447573) (lf 15101206735) (lf 8121147479)) (node (node (lf 53330676293661) (lf 1335403) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 1843405) (lf 141304224751809))) (node (node (node (lf 79187223900077411688054791) (lf 3359031) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12416589993) (lf 16913031292) (lf 12416589993) (lf 12416589993)) (lf 106115691323553) (lf 16712081639)) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (lf 62125695672337) (lf 1695939) (lf 8855513644349823500462)) (node (node (lf 981886983818403986) (lf 13087506460) (lf 981886983818403986) (lf 981886983818403986)) (lf 93696104730988573316399126) (lf 6107619411) (lf 8523833435)) (node (node (lf 1008911880453079196) (lf 123156577386536) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139101174472877) (lf 53332689936415) (lf 3227907))) (node (node (node (lf 2751602697) (lf 3547567) (lf 2751602697) (lf 2751602697)) (node (lf 3288703013) (lf 131956428636256) (lf 3288703013) (lf 3288703013)) (lf 1597507) (lf 1925227)) (node (node (lf 99516339626117) (lf 3375481) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607913) (lf 1941709) (lf 9445818464107209818288)) (node (node (lf 6936696433977169445004) (lf 105563719991326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184567) (lf 6376054855) (lf 1711436585663037500)) (node (node (lf 55528894341157) (lf 126455917625396) (lf 55528894341157) (lf 55528894341157)) (lf 35738356146207) (lf 140202833862863) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3490079) (lf 1597587) (lf 1597587)) (node (lf 56627600613383) (lf 12885450816) (lf 56627600613383) (lf 56627600613383)) (lf 140200686117023) (lf 15101321377)) (node (node (lf 1171471) (lf 3539287) (lf 1171471) (lf 1171471)) (node (lf 4228259887) (lf 16644923512) (lf 4228259887) (lf 4228259887)) (lf 56630687883271) (lf 139104396091565)) (node (node (lf 100615985488007) (lf 3506559) (lf 100615985488007) (lf 100615985488007)) (lf 6863008549520194945170) (lf 16040845519) (lf 1859795)) (node (node (lf 18144022470673) (lf 1597475) (lf 18144022470673) (lf 18144022470673)) (lf 16845889723) (lf 1827035) (lf 141304359002361))) (node (node (node (lf 13221601413) (lf 3260715) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 15301640259) (lf 26940786663461) (lf 26940786663461)) (lf 1441187619047702576) (lf 1892455)) (node (node (lf 82209907429036952849055752) (lf 3424613) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040452239) (lf 1630345) (lf 110621361578709332567638062)) (node (node (lf 1269787) (lf 131951059927056) (lf 1269787) (lf 1269787)) (lf 846777897163571348) (lf 123709085573265) (lf 8523800631)) (node (node (lf 53330676293649) (lf 16643981347) (lf 53330676293649) (lf 53330676293649)) (lf 68723570810909) (lf 15101173917) (lf 141303956250849))) (node (node (node (lf 13355786375) (lf 3506487) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380318609442) (lf 125358687682646) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 141300197728441) (lf 1892521)) (node (node (lf 7748434236364146507923) (lf 3441009) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446929) (lf 1925339) (lf 62129856946257)) (node (node (lf 85835946946058649289785356) (lf 126454307012636) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 101717107859607) (lf 1794259) (lf 16980599003)) (node (node (lf 417827) (lf 15771959336) (lf 417827) (lf 417827)) (lf 139100905971869) (lf 69825364451359) (lf 3350935))) (node (node (node (lf 9731907717) (lf 3293509) (lf 9731907717) (lf 9731907717)) (node (lf 7315365933) (lf 126459138850916) (lf 7315365933) (lf 7315365933)) (lf 811075) (lf 1007723)) (node (node (lf 810733704834072708) (lf 3473785) (lf 810733704834072708) (lf 810733704834072708)) (lf 8855234388183685070992) (lf 5436465223) (lf 958547)) (node (node (lf 52231030431771) (lf 123155906297886) (lf 52231030431771) (lf 52231030431771)) (lf 136901614280873) (lf 47834326425623) (lf 1153060609606910140)) (node (node (lf 88255274378863047984037892) (lf 136351522422836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705591) (lf 122610245099679) (lf 3457297))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 13087719478) (lf 125906229502117) (lf 125906229502117)) (lf 69823216607263) (lf 140202699514015)) (node (node (lf 15944059559941) (lf 3342663) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879686285) (lf 138553766936676) (lf 11879686285) (lf 11879686285)) (lf 1613893) (lf 1941613)) (node (node (lf 3691241495) (lf 3391869) (lf 3691241495) (lf 3691241495)) (lf 3691421747) (lf 7449731143) (lf 974899)) (node (node (lf 105014166282395) (lf 136350046027806) (lf 105014166282395) (lf 105014166282395)) (lf 1116998273120764072) (lf 118211594469526) (lf 14093884496544902398014))) (node (node (node (lf 4630618117) (lf 3211559) (lf 4630618117) (lf 4630618117)) (node (lf 100617059377319) (lf 126456722931776) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 1859683)) (node (node (lf 9961593105864873598982) (lf 3211615) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7449600047) (lf 136355548954736) (lf 7449600047) (lf 7449600047)) (lf 15503909063) (lf 9298240007368015970476)) (node (node (lf 963857191810515078) (lf 10939924496) (lf 963857191810515078) (lf 963857191810515078)) (lf 11363716799950764785684) (lf 62128917192783) (lf 8121131109)) (node (node (lf 35736342749201) (lf 15033172003) (lf 35736342749201) (lf 35736342749201)) (lf 33539064504349) (lf 14967070875) (lf 141304358969569))) (node (node (node (lf 1006706695) (lf 3178801) (lf 1006706695) (lf 1006706695)) (node (lf 1333088032240467976) (lf 1597547) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 106115691421881) (lf 13208400242012120989734)) (node (node (lf 7674638256168252850312) (lf 3424615) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 745549) (lf 140203907735727)) (node (node (lf 10404369013426366930962) (lf 10469269532) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 34638307680295) (lf 132506252353741) (lf 206716307161204)) (node (node (lf 123705863954577) (lf 17046986878) (lf 123705863954577) (lf 123705863954577)) (lf 139101174472891) (lf 16980222109) (lf 9482770506747171700928))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 1433763) (lf 136353804124246) (lf 1433763) (lf 1433763)) (lf 141300197630113) (lf 16711983273)) (node (node (lf 1946329093) (lf 3359091) (lf 1946329093) (lf 1946329093)) (lf 132504104607919) (lf 7315497029) (lf 1657386792662171696)) (node (node (lf 103914386186389) (lf 138548935098396) (lf 103914386186389) (lf 103914386186389)) (lf 828762948696850582) (lf 1728709) (lf 2072701)) (node (node (lf 1859747) (lf 100067638165556) (lf 1859747) (lf 1859747)) (lf 1564735) (lf 105785658223678075989245982) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 126456051843126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405471) (lf 9371954918370892693662)) (node (node (lf 86321394720901) (lf 3293515) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906218149) (lf 131956831289446) (lf 15906218149) (lf 15906218149)) (lf 13758931077) (lf 68727060930637)) (node (node (lf 5838921751) (lf 3506557) (lf 5838921751) (lf 5838921751)) (lf 3691405331) (lf 14027448519) (lf 811091)) (node (node (lf 8191075032088930599054) (lf 11275624488) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8254890043) (lf 794711) (lf 141304358985951))) (node (node (node (lf 78582687194285503361908741) (lf 3424553) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 127005875364007) (lf 136352327729216) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588751483038) (lf 59930162274341)) (node (node (lf 113810124972175) (lf 3408225) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702671) (lf 139654620758136) (lf 11879702671) (lf 11879702671)) (lf 118211393151111) (lf 62129856897103)) (node (node (lf 188437) (lf 9664225296) (lf 188437) (lf 188437)) (lf 103916265447603) (lf 62128917192721) (lf 7852564533)) (node (node (lf 6509830173) (lf 15435874339) (lf 6509830173) (lf 6509830173)) (lf 35738221977629) (lf 2072795) (lf 141304358772929))) (node (node (node (lf 2617434119) (lf 3473717) (lf 2617434119) (lf 2617434119)) (node (lf 11879653543) (lf 16643981379) (lf 11879653543) (lf 11879653543)) (lf 106115691389105) (lf 1071983720075411622)) (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695672361) (lf 1679555) (lf 131407143362735)) (node (node (lf 120407194837147) (lf 100066027552796) (lf 120407194837147) (lf 120407194837147)) (lf 11437512784544503578646) (lf 132506252353681) (lf 8523849851)) (node (node (lf 123708011454609) (lf 11274838056) (lf 123708011454609) (lf 123708011454609)) (lf 106115557138589) (lf 53332690034719) (lf 3162371))) (node (node (node (lf 2751537159) (lf 3473729) (lf 2751537159) (lf 2751537159)) (node (lf 1925307) (lf 126458870415456) (lf 1925307) (lf 1925307)) (lf 9445602264933595480224) (lf 1974441)) (node (node (lf 99516339626131) (lf 3506547) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607917) (lf 1712333) (lf 17248952557)) (node (node (lf 103914654638229) (lf 92369580261406) (lf 103914654638229) (lf 103914654638229)) (lf 101717107974313) (lf 1761367) (lf 1711436586065756220)) (node (node (lf 29139809902597) (lf 117659824472116) (lf 29139809902597) (lf 29139809902597)) (lf 35738356211759) (lf 123710025162959) (lf 3178765)))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 136351656640566) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117047) (lf 1585320401457250336)) (node (node (lf 112711552835717) (lf 3293521) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 16107044971) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1630279) (lf 110016824881924623630434348)) (node (node (lf 100615985488019) (lf 3408255) (lf 100615985488019) (lf 100615985488019)) (lf 12148170899) (lf 14966972615) (lf 2056419)) (node (node (lf 8191210140077751713934) (lf 12215148598) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12819341499) (lf 1794139) (lf 1153061709118423230))) (node (node (node (lf 13221568645) (lf 3162411) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 14362894422) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 35738356260897) (lf 13134604257418382180388)) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 1630405) (lf 69826438291535)) (node (node (lf 270357) (lf 125353990062096) (lf 270357) (lf 270357)) (lf 101716973625493) (lf 16174948559) (lf 8121147447)) (node (node (lf 4362346513) (lf 1925283) (lf 4362346513) (lf 4362346513)) (lf 68723839311901) (lf 2072801) (lf 141304224686305))) (node (node (node (lf 9597689991) (lf 3408183) (lf 9597689991) (lf 9597689991)) (node (lf 12416524425) (lf 17046683715) (lf 12416524425) (lf 12416524425)) (lf 141300197744817) (lf 1974503)) (node (node (lf 14161191059) (lf 3342703) (lf 14161191059) (lf 14161191059)) (lf 35737416572945) (lf 1794255) (lf 9372026984762365821102)) (node (node (lf 981886983952621714) (lf 117658213859356) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015777091763) (lf 5839151123) (lf 8523833403)) (node (node (lf 1335331) (lf 125355600674856) (lf 1335331) (lf 1335331)) (lf 139101174472861) (lf 69825498701855) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 3178821) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4094042157) (lf 136354475212896) (lf 4094042157) (lf 4094042157)) (lf 565315) (lf 893035)) (node (node (lf 10537312389) (lf 3408249) (lf 10537312389) (lf 10537312389)) (lf 132503030800529) (lf 1679501) (lf 974965)) (node (node (lf 1302559) (lf 10603749406) (lf 1302559) (lf 1302559)) (lf 136901614297257) (lf 6376054807) (lf 17249050875)) (node (node (lf 55528357404677) (lf 12080472116) (lf 55528357404677) (lf 55528357404677)) (lf 69823350956079) (lf 123710025097375) (lf 3244303)))) (node (node (node (node (lf 873787397950718084) (lf 3522847) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 13087801408) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 17248821457)) (node (node (lf 17043571204103) (lf 3227993) (lf 17043571204103) (lf 17043571204103)) (node (lf 3288719375) (lf 16912449643) (lf 3288719375) (lf 3288719375)) (lf 12027664488512300269574) (lf 132507057627309)) (node (node (lf 118208171532423) (lf 3539327) (lf 118208171532423) (lf 118208171532423)) (lf 1482805) (lf 14966972559) (lf 1859763)) (node (node (lf 35736342749213) (lf 1335363) (lf 35736342749213) (lf 35736342749213)) (lf 1548349) (lf 1794259) (lf 141304359002353))) (node (node (node (lf 11074183301) (lf 3309867) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 15302418532) (lf 22542605918217) (lf 22542605918217)) (lf 1441187619047702560) (lf 56631493189671)) (node (node (lf 6493974569610265067656) (lf 3457381) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8781505959783715618958) (lf 1613961) (lf 110621361574202983892762670)) (node (node (lf 17044376608787) (lf 136349106503696) (lf 17044376608787) (lf 17044376608787)) (lf 828761849185206420) (lf 132505178595473) (lf 7986798679)) (node (node (lf 88521357631633) (lf 16644333688) (lf 88521357631633) (lf 88521357631633)) (lf 68723570745373) (lf 16980385949) (lf 141303956250817))) (node (node (node (lf 10134610055) (lf 3522871) (lf 10134610055) (lf 10134610055)) (node (lf 1433773) (lf 126458199326806) (lf 1433773) (lf 1433773)) (lf 106115557105825) (lf 16712081637)) (node (node (lf 1220629) (lf 3457393) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 1053962173398220994) (lf 62129856946225)) (node (node (lf 10478020867438799962132) (lf 10469859356) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 105015642841239) (lf 1728659) (lf 16980598971)) (node (node (lf 811043) (lf 131952670539816) (lf 811043) (lf 811043)) (lf 7084401006900703232156) (lf 69825364418639) (lf 3416479))) (node (node (node (lf 11342520453) (lf 3342661) (lf 11342520453) (lf 11342520453)) (node (lf 7315234829) (lf 15301697636) (lf 7315234829) (lf 7315234829)) (lf 1614019) (lf 1941739)) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 6376005711) (lf 958515)) (node (node (lf 86440483642843358226989070) (lf 125354929586206) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 136902151184553) (lf 103367511432038389123694614) (lf 2089087)) (node (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 140202699612319) (lf 3358995))))) (node (node (node (node (node (lf 286727) (lf 3473689) (lf 286727) (lf 286727)) (node (lf 125906229436549) (lf 117659958689846) (lf 125906229436549) (lf 125906229436549)) (lf 96114251527134608856825886) (lf 8265145767599913156766)) (node (node (lf 24740957921293) (lf 3162443) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906250925) (lf 139653278580836) (lf 15906250925) (lf 15906250925)) (lf 55530505150469) (lf 68727060930661)) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (lf 3959857203) (lf 5302181903) (lf 1007715)) (node (node (lf 105014166282391) (lf 138549069316126) (lf 105014166282391) (lf 105014166282391)) (lf 4228358203) (lf 122060220711062) (lf 14093884496544365527102))) (node (node (node (lf 2483200005) (lf 3227943) (lf 2483200005) (lf 2483200005)) (node (lf 100616656707719) (lf 12885778496) (lf 100616656707719) (lf 100616656707719)) (lf 140200551833759) (lf 6913040483)) (node (node (lf 87420906365063) (lf 3318163) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449468943) (lf 138554572243056) (lf 7449468943) (lf 7449468943)) (lf 14430036103) (lf 9298226494919463764140)) (node (node (lf 963870386419851410) (lf 92368640737296) (lf 963870386419851410) (lf 963870386419851410)) (lf 11363716796102272647188) (lf 53331750412305) (lf 8121131061)) (node (node (lf 53330676293663) (lf 15033720928) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860085) (lf 1843419) (lf 141304358969537))) (node (node (node (lf 2617319431) (lf 3375413) (lf 2617319431) (lf 2617319431)) (node (lf 1333091880732508168) (lf 1925315) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 106115691421873) (lf 108203214782563297027211302)) (node (node (lf 7674638256168252833928) (lf 3457383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 745551) (lf 132507191861423)) (node (node (lf 10404369013426501148690) (lf 10940022812) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 34638307581975) (lf 16175079633) (lf 17249018041)) (node (node (lf 123708011454623) (lf 98967321215016) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665309) (lf 1135030266031079580) (lf 9482770506747171569856))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1532079) (lf 138552827412566) (lf 1532079) (lf 1532079)) (lf 7121298999747529801888) (lf 1876137)) (node (node (lf 3557007381) (lf 3391859) (lf 3557007381) (lf 3557007381)) (lf 132503030849681) (lf 5167947789) (lf 1657386792661942320)) (node (node (lf 10537361557) (lf 139648446742556) (lf 10537361557) (lf 10537361557)) (lf 855785096552431766) (lf 1728661) (lf 68727732019261)) (node (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (lf 35738356244535) (lf 123710025195735) (lf 3490055)))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 12214689846) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117051) (lf 1843297)) (node (node (lf 95117487743109) (lf 3342667) (lf 95117487743109) (lf 95117487743109)) (node (lf 12684992653) (lf 136354877866086) (lf 12684992653) (lf 12684992653)) (lf 1876165) (lf 68727060930605)) (node (node (lf 47830836371475) (lf 3539325) (lf 47830836371475) (lf 47830836371475)) (lf 3959840787) (lf 14966989007) (lf 811059)) (node (node (lf 8191210140627843104918) (lf 12080021539) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341787) (lf 991319) (lf 141304358985919))) (node (node (node (lf 9463472261) (lf 3457321) (lf 9463472261) (lf 9463472261)) (node (lf 127005338427527) (lf 138551351017536) (lf 127005338427527) (lf 127005338427527)) (lf 9371806279240076607646) (lf 13134604257418382426180)) (node (node (lf 113810124955783) (lf 3473761) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040468655) (lf 139654889193596) (lf 16040468655) (lf 16040468655)) (lf 127007486173319) (lf 62129856897071)) (node (node (lf 2214780937) (lf 13087408144) (lf 2214780937) (lf 2214780937)) (lf 101716973740181) (lf 12396644407632502292496) (lf 8523817079)) (node (node (lf 35736342732817) (lf 15436374118) (lf 35736342732817) (lf 35736342732817)) (lf 68723839311925) (lf 1794205) (lf 141304224751857))) (node (node (node (lf 4764917767) (lf 3506485) (lf 4764917767) (lf 4764917767)) (node (lf 101716168335497) (lf 16644595832) (lf 101716168335497) (lf 101716168335497)) (lf 106115691389089) (lf 16711999717)) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 1794253) (lf 140203773255855)) (node (node (lf 102815008776339) (lf 105563585773596) (lf 102815008776339) (lf 102815008776339)) (lf 11437512780695877238806) (lf 8855446076609906966672) (lf 8389615707)) (node (node (lf 864779649745649808) (lf 13087604776) (lf 864779649745649808) (lf 864779649745649808)) (lf 139101174472885) (lf 69825498701911) (lf 3187075))) (node (node (node (lf 1140924421) (lf 3506497) (lf 1140924421) (lf 1140924421)) (node (lf 1053944579064430754) (lf 15033262176) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 9445602264933327044768) (lf 2039977)) (node (node (lf 10537312403) (lf 3539315) (lf 10537312403) (lf 10537312403)) (lf 132503030833297) (lf 14027432077) (lf 17248952497)) (node (node (lf 10805813397) (lf 98966650126366) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 6376054867) (lf 1711436586065690684)) (node (node (lf 55528894308389) (lf 123157382692916) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211743) (lf 140202833862871) (lf 3293453)))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1597575) (lf 1597575)) (node (lf 30239321546759) (lf 138550679928886) (lf 30239321546759) (lf 30239321546759)) (lf 106115691307167) (lf 15101321425)) (node (node (lf 918820095555379332) (lf 3359063) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1433647) (lf 16108052592) (lf 1433647) (lf 1433647)) (lf 56630687948871) (lf 139104396091621)) (node (node (lf 118208171532435) (lf 3441023) (lf 118208171532435) (lf 118208171532435)) (lf 12550856883) (lf 16040714439) (lf 2056403)) (node (node (lf 1318945) (lf 12885426211) (lf 1318945) (lf 1318945)) (lf 16845873339) (lf 6107586587) (lf 1153061708313116862))) (node (node (node (lf 10000375941) (lf 3195179) (lf 10000375941) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 15033172035) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738221944865) (lf 15906676901)) (node (node (lf 44533509398543) (lf 3375461) (lf 44533509398543) (lf 44533509398543)) (lf 12819226767) (lf 13356277897) (lf 69826438291503)) (node (node (lf 270345) (lf 126453501706256) (lf 270345) (lf 270345)) (lf 103915996881045) (lf 14027448465) (lf 8523800679)) (node (node (lf 6509830161) (lf 16107044899) (lf 6509830161) (lf 6509830161)) (lf 33538661785629) (lf 1843357) (lf 141304224686273))) (node (node (node (lf 10134560903) (lf 3424567) (lf 10134560903) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 17047249022) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744801) (lf 2040039)) (node (node (lf 10403111059) (lf 3375473) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 1925327) (lf 9372022478413690945710)) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (lf 101717107957911) (lf 6107586579) (lf 8255135803)) (node (node (lf 303139) (lf 126455112319016) (lf 303139) (lf 303139)) (lf 103915996946589) (lf 69825364451415) (lf 3293443))) (node (node (node (lf 9731907719) (lf 3195205) (lf 9731907719) (lf 9731907719)) (node (lf 7315267629) (lf 138553498501216) (lf 7315267629) (lf 7315267629)) (lf 581699) (lf 909419)) (node (node (lf 12147990677) (lf 3424633) (lf 12147990677) (lf 12147990677)) (lf 132504104607889) (lf 15906480269) (lf 1007733)) (node (node (lf 34636696870935) (lf 13087522846) (lf 34636696870935) (lf 34636696870935)) (lf 106115288703145) (lf 5839052823) (lf 16980599021)) (node (node (lf 55528894275589) (lf 15772057652) (lf 55528894275589) (lf 55528894275589)) (lf 69823350956063) (lf 140202833862815) (lf 3293455)))) (node (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 56628540137479) (lf 117660629778496) (lf 56628540137479) (lf 56628540137479)) (lf 140200551866551) (lf 15101206689)) (node (node (lf 25840603766799) (lf 3293529) (lf 25840603766799) (lf 25840603766799)) (node (lf 7449485359) (lf 16913358972) (lf 7449485359) (lf 7449485359)) (lf 14430101703) (lf 139104127590573)) (node (node (lf 118209782210711) (lf 85771570872336) (lf 118209782210711) (lf 118209782210711)) (lf 33538661834773) (lf 16040714383) (lf 1728691)) (node (node (lf 2214846481) (lf 1597603) (lf 2214846481) (lf 2214846481)) (lf 35738222026805) (lf 2056411) (lf 141304359002337))) (node (node (node (lf 13221798021) (lf 3326251) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 15435874371) (lf 26940786663433) (lf 26940786663433)) (lf 11806208975238779502624) (lf 13208400242012121219142)) (node (node (lf 7674566190327676371080) (lf 3539301) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 1712265) (lf 140203907735783)) (node (node (lf 32437673631771) (lf 138548129792016) (lf 32437673631771) (lf 32437673631771)) (lf 846776247694688404) (lf 15101206733) (lf 7986798647)) (node (node (lf 106113677910173) (lf 16912449571) (lf 106113677910173) (lf 106113677910173)) (lf 95507501207548606221221916) (lf 2072781) (lf 141303956119745))) (node (node (node (lf 11208351879) (lf 3178813) (lf 11208351879) (lf 11208351879)) (node (lf 1417379) (lf 14362173526) (lf 1417379) (lf 1417379)) (lf 141300197728433) (lf 1974501)) (node (node (lf 1946329107) (lf 3482023) (lf 1946329107) (lf 1946329107)) (lf 91882494649641645491191824) (lf 1679437) (lf 62129856716849)) (node (node (lf 10478020867438799962124) (lf 15771861020) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 105015642742935) (lf 14698602707) (lf 17114816731)) (node (node (lf 1351843) (lf 136350717116456) (lf 1351843) (lf 1351843)) (lf 9298023808194401697948) (lf 69825364418591) (lf 3514795))) (node (node (node (lf 11342585993) (lf 3211591) (lf 11342585993) (lf 11342585993)) (node (lf 90673421238059478307602444) (lf 15772450916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1630403) (lf 1958123)) (node (node (lf 2080563219) (lf 3187075) (lf 2080563219) (lf 2080563219)) (lf 8855301943827497287824) (lf 7449747535) (lf 1007735)) (node (node (lf 86441664234464075638292494) (lf 126454441230366) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 864792845495992488) (lf 122609976533143) (lf 69826438225983)) (node (node (lf 99517145063557) (lf 139650057355316) (lf 99517145063557) (lf 99517145063557)) (lf 34638307647519) (lf 140202699579599) (lf 3490067))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490073) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 123157516910646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 96114251522628260181950494) (lf 9371954918371161194654)) (node (node (lf 42333143965709) (lf 3195211) (lf 42333143965709) (lf 42333143965709)) (node (lf 12684992677) (lf 15435915366) (lf 12684992677) (lf 12684992677)) (lf 1459208065340948484) (lf 62129722662989)) (node (node (lf 3691175943) (lf 3441021) (lf 3691175943) (lf 3691175943)) (lf 3557187603) (lf 7449862223) (lf 1007699)) (node (node (lf 122606352326807) (lf 139648580960286) (lf 122606352326807) (lf 122606352326807)) (lf 4094124083) (lf 999917328870719638) (lf 14093884494345342271550))) (node (node (node (lf 4630683653) (lf 3375401) (lf 4630683653) (lf 4630683653)) (node (lf 127005875314855) (lf 15772155968) (lf 127005875314855) (lf 127005875314855)) (lf 140200551768223) (lf 8634112179769926238370)) (node (node (lf 113809185431687) (lf 3342687) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702695) (lf 139654083887216) (lf 11879702695) (lf 11879702695)) (lf 15503777927) (lf 1957999)) (node (node (lf 963870386419851398) (lf 98965710602256) (lf 963870386419851398) (lf 963870386419851398)) (lf 93091568025196665124454420) (lf 62128917192781) (lf 8389566565)) (node (node (lf 2214830097) (lf 15301640227) (lf 2214830097) (lf 2214830097)) (lf 68723570860061) (lf 16980386011) (lf 141304358904033))) (node (node (node (lf 4764803079) (lf 3391797) (lf 4764803079) (lf 4764803079)) (node (lf 1333091880732491784) (lf 16107044931) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 106115691421857) (lf 15504007367)) (node (node (lf 1543675923) (lf 3506535) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 12175328519692063703106) (lf 140203773452495)) (node (node (lf 87421711769747) (lf 92369446043676) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579116744491030) (lf 15101206673) (lf 17181909176)) (node (node (lf 106113677893777) (lf 100066832859176) (lf 106113677893777) (lf 106113677893777)) (lf 139100906021045) (lf 1826911) (lf 9482770506746634698944))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 1925295) (lf 139652339056726) (lf 1925295) (lf 1925295)) (lf 9445602264933595545776) (lf 2040049)) (node (node (lf 3556941829) (lf 3424627) (lf 3556941829) (lf 3556941829)) (lf 106114751766697) (lf 7315496973) (lf 1657386792527724592)) (node (node (lf 10537361549) (lf 10603487262) (lf 10537361549) (lf 10537361549)) (lf 855784546461073558) (lf 1613973) (lf 1711436586065756268)) (node (node (lf 29140078370853) (lf 12080144436) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244511) (lf 140202833862875) (lf 3178761)))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 15772074038) (lf 1368103) (lf 1368103)) (lf 106115691372719) (lf 6510338129)) (node (node (lf 95118293082253) (lf 3440973) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906349229) (lf 138553901154406) (lf 15906349229) (lf 15906349229)) (lf 1613957) (lf 68726792429645)) (node (node (lf 47832446984211) (lf 3359103) (lf 47832446984211) (lf 47832446984211)) (lf 12282405043) (lf 16040730831) (lf 679987)) (node (node (lf 8191210140627843104910) (lf 12080930868) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8254906427) (lf 991329) (lf 1153061709118554334))) (node (node (node (lf 10000343173) (lf 3506473) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298439) (lf 139650862661696) (lf 127005875298439) (lf 127005875298439)) (lf 1581121) (lf 13134604257418382426148)) (node (node (lf 113811198697607) (lf 3490145) (lf 113811198697607) (lf 113811198697607)) (lf 12819226791) (lf 127008023044231) (lf 69826572574799)) (node (node (lf 270359) (lf 117657408552976) (lf 270359) (lf 270359)) (lf 103916265447589) (lf 12396716465226540220432) (lf 8121147495)) (node (node (lf 53328528777233) (lf 1925155) (lf 53328528777233) (lf 53328528777233)) (lf 35738221912093) (lf 16980336797) (lf 141304224751841))) (node (node (node (lf 4765048839) (lf 3522869) (lf 4765048839) (lf 4765048839)) (node (lf 11879653541) (lf 16912449603) (lf 11879653541) (lf 11879653541)) (lf 141300197744825) (lf 1892581)) (node (node (lf 10403094675) (lf 3244399) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 1925325) (lf 9372026984762366017710)) (node (node (lf 981886983952629915) (lf 10469531676) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437512784544503480342) (lf 1728595) (lf 8389615675)) (node (node (lf 1008894837821505680) (lf 117659019165736) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 106115557073053) (lf 69825498701903) (lf 3195139))) (node (node (node (lf 2751537157) (lf 3522881) (lf 2751537157) (lf 2751537157)) (node (lf 1417261) (lf 15772418144) (lf 1417261) (lf 1417261)) (lf 9445602263833815416992) (lf 1117024664420122792)) (node (node (lf 12147925139) (lf 3252619) (lf 12147925139) (lf 12147925139)) (lf 106114751733905) (lf 1679557) (lf 16174948529)) (node (node (lf 10537312397) (lf 100066161770526) (lf 10537312397) (lf 10537312397)) (lf 106115288719529) (lf 5839151175) (lf 14020088513050675347516)) (node (node (lf 55528088969221) (lf 125356405981236) (lf 55528088969221) (lf 55528088969221)) (lf 69823350956087) (lf 123710025162911) (lf 3326221)))) (node (node (node (node (lf 1335443) (lf 3408159) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 139650191573046) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117039) (lf 17248821471)) (node (node (lf 918828892453707908) (lf 3473751) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719399) (lf 16643981419) (lf 3288719399) (lf 3288719399)) (lf 56630151012359) (lf 139104396091597)) (node (node (lf 118209782145171) (lf 3473791) (lf 118209782145171) (lf 118209782145171)) (lf 12282388627) (lf 13893165199) (lf 2056371)) (node (node (lf 2214846493) (lf 12886237248) (lf 2214846493) (lf 2214846493)) (lf 12819325083) (lf 12765696389844703002650) (lf 1148555359906676926))) (node (node (node (lf 11074117765) (lf 3244331) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 15033983072) (lf 1384489) (lf 1384489)) (lf 11806208975238779502624) (lf 1062975421309026468)) (node (node (lf 82209907429036952849072136) (lf 3391845) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040583343) (lf 1712327) (lf 110620845065368920025317422)) (node (node (lf 1261025489326342152) (lf 15771762704) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 846777897163571364) (lf 132506252353743) (lf 8523800663)) (node (node (lf 6510092321) (lf 16107462768) (lf 6510092321) (lf 6510092321)) (lf 68723570810925) (lf 16980385997) (lf 141304224555201))) (node (node (node (lf 11208302727) (lf 3473719) (lf 11208302727) (lf 11208302727)) (node (lf 385069) (lf 123159664394326) (lf 385069) (lf 385069)) (lf 106115557171377) (lf 16711999657)) (node (node (lf 12013723795) (lf 3408241) (lf 12013723795) (lf 12013723795)) (lf 62125695639569) (lf 1794243) (lf 1974385)) (node (node (lf 33537051025429) (lf 125354795368476) (lf 33537051025429) (lf 33537051025429)) (lf 105015777091735) (lf 1761491) (lf 17114833147)) (node (node (lf 319523) (lf 11275165736) (lf 319523) (lf 319523)) (lf 139100905971885) (lf 52232909938719) (lf 3326211))) (node (node (node (lf 11342520455) (lf 3227973) (lf 11342520455) (lf 11342520455)) (node (lf 4094009381) (lf 139653010145376) (lf 4094009381) (lf 4094009381)) (lf 680003) (lf 876643)) (node (node (lf 12147925125) (lf 3449251) (lf 12147925125) (lf 12147925125)) (lf 8855301943827497320616) (lf 1695823) (lf 958563)) (node (node (lf 52228882915351) (lf 117658348077086) (lf 52228882915351) (lf 52228882915351)) (lf 136902151184565) (lf 52232641470535) (lf 17249050813)) (node (node (lf 88253503491431971867082756) (lf 131953475846196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576148511) (lf 140202699612375) (lf 3326223)))) (node (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 123158187999296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866527) (lf 17248821409)) (node (node (lf 43432789794823) (lf 3359067) (lf 43432789794823) (lf 43432789794823)) (node (lf 4228243495) (lf 17046683755) (lf 4228243495) (lf 4228243495)) (lf 15503843527) (lf 9298240007368016167116)) (node (node (lf 118209782145159) (lf 86871082516496) (lf 118209782145159) (lf 118209782145159)) (lf 11363464594523139899412) (lf 8781650092566125265038) (lf 137454121795762)) (node (node (lf 4362346527) (lf 14362001443) (lf 4362346527) (lf 4362346527)) (lf 35738222026781) (lf 1794203) (lf 141304359002305))) (node (node (node (lf 7231862348606289805445) (lf 3391789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 15436636262) (lf 26940786647049) (lf 26940786647049)) (lf 1441187619047604256) (lf 13208400242012121219110)) (node (node (lf 7674638247921714299016) (lf 3359079) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 114362498449544) (lf 132507192058063)) (node (node (lf 50029859676187) (lf 139647641436176) (lf 50029859676187) (lf 50029859676187)) (lf 846777897163456660) (lf 16174948557) (lf 7986667575)) (node (node (lf 123705863954589) (lf 16912769148) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187765) (lf 1679517) (lf 141303419248833))) (node (node (node (lf 11208417415) (lf 3211583) (lf 11208417415) (lf 11208417415)) (node (lf 1532077) (lf 15772336214) (lf 1532077) (lf 1532077)) (lf 106115288670369) (lf 16175112361)) (node (node (lf 3556941843) (lf 3506545) (lf 3556941843) (lf 3556941843)) (lf 106114751783081) (lf 5436448837) (lf 62129722499121)) (node (node (lf 10478020867438799912972) (lf 131951865233436) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 855785096552530086) (lf 14430134419) (lf 17114816699)) (node (node (lf 1368227) (lf 138549740404776) (lf 1368227) (lf 1368227)) (lf 9298023808194401632412) (lf 69825364353055) (lf 3522821))) (node (node (node (lf 756683911430455428) (lf 3227975) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879686309) (lf 131956697071716) (lf 11879686309) (lf 11879686309)) (lf 1728707) (lf 1925347)) (node (node (lf 3691175955) (lf 3219847) (lf 3691175955) (lf 3691175955)) (lf 8855301943827363070096) (lf 5436465167) (lf 974947)) (node (node (lf 86441664369572614550798358) (lf 15771877406) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1116994424628740264) (lf 122060220809414) (lf 14093884496544902529118)) (node (node (lf 125906229469349) (lf 105565330604086) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672815) (lf 122609976598687) (lf 3375385))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2abe0cd83ed0875 0xeac558c5c112c1 0x8041ea833e9567 0xc3c1b04ab581e2) (w 0x3c40fe833e956f 0x2aee3a587829573 0x9b255ec7390802 0x22da55fc40d082e)) (q (w 0x2b0646b88b7920a 0x2142561c5fd0afd 0x174c55e4ac59222 0x2b264828902958f) (w 0x9641ff82110691 0x1f4c40e883703f2 0x1c3e587d10f9a 0x1aa43c04acb8e72))) (q (q (w 0x25c05380be959b 0x1c543c74acf89b6 0x2b4e384834a95a3 0xc0c1a54ad58f06) (w 0x243a56cc11115af 0x2b764808adb9222 0x1cdc2ee876b0f06 0x12742c24adf8e96)) (q (w 0x123c2b44ae18bd6 0x1c54572c0f715c7 0x2ba656488d695cf 0xc8a575c6e10ece) (w 0x1be41d58aed81ca 0x1ebc50f46f98e1e 0x1ef45164aef8f62 0x2612577caef14ea)))) (q (q (q (w 0x2bc653a8a2d038a 0x102e205841504d9 0x203a579c6250c79 0x2444478480f920a) (w 0x7145154af5921e 0x219a57bca731306 0x1e645164af9920a 0x1ec45174afb8f4a)) (q (w 0x221a57dcafb155a 0x131c3f88afd91fe 0x238c38840a38146 0x195451548e38fc6) (w 0x23dc4244aff9446 0x2c0647f88349093 0x2c0e2ab86010b01 0x2c164f5896d13fa))) (q (q (w 0x2c1e30084190f25 0x22ba584cac51089 0x2be442348af9162 0x2c3618f84371617) (w 0x2c0e5318b031555 0x1602587c4a30b05 0x1d5c3bc4b118bde 0x2c5625285849627)) (q (w 0xfbc3c14b178c02 0x2c6e48888649633 0x219258ec9111201 0x21241944b1f958a) (w 0x2c3421b86fb10d2 0x2c86173826c961b 0xc92591c8510691 0x1dfc2034b258606))))) (q (q (q (q (w 0xc7a593c709060a 0x235218fc3290df6 0x2ca645f83299222 0x171c3094b2b8dca) (w 0x2cbe58f843e965b 0x235a3eec7dd1021 0x22944454811920a 0x2cc612c84c71076)) (q (w 0x2cce07783130671 0x119a59ac0ef0035 0x129400d4b3785e2 0x2cee0fd833e9673) (w 0x20f612c87d91079 0x2cf6423890511e5 0x18c259fc31706c1 0x1cdc5554b418e1a))) (q (q (w 0x2d1613f826c9687 0x6a5a3c905108d 0x160a526c9bb149a 0xf6419c4b49894a) (w 0x107620e826c9697 0x10fc5a6cb1b121d 0x2d465858440969f 0x23d259cc47d1671)) (q (w 0x2d564348b5391ee 0x2d6621f8b578e86 0x22fa5adc5ef0b09 0x2d7e45a8b5d9222) (w 0xd8a5b0c7510f05 0x20ec12c4b638e3a 0xca6194890e9077 0x3d419c490f8f02)))) (q (q (q (w 0x1cd45a68acc96cb 0x25a44ba801a96cf 0x7841b1899292eb 0xc3c5a54b6983be) (w 0x8c413283189697 0x2dae0ef837b06ee 0xc8c424c849120d 0x1ca407283b90ed6)) (q (w 0x2dbe47b890696db 0xc7c5b8c8490ed5 0x2cd607b8b3496e7 0x7b416a8b51063d) (w 0x2dde3a5876a96eb 0x184a5bcc59d0e3d 0x155c2c041af835e 0x16843c5876096f7))) (q (q (w 0xd225bec26704ca 0x2be44814b7f87de 0x20a25c0c43b15f3 0x9045c1c847120a) (w 0x2e160f682d50642 0x2e1e41588f710d1 0x22623b9c7730e3d 0x2e2642d857b0fc2)) (q (w 0x9025c5c74b16e1 0xfd421f4b8d83ca 0x1d5c3c74b8f834a 0x215647b88549723) (w 0x1e0c1a48b93922a 0x20dc47787d0972b 0xf5c1364b97800e 0x20ae47b882a9733)))))) (q (q (q (q (q (w 0xf1c5cc4b9b91b2 0x1daa5ccc339078f 0xd325cec7db1206 0xc825cfc7e310a2) (w 0x240c3b44ba18606 0x2e96382862e9747 0x10fa5d3c30f0675 0xc0c1a44ba987de)) (q (w 0x18c25d6c7391757 0x1f643eb4baf83da 0x1f6618980d88faf 0xce420d828704d9) (w 0x2ec61878ab70676 0x9025d9c7490f05 0x3c45a54bb583da 0x2eb61f78bac976f))) (q (q (w 0x28425dcc7590e3d 0x1daa5ddca090d0a 0x2c2c21d4bbd9702 0x2b625e0c323177f) (w 0x1d7c1364ad98e7e 0x2f1657c87689787 0x2f1e1d687290882 0x2e8a5e4c68d0ed1)) (q (w 0x1b6c3b44ba38fb6 0x20263f088089797 0x2f3616a8685178d 0x1f463e987d1000d) (w 0x119a3e9c7e31645 0x6323f1c2af054e 0x20f44694b238292 0x2f461d883a1179f)))) (q (q (q (w 0xcda5e9c4e30ecd 0x1f844184bd5861e 0x2f5e3f0885a9063 0x1f844274bd98692) (w 0x2e5e5cb82588fc3 0x9625d3c36d174d 0x1c341a44837906e 0x2f76382862c97b7)) (q (w 0x9b2444c889098d 0xf141364bdf877e 0x2be43b843c587aa 0x236e46e88da97c3) (w 0x171c3cb48ad915a 0x1e643d08aa497c7 0x1c7c1b88b6a97cb 0x2f9e16a8bb496d7))) (q (q (w 0xce25f4c8b71051 0xa1c19c4beb8076 0x2fbe39c8b7e97db 0x1ce41f78b2f16fd) (w 0x2fc61b68bd4965f 0xd3a5f9c36d156d 0x25325fac7390206 0x1e0a5fbc1b70356)) (q (w 0x2dfe5bf8bf98e12 0x1f2e3e687cb000d 0x20b23e6c40117e9 0x1a045e14bf591ba) (w 0x2f8e3a48be29787 0x1e42401c8f71005 0x1c0c1a34bfb8eae 0xdc45024347869e))))) (q (q (q (q (w 0x4144b7434f943a 0x225658d889497fb 0x2e6258dc3030699 0x2e660ef8231061e) (w 0xc8c5ffc7090ed5 0x1f6c42389031803 0x211e17680c08fb7 0x300e2ad83170e3d)) (q (w 0x3016076814701b1 0x3002603c41f0f2d 0x3006394890b109a 0x2144604c911104d) (w 0x33e067818a90a3 0x1d9a5dfcbbf0641 0xedc3b44c0b8d0a 0x2bf44514c0d8d1a))) (q (q (w 0x1d7c60348a3898e 0x301e169844095fb 0x2422607c3b91299 0x1c24416876911ba) (w 0xeb43948b8517ce 0xf245ef482d8d0a 0x304614383de97bf 0xf761ee825f07c1)) (q (w 0xf863bf83290dc5 0xd1a584cb090645 0x2dea609c43f163e 0x20c41204c158bde) (w 0x30662ab8568982f 0x306e1d981a90881 0x30762ee83f50f05 0xc9460fc70d0c5d)))) (q (q (q (w 0x23dc42788b91843 0x213e486890710e2 0x2f7a487c90f0dc5 0x308e236846905c2) (w 0x11a423782e9157d 0x1c5c13f8336984b 0x30a613c2850ef2 0x1aa43bf4c298152)) (q (w 0x4f409f8b309857 0x30be19486e4985b 0x30c625f85450cdd 0x2452617cc2f0efd) (w 0x2c044114c3391ee 0x1d1a110c22104b2 0x97c21548238f7a 0x240914b0184b6))) (q (q (w 0x1b241364c358016 0xab414082f8986f 0x22e261cc46d08d2 0x30f63b48c3b96de) (w 0x2fc261fc5eb0afd 0x160a5f5c30f17d6 0x310e08b8c418abe 0x2932622c5570b05)) (q (w 0x312602f8c47822e 0x312e20985ed0f25 0x31361e083cf04d9 0x22fa627c5f50f25) (w 0x18fc3b48b1d963a 0x21d2628c6250d0a 0x1c9c628487591fe 0xc44105833698a3))))))) (q (q (q (q (q (q (w 0x18c1b14c5384be 0xec5264c5580c2 0xc3c19c8bd5019a 0x1acc35a8b3098af) (w 0x2cd623e8b3498b3 0x230c37188f711b1 0xd84157823498b7 0x2cc262ec71d16c6)) (q (w 0x1a341fc83ff0baa 0x1e043bf84fb09c2 0x235448a86e50dc6 0x22fc461891111ee) (w 0x1cd43a582170c86 0x316c31f4c5f8d52 0x3142630c68518b7 0x3182628c74b0d52))) (q (q (w 0x2af2630c6250d52 0x1c241a84c638bba 0x237448a88570f12 0x319646188c511ee) (w 0x11b2560cac10dc5 0x103c6264c6785c6 0x18f2634c46d08de 0x216c1a84c6b8e0a)) (q (w 0x246c31f88710e1a 0x4442ee8c6318ca 0x319431f485b8802 0x22e647b88b898cb) (w 0x7a43b78c3b0c5d 0x2a52636c7270d22 0x4fc0ad4c6f8cce 0x31ce341877898e3)))) (q (q (q (w 0x30ba619cc331185 0xbac2054c2f8e96 0x231263ac46908de 0x17bc31048c591ba) (w 0x31b61dd8c6c98ef 0x31e629b85eb0c41 0x2e5a45fcc09117d 0x4f409d809b013a)) (q (w 0x2760cc817f0302 0x1e3a604c6850ed1 0x30f43194c7b8d4e 0x22ee46e88ba98fb) (w 0xcec19c83931821 0x31fe153846c9823 0x32061e48bdf0816 0x11a423782e90815))) (q (q (w 0xb8405482ba9907 0xf245ef8c810816 0xbac1364c819906 0x11a42378409081e) (w 0x321e115835e990b 0x1dac47acb6f11e9 0x3226204826c96df 0xce2645c41306bd)) (q (w 0x120c3184c8d819a 0xbc018833e991f 0x312e3d58c4a9923 0xabc1ae805f0461) (w 0x325634a87789927 0x2d1264bc7791539 0xcfc1888b458552 0x1b9a64cc46f0672))))) (q (q (q (q (w 0x1a64dc76715d2 0x21461647d78fae 0x32760cc815b02be 0x326a64fc2171519) (w 0xf8c2344ca18e96 0xb8c5ef4ca38736 0x103c63f835e994b 0x11b42078bde98ff)) (q (w 0x1aa442d4ca788de 0x32a6054819090b7 0x10aa655c0a50185 0xfd456f4cad8726) (w 0x1076211841c95bf 0xcea657c26507bd 0x1a9c3c84cb1840a 0x32d629086209967))) (q (q (w 0x1e4465bc2b306bd 0xd8a65cc7570846 0x32ee1878ab7055e 0x1aa421e8b4d0f0d) (w 0x32f6312863e887b 0x32b655b8cbb1959 0x16025f6cbed0675 0xb5421e4cbf8bda)) (q (w 0x17741fa843c9983 0x83c1f18364887b 0x331635486e29987 0x204648188110dc5) (w 0x24e2481c6a70f2d 0x21ba663c2d505a6 0x1894320486f90e2 0x32ec5d88cac9993)))) (q (q (q (w 0x2ada665c30f0672 0x32e41e34ccd8826 0x2f0c3c84cb9861e 0x15a4246820a999f) (w 0x17405d4cd18676 0x34c38f4cd380ae 0x29fc16b893281a7 0x49c008812499ab)) (q (w 0x714205846c824b 0x216e39f885a824f 0x230a66bc05f06bd 0xab45e148c391ee) (w 0xf441e1826c99b3 0x336c1568bfa99b7 0x337e3578c2c99bb 0x1a0c0f280810525))) (q (q (w 0x338e16b8a2899c3 0x21c440d4ce59252 0x2d0e3988b429037 0x12fa60ec74b1839) (w 0xecc4a54ce78926 0x1b0c5e14ce9942a 0x2562675c7950f26 0x1e4a676ca8f0766)) (q (w 0x1c243a4834b07c6 0x30741fa8b4e99df 0x329c6528c84969f 0xf24175846e990b) (w 0x9b420f8792994b 0x19ec3bc4cf19786 0x11a419c8c990e2e 0x177455d4c99879a)))))) (q (q (q (q (q (w 0xdc144820a99e7 0x324e0ef8c9299eb 0x8ca67ac1dd19e9 0x78418c423383be) (w 0x1d8634087608633 0x12c236ac67d0da9 0x19f436844b188fa 0x1b3e33e86ce8da3)) (q (w 0x8c2313c4810c4d 0x77c11a423183be 0x1b4e33e86d2846b 0x1a8234fc67b0d3d) (w 0x19ec35146a18cf6 0x1a9633d86a48d47 0x81a105c1dd0415 0x774106420783ba))) (q (q (w 0x8260ee8208841b 0x2d12666c3691999 0x19cc3494b4583ba 0x87e0eb821e8d27) (w 0x7da24dc4750935 0x19d435c41f783aa 0x121e23984868d73 0x1ada35dc6750d75)) (q (w 0x7540fc46b78cea 0x2c963928b2483f3 0x2faa58bc11b162d 0xddc4114beb86da) (w 0x33e639a8acc99ef 0x307258cc7391631 0xf5c6134c1d8e6e 0x33ce39b8cf2984f)))) (q (q (q (w 0x314a427c72b109d 0x7046414c5384d2 0x2e5639c8b949907 0x10f263ec72718f9) (w 0x117466e443d8e76 0x330639a8cc099bb 0x31625a7c737169d 0x7046404c598cea)) (q (w 0x33be37e8cee9903 0x31925d8ccbb1761 0x545674c658e7a 0x2c9e1818b26959f) (w 0x1a565c1d51595 0x1f3c00347d58faa 0xae3ef802a800f 0x32a028c7e500a1))) (q (q (w 0x1ff406547cf8ff6 0x1f7e41982588197 0x9623f2c83504b1 0x20fc13e42599072) (w 0x9f6420827c8ff7 0x131a3fec885098d 0x222c2634833910e 0x131e44684c6906b)) (q (w 0x165a274c88f09d1 0x22842cb4839913e 0x20fe47287108b2f 0x1c42420c8e70e21) (w 0x23ac388488591da 0x1c464748710910f 0x1f3a40ac9111029 0x244441c47cf9222))))) (q (q (q (q (w 0x1fee48287fa9073 0x1fe241fc905107d 0x23dc42047f991ba 0x201e45888069083) (w 0x14240cc8b11031 0x22c406540519162 0x165e45885968197 0xaa409c8711025)) (q (w 0x21c413e402b90e2 0x1f7e47e87de84fb 0x1a3fec8fd0ff9 0x23fc3f2400791fe) (w 0x20ce47f88328fcb 0x207a3f4c8ef0fd1 0x23bc412481f91de 0x21c64778876904b))) (q (q (w 0x226a43bc8ef10fd 0x234412c487f91de 0x1fb645287ec84b3 0x20323fac8a50fe9) (w 0x229443c480d914a 0x2206452888090f3 0x2272445c8a51125 0x22943ea488d914a)) (q (w 0x20d645288348fab 0x1fba3fbc8630fed 0x291400d47ef90c6 0x1346268801a90c7) (w 0x6a23fc47f0035 0x266400d447b88f6 0x224e521801a911f 0x6a238c4710035)))) (q (q (q (w 0x120400d447d88fa 0x132e265801a8903 0x6a26bc4d70035 0x28ec00d489b939a) (w 0x227e50d801a913b 0x6a450ca510035 0x292400d48a594aa 0x2346519801a9163)) (q (w 0x6a46eca030035 0x28dc00d48e5947e 0x23a64f4801a91cf 0x6a475c92d0035) (w 0x6426d401b92a2 0x23b64ce84da8033 0x136a007c00f09b5 0x26cc4764015802a))) (q (q (w 0x218e4d9886289b7 0x223a313c1e30c4d 0x26c4449488f83a6 0x11c64cd84709127) (w 0x226a240c1e30901 0x26a444e489b9316 0x227e4cb889e913b 0x2292450c9bf1141)) (q (w 0x26dc45848a59386 0x23464d088d09163 0x239246ec99311b9 0x269447348e5935a) (w 0x23a64c788e891cf 0x6a475c92311d5 0x1cd4630401b928a 0x23be39a8c5091db)))))))) (q (q (q (q (q (q (q (w 0x337247bc72b1709 0x2456748fd888a 0x24163818b2691ff 0x18da488c1ed1841) (w 0x15a438c87710d06 0x24b65ab84409247 0x25460f68b410641 0x26661d583ad12c5)) (q (w 0x26761838305172d 0x273618f832303d6 0xcec5f680310415 0x2d1c45b895093d3) (w 0x6452649518e56 0x280e54c800f002a 0x219c50dc8b70c5d 0x1a145e684410e0a))) (q (q (w 0xc82519c72b03da 0x241c3f088b9183e 0x7b43428769121a 0x1c9c6044a378e52) (w 0x28fe5eb834a9477 0x2b243b34a439236 0x1d2c6318a459226 0xf7c19c4a498d0a)) (q (w 0x294638b875f17da 0xc0c3a18b3d0645 0x2b3e20e836094ab 0x10ea593c4830ad1) (w 0xeac4964b3d96aa 0x2cf659e87429683 0x2d564fb86a913e1 0x2e161fa83ed142d)))) (q (q (q (w 0x2aba5acc2d916b1 0xecc4a44b5796ae 0x1c8c5414bcd875a 0x4ec3e74c098e42) (w 0x29263938a488f9f 0x14ac1238b9b0dcd 0x40c5214b9b80e2 0x24ec6418983158e)) (q (w 0x11a415e83e31736 0xe6c1d68a2b08de 0x2a6439c874b146e 0x290e342830303da) (w 0x1e4c3ca828119b1 0x180420c846d08d2 0x2e6e16b8b9a9843 0x1c1442588bb0c5d))) (q (q (w 0x7b43958a370642 0x30945154c518d0a 0x24ec628839b075a 0x1a145218aab1736) (w 0x290e18181ed1532 0xc94630c0e51561 0xb5c1238829168e 0x1fca631c30300e2)) (q (w 0x84428480a10fa2 0x1e1c06f80e7042a 0x24541928bb50302 0x21545a38bf51032) (w 0xd2c429885710b2 0x260c0d081030ba6 0x11a464182bd07c6 0x292c54c89b908de))))) (q (q (q (q (w 0x318c49d87390606 0x1cac0f68a431552 0x1fce08189828a13 0x2b141f184150696) (w 0xc84170884508da 0x2a64284839b19b6 0x318c49d87390606 0x1cac0f68a431552)) (q (w 0xc9409482468a13 0x2b145a3882b0696 0x10fc432886710d2 0x28ac0db82d507de) (w 0x7b439587390a12 0x105c23645098606 0x2c4a42accdb11fa 0x11bc2348abf050a))) (q (q (w 0xc82142ca9910aa 0x6dc16a8ab316a2 0x142455582851456 0x1cac1818a431552) (w 0xba4644428583da 0x1426237846905c2 0x24ec1cd83ad1456 0x1a143a58b9b146e)) (q (w 0x184a47ec1ed1532 0x11a420889830ba6 0xc841808c7e9487 0x22bc521839b19b6) (w 0x91c414882f168e 0x1c40da852b05ae 0x103c2364a439532 0x24ec2848cdb05c2)))) (q (q (q (w 0x184a521ca991486 0x236421f86e50efa 0x2fd441588af10d6 0x1c42958247105e) (w 0x28aa3bec2d5036e 0x31845ba4b519566 0x28ac0db8b5118c3 0x2aac47e8aa91486)) (q (w 0xa1450981ed0e56 0x23f64ee8a811546 0x6dc6308ab313f1 0x290e4ee89f91546) (w 0x28ac209885508d1 0xa145098a991486 0x21564ee8aa313f2 0x28ce16a83ad1465))) (q (q (w 0x1c246284a43836e 0x14241cd8a37946e 0x2e6c49d8a431456 0x23f442a8aa90d0a) (w 0x27e40f682851426 0x27745518a811532 0x47c6698362850b 0x10fc5c3824090ab)) (q (w 0x2adc1b183e3041e 0x24ec613885518ae 0x33d401d877d0416 0xc3c5ea833903ca) (w 0x21564ee82d5036e 0x1d2432586a70f01 0xa4406248fd8e26 0x1b9c3508521184e)))))) (q (q (q (q (q (w 0x23f43bc868309e2 0x85c0338a8d0946 0x904123893b041e 0x219456d87390efa) (w 0x21ac46d88691056 0xb540db83ef087e 0x1d4c58c48fd9546 0x1f44373860f106e)) (q (w 0x85410880ff0d06 0x1c5c597834b0ef2 0x7a40f783370602 0x2b6c46d88fd03ca) (w 0x10fc432886b158a 0x215450983ef0e72 0x2a045258a971372 0x2a8c4ee82d5036e))) (q (q (w 0x33d401a833a90ab 0xaa415a8a4d0176 0x32ec1af8117023e 0x16642bf48fd861e) (w 0x192c50187191567 0x31415c851109d6 0x2cb42bf45118176 0x192c05e87190a42)) (q (w 0x29cc28882ad0556 0xc041a545118946 0x36c094833b16a3 0x14440408cf502be) (w 0x219c4078865158a 0x6dc220886d115e 0x277455182d514e6 0x2a3403388fd1426)))) (q (q (q (w 0x284c1f78739042e 0x24ec107806711fa 0x25843be8241048e 0x1104434882b07b2) (w 0x29cc0db88550736 0x1df64ee8aa305aa 0x2cbc184830b172d 0x15a247ec23b00d6)) (q (w 0x36c01c833b0e3a 0x204279815f012e 0x3342c1403992c2 0xc4c2af833b18a3) (w 0x144403c8075149a 0x83c10b8a8d0946 0x2a5c4dc88fd048a 0xa5416a81b71496))) (q (q (w 0x14465398aa303ca 0x45c08f80f71499 0x31861878cbb0676 0x219c40780390a21) (w 0x284c43688af1056 0x110443481e518c2 0x29cc0db8aa305aa 0x318e07d85828a23)) (q (w 0x173c2e485d30145 0x2e430980b7010e 0x854288893b0a56 0x318450988fd048a) (w 0x1df40f281e903de 0x21b441587f9115e 0x258414a886910d6 0xf641eb83c70882))))) (q (q (q (q (w 0x2a5c4dc88550736 0x6dc5408a4b1532 0x29cc55189dd05aa 0x30c2768a028147) (w 0xad42fe85f70176 0x1b245fd8b910552 0x91c10b8067151a 0x284c434882b0482)) (q (w 0xe6c65c83c70882 0x148406240b79532 0x236c12386e700ce 0x13b6434886b1056) (w 0xfb43c986011305 0x13b4288c43f07c6 0xa441458bd51426 0x1a0c27886a1184e))) (q (q (w 0x2a8c16a80b71626 0xe6c22040b78eae 0x2fd4589886b09db 0x1c45cd82470d06) (w 0xb540db80b71276 0xad405d40b79546 0xae405d477d8552 0x1df63be8bfb055a)) (q (w 0x2a344f484a318a1 0x293410b83130abe 0x19c03c8075048a 0x219c40780390efa) (w 0x6dc22088691056 0xf1c50989dd05aa 0xe6c1ec8cb907ae 0x2dc0f28aa31532)))) (q (q (q (w 0x1804214403993ba 0x14423becbfb1722 0x1a9c37188e110de 0xc44350825b0efa) (w 0xcdc34184f11426 0x10bc5518b1317aa 0x2cb45c845118eae 0x236c45786e50d4e)) (q (w 0x24ec435886d0a56 0x14441cd80390882 0x28c55580b703ca 0x2a8c53981b705aa) (w 0xec19b403993ba 0x2de62983110147 0x11a461382a904da 0x28ac1e68c9908de))) (q (q (w 0x110201cca990072 0x1a14393851197c2 0x1894110477d85aa 0x18bc1f983ef008a) (w 0x22e421f8241048e 0x2434483886f1062 0x886393874b0ece 0x1a9c408c8110ecd)) (q (w 0x21563c987950e92 0x2b2431787050ecd 0x5f247ec727116e 0x260c050814101fa) (w 0x149c26387f10fa2 0x1f9441b85c70c02 0x215437384fd107a 0xf8c14f806f008a))))))) (q (q (q (q (q (q (w 0x10fc12082470dc6 0x219c40b882911ae 0x2e6c1108aab11fa 0xb5434287271372) (w 0x6dc3be83a10762 0xcfa110ca971496 0x258411081e501ea 0x6dc3be839b0766)) (q (w 0x192a110ca8113ba 0x2a3415b82af0946 0x24ec31186251846 0x188e54c8b9b0c5e) (w 0x30b4060808102b9 0x308c1708983056a 0x149c353893b1902 0x1b8c290852b0a46))) (q (q (w 0x2a6454b89b90dce 0xd1a0aec2951496 0x284c1f184150fe6 0xaf411c8ca708da) (w 0x236c31181e902ba 0x24245eb88131172 0x6ac3b8890d120e 0xe6c1e58bdf12c2)) (q (w 0x57634287271532 0x2f5c45b8c1f0695 0x40c563891b1226 0x284c55589830e72) (w 0x24ec2848c251906 0x1a143938a991736 0x2aaa15ac46907c6 0x30944c18a13158e)))) (q (q (q (w 0x1a9c49d8c810a12 0x236c37386e30a56 0x2a64480890915b6 0x4da20ac46f057a) (w 0xd2c42c88070342 0x260c49d810300e2 0x104c6108c251426 0x1c2437e874b1556)) (q (w 0xcfc06d84150ece 0x11a41f182b503ca 0x1a141108a2b02ba 0x2a6401c8aa90e4e) (w 0x27745518a8114e6 0xe65318a73050a 0x2e5a0aec1b70ef9 0x1e4a110c2130432))) (q (q (w 0x83c12042858eae 0xc4405b8338856b 0xba4170826c816f 0x188e07f87d0882b) (w 0x189435482170c7d 0x128c369864a8fe7 0x2d82369c0a90156 0x149c26348178b92)) (q (w 0x1d443bf48558a46 0x2d8634386e0965b 0x2cb25f0c7150b05 0x2cb636e88550b92) (w 0x21543c087531079 0x32f260fc8170dba 0xc245cb4c21842e 0x309e121834903de))))) (q (q (q (q (w 0x1b8a628c2d50881 0x902629c6730cea 0x2382630c1d703aa 0x45406c4c819012) (w 0x51c1898c838abe 0x1d4526414781d6 0x2a6420a893a9913 0x2dc20a4c999376)) (q (w 0x47c62b4ca788c2 0x315e187836906c2 0x3366037806b0fad 0x1f5c18480ff0695) (w 0x7a410a8211107a 0x3376123824503de 0x3fc67ac30b0695 0x33ec66c8cdc99f7))) (q (q (w 0x474208836099b3 0x33f6187836919bb 0x2f5267fca131306 0x13c43504d0186d2) (w 0x34162fb8a029a07 0x341e5fd82850a32 0x1202684c1e50679 0x160c247811b022a)) (q (w 0x1c7c31384a3097e 0x10641424d0b8aae 0x227a686c79f0c02 0x85c3204d0f81ee) (w 0x1e1a689c6251a23 0x11c268ac4010ba6 0x12fa68bc0ef01ee 0x6ac5584d198942)))) (q (q (q (w 0x2f5c4188cd89a37 0x171c07d8ad49a3b 0x347e39c857f0b06 0x280a3f9c7390fe5) (w 0x13c46834d2189de 0x12745614d079626 0x34962d58a029a47 0x155c6918d278b7a)) (q (w 0x34ae2ff8a029a53 0x34b62ff85f91405 0x155c2de811d0b02 0x34c606e87d49a5f) (w 0x8541a2883b026e 0x91c12281ef03d2 0x2a321a2c8311012 0x83c10b80c30da6))) (q (q (w 0x1c6c188834d1932 0x1ce454c8d0b0602 0x1b4e49d81c11556 0x231438489170efd) (w 0x1aa410b87f3069a 0x1d646954d0b8e72 0x2a3425186d30afe 0xd1403381311a16)) (q (w 0xfbc1ff83f91456 0x292c54b89b90dae 0x16f42e089611502 0x2f5c6948aab0aae) (w 0x12742ff857e868b 0x21542c98a030da7 0x2a5c4dc83451a3a 0x155c2de8a811496)))))) (q (q (q (q (q (w 0x14846948aab0e72 0x21521a2c60f0a56 0x10040bf8d1d027e 0x206c1a289830206) (w 0x2a045258a971372 0x2aac39c85c112c2 0x18ba1a2c60f1a52 0x1c143a9883d03d2)) (q (w 0x1b6435888550dea 0x100468a88170f06 0x128c2bf8d2d1306 0x232448d87f3151a) (w 0x26e43078345117a 0x16f45408a4b152e 0x34a455587390aae 0x15fc24e8d24868b))) (q (q (w 0x342e2ab85bd1a5a 0x2cae3548b2b0fe5 0x1b94344868719bd 0x84448b88db0dce) (w 0x206c3e68d1f02fe 0x171c2c180fb17ae 0x184a66fc4010afe 0x260c2e38cdf1166)) (q (w 0x2a342518d0b0afe 0x2a5c4dc83451656 0x258468d8a811496 0x34a455585570b82) (w 0xfd462b8a2a868b 0x47c1b14b2b87c6 0x3bc1208a4d041e 0x2f5419c81e50076)))) (q (q (q (w 0x20c421f8a2b06d2 0x18f262bc30f10de 0x337e31286a90e6a 0x347624984a3151a) (w 0x160c08f8ae51499 0x315c4648d1d1886 0x284c69789831656 0x2a046948aab068a)) (q (w 0x163c53185571a36 0x5400c889e868b 0xfbc68f4b2b801e 0x29341988ae298af) (w 0x160c0e8811f0072 0x315c5098d2f1886 0x34a455587c91a3a 0x2b145ae8adb0aae))) (q (q (w 0x298c515844110ca 0x2fdc2c789bb1502 0xd141cd83cd07b2 0xe636b82370c1a) (w 0x2292198c7090691 0xd16550800f002a 0x315e04580790189 0x32aa692c79f0509)) (q (w 0x10642354cab80ea 0x34ce354863c9a57 0xda42324d358c4a 0x34e629a80c49a6f) (w 0x34ee0458079001e 0x34da69ec36906c1 0xfec3c14d378822 0x76c31789a69a7f))))) (q (q (q (q (w 0x41c3114d4183aa 0x350e25189588c47 0x2cb460f83f91079 0x307e189871e965b) (w 0x160a6a2c1030695 0x3dc526811f18aa 0xc3c1b4833901de 0x2c526a3c557079a)) (q (w 0x206c0bf4b158236 0x2cb46168d499236 0x100439c85230a4e 0x2b6c56a4d4b8ba6) (w 0x353645988a917ae 0x10042e98d4b0c26 0x1ce468589830206 0x2a5c4dc82cb0586))) (q (q (w 0x351c5098d1b1496 0x28ac53185c112c2 0xe62c7803905aa 0x298c01c8d291555) (w 0x1a1431640398b1e 0x11e451c8a4f1a17 0x1d2c51d4d1b88e6 0xef642e83bc9a8f)) (q (w 0x1f0242ec38b0fbe 0x352e23784650826 0x1dc43b3867910b9 0x353e1f1846a90bb) (w 0x2d226a8c6790ecd 0x1d3c3b54d538236 0x32ac5264d55874e 0xda46a54cab98ae)))) (q (q (q (w 0x15042d68a029a97 0x355e0a38cab0a6a 0x6ac0d089611306 0x24ec15e8a63032a) (w 0xd226acc58f05ae 0x1bfc11c87c11a9e 0x18b43198d230e1a 0x22e42418a131406)) (q (w 0x352c2d685bf17ae 0x71c48689070ad2 0x258442e80f50796 0x2aa439389b90636) (w 0x155c51582bd1502 0x189c60f8a4c8f83 0x171c2bf84a3094a 0x1d3441e88550c26))) (q (q (w 0x26e43b38d550e92 0x1a145258a99152e 0x15fa42eca810e4e 0x4545264c1f9a3a) (w 0x2aac581cb03162e 0x155c5728983183e 0x2c9c3164c1f94c6 0x2a34526862501de)) (q (w 0x155c57284a3094a 0x155c2e3857e9a3b 0x1ce45964d4b94c6 0x33fc60f86011556) (w 0x292c54b89b91306 0x28ac16582c314c6 0x20e442a4b2d85aa 0x1dfc1fd8701107a))))))))) (q (q (q (q (q (q (q (q (w 0x20e656d874b0f0a 0x12fc06d8067026d 0x3ec50184890ad2 0x348c2bf85830bee) (w 0x30b441c8d4f9556 0x148c29386dd165a 0x34746a586130a42 0x20245ae8adb1172)) (q (w 0x21744868901120e 0x1c9c5258a971372 0xb0c16587c11ab2 0x2b943068a810d0a) (w 0x2aa416b893b05aa 0x298c2ab86d70072 0x16642e248398b1e 0x21cc24384dd0afe))) (q (q (w 0x7bc38287df0c5a 0x23f468e87671aaa 0x20e445588b71592 0x24ec2ab87c102aa) (w 0xb5c16a82c30596 0x2a5c4dc86d70c1a 0x2a04393868514c6 0x1f0601c858f1552)) (q (w 0x18043c98ca71aad 0x1d243a58aab0832 0x2a644dd82370ece 0xf2c54087270d0a) (w 0x34b241cc9611456 0x260c5318c1f0b7e 0x24ec41c890116ba 0x6840da89611306)))) (q (q (q (w 0x298c0ca81ab036e 0x163c01c8a811552 0x16b42df8a029073 0x298a42ec5571a46) (w 0x316a581caab1606 0x1c1437e86ad0426 0x34746a58612965b 0x235c46f88b7115e)) (q (w 0x322260fca630dce 0x12242b484bf01de 0x128c2bf85f71406 0x24ec41e8b2d151a) (w 0x26e4290852b10aa 0x348c5728a4b152e 0x25841dd8c1f0aae 0x1d2c1c58aab10ba))) (q (q (w 0x298c3b887670e9a 0x29321c5c7270d0a 0x311a596c1150236 0x2b1c5098c1f823e) (w 0x353c2c18b2d1306 0x236c68e86e70a42 0x24244048adb1172 0xe2c4868901120e)) (q (w 0x298c2ab883915ca 0x2aa454087270d0a 0xe63e080390b1e 0xe2e14c829d0f01) (w 0xe023e0c6a70de1 0x20e619f833d061e 0x2fda623c11d0b05 0x1ea46954c898b82))))) (q (q (q (q (w 0xb743ef88429a3b 0x34ae251857e85bb 0x21ea349c2750d25 0x9c6a5c4870fae) (w 0xda419c4d4f88e6 0x17044b24d57861e 0x356e3cd8b909ab3 0x2dea6aec4250509)) (q (w 0x1f5c4414d5f823a 0x19de33b862e9ac3 0x104c23383c919d5 0x19026b1c7a906d2) (w 0x19cc6a84d658e1a 0x34760e08d1c9aa3 0x137c6b3cbdd0ecd 0x1343204d698d1e))) (q (q (w 0xa7414b8cbc809b 0x35b645d88f89ad7 0x1326b7c3cd1aad 0x18044c2404b8096) (w 0x35c626f8486809b 0x2ab2349c4e10d25 0x1894316404d809a 0xda41e68bd49ae7)) (q (w 0x1314261852e9aeb 0x35de43a84868987 0x35e633c86750efd 0xa6e14c829b0301) (w 0x33226bdc60112dd 0x19cc33b4d7d8e5e 0x1a4413987688cef 0x36061f4843a9aff)))) (q (q (q (w 0x285a6c1cbdd0ed1 0xc3c69e4d7b9af6 0x361601e847a9a7b 0x361e1d083e70875) (w 0x35fe3488ba51afd 0x22726c4c0250485 0x362e0078019002a 0x36360f7806f048d)) (q (w 0x357a6c7c72f1979 0x3dc4504d918c02 0x20145fa82449b27 0x36160ee8d849b2b) (w 0x16126cbc11d06cd 0x289c5954d998b8e 0x36662498d989657 0xd326cdc7530f01))) (q (q (w 0x348c5954d9d8206 0x15a427785c49b3f 0xf5c34c8b129b43 0x5400c89749b47) (w 0x16b42df8d9e9b4b 0x2dc1364d9f8aae 0x2ac29d80c09b4f 0x36ae03a84be9b53)) (q (w 0x1ada6d6c01908f9 0x21dc4444daf91a6 0x36ce36183c69b63 0x20ea6c0c3a11b01) (w 0x33aa6dac2bf058e 0x1ea42098d6305d6 0x3c00a88d09ac7 0x119a6dbca5f0032)))))) (q (q (q (q (q (w 0x119a6dcc369081e 0x1ada6ddc3690822 0x1ade3c187850e6a 0x260a6dec1bb1955) (w 0x21842034d5f9abe 0x10fc5c38244880f 0x370610883eb1b7f 0x33426e1cc1f0b01)) (q (w 0x2b9418980ef17da 0x3716252857e99a3 0x370c1c08cd1149a 0x155c57289bb0b8e) (w 0x129408f85829b8f 0x168c24e8d209b93 0x3bc06c8c430ad2 0x370c6e48a4d022e))) (q (q (w 0x34862ab8ae5061e 0x14fc6e5c489097d 0x160c2fb80551406 0x12942ab8d230afe) (w 0x194c6108a8c9b9b 0x1a0c29086f10d4e 0x10fc3b38613057a 0x21bc56488c3115e)) (q (w 0x246c48989151232 0x1d2c39c83ef1632 0x29346e68aab0f8a 0x3484509838119a2) (w 0x1c9c2ab8ae51b8e 0x26ec11b860d0ec6 0xe45518a631502 0x10ea3e2c58f1456)))) (q (q (q (w 0x36cc6834dcf90de 0x1e6c6d1841d17f6 0x341e5548a991376 0x23341f487530d6d) (w 0x369a35bc8331662 0x13ac3784da7878e 0x17f41548a030d2e 0x1b0c5c887910bee)) (q (w 0x1d5c3cd8da31b4e 0xe045548a991376 0x1bf43c2479b9a0e 0x10fc5a687858f0e) (w 0x341e6908a128f0f 0x30846d3cc330f09 0x20640c04db38e72 0x1f3406188590132))) (q (q (w 0xfbc4c181d10206 0x34b42c241d19456 0x194c64f4dd1965a 0x24ec2a4807503a2) (w 0x74651582bd05a6 0x2b6c1a587091631 0x10fc4328c9f958a 0x37444c1810303a2)) (q (w 0xfbc6688a4d094a 0x16f450983810e72 0x371c6908ae50b82 0x2aa43cd8aab0aae) (w 0x8dc3068a2b0f8a 0x163c5518a631376 0x1cf461041d18072 0x1ea455f8cea8f37))))) (q (q (q (q (w 0x348645f82448f8b 0x371e39e82171842 0xbac1718abf199d 0x2fa41214ccf8f52) (w 0x374e31282170c62 0x2aaa6eac5bd1405 0x284c67f8d630ba6 0xb7267fc5c71376)) (q (w 0x1f026ebc3f707fa 0x23143178c210d06 0xd1c4298857116e 0x1cf4312823f1bae) (w 0x137450147c1842e 0x1e4c59886c10eba 0xf8c1fb83fd0f2a 0x375e5258a971372))) (q (q (w 0xa4419b844d0189 0x1e3c3ca86f10e2e 0x90461081e50d4e 0x376642b8bf5118a) (w 0x17443e08dd7068e 0x34744c181030b96 0x19c038893b0a92 0x9bc2178a971372)) (q (w 0x2aa439382eb0792 0x2a642e387c51b46 0x1cf455187a91376 0x24c5814d1d842e) (w 0x20c412181e50526 0x308450188c90d36 0x1e4c35386c10eba 0xf243d484190f2a)))) (q (q (q (w 0x26ec54c87c505d6 0x194c54682170e7a 0x298c67f85c71556 0x124c568857e8127) (w 0x2c0e61086410d4e 0x375c1a38857118a 0x260c08185cb0ba2 0x9bc3d48d1d0126)) (q (w 0x18944dd8a990f8a 0x194c54682170e7a 0x2a8c67f85c71556 0x30ec316409394c6) (w 0x1a3c26f87670b97 0xfe441d4cff8e4e 0x2b945968b7a9a3b 0x376e4c18dd78aae))) (q (q (w 0x2a042e380930ba6 0x74401c858f14c6 0x12fc01789e88127 0x3124501848b0a7e) (w 0x322c2fb85fd0afa 0xc3c1b48d63199a 0x140c320448b9376 0x85c39e86251842)) (q (w 0xc2c1fe8b969893 0x40c6ce83470612 0x15243e08dd91bbb 0x1bc03580711276) (w 0x292c54b89b900ce 0xbac1e4826f085e 0x2aa439382170e7a 0x26ec54c87c51b46))))))) (q (q (q (q (q (q (w 0x1f060818aa30f52 0x90c18080db1a11 0x20244188d9d026e 0x2c0a684c10317ae) (w 0x1ea43e08d091192 0x26ec54c87c50792 0x2a3410b873d0c4a 0x1f066ed8aa30ca6)) (q (w 0x7a412082750c5d 0x22dc6ce8ddd0df6 0x23244608bd71062 0x1c9c2cb88868f8b) (w 0xc2c2aa874d0282 0x1a5c00388331552 0x1a9c24d86f110fa 0x1f1461086411892))) (q (q (w 0x13745258a971372 0x50610b873d0c4a 0x24ec17a8653151a 0x1ea4037806b00e2) (w 0x125c02846978a7e 0xaf40f78141013e 0x231c41882450486 0x85c0818c491192)) (q (w 0x1ae40f48bce80a3 0x3084121830907fa 0x2d745fa8d9d068e 0x40c3ff8805158a) (w 0x15a204fc2170e7a 0x36c2ab81418912 0x14404f4497826e 0x1a5c3298a8d092e)))) (q (q (q (w 0x260c50181030a7e 0x1f042fb86010bfa 0x2aac3d4848b1426 0x2a0454b89b9046e) (w 0xe42c78aa314c6 0x34aa028c09303a2 0x220c24d409f8aae 0x6043fb80a08917)) (q (w 0x216424d88191106 0x1f3462486410d6a 0x189410b87c518ca 0x260c04f8401151a) (w 0x2a5c4dc81311bae 0x341c39c8a811496 0x1442c78a630126 0x125e038806b00de))) (q (q (w 0x3ec34bc4930b09 0x3246b0849a8f83 0x6040bf81ef0092 0x20641218641026e) (w 0x1acc5fa88c5100e 0x1f34632885710b2 0x40c5468625042e 0x375c4c1809f0802)) (q (w 0x1ce45318a4b1372 0x298c5408d07092e 0x32602880930b1e 0x280a24bc6a70f11) (w 0x2b1a3fbc5330a7e 0x2c0e3e688879726 0x34b40e084f30189 0x258409d80068383))))) (q (q (q (q (w 0x126c2e0817f10fa 0x31243208aa91032 0x1f343e28b0310b2 0x85c0e089830802) (w 0x15243298a8d0c4a 0x1c4098893b05ea 0x26e4033806f00d6 0x298c39c8a4b152e)) (q (w 0x1f162cc86088383 0x7bc61387d51a39 0x20c412282430582 0x126a160c73917ae) (w 0x1ad441d88811892 0x243461086411aaa 0x1c9c10b87391192 0x309e3a5862518da))) (q (q (w 0x202416080ff026d 0x12fc03a893b184e 0x29346368041094a 0x16fc06d80ef12c2) (w 0x34b43fb84890ad2 0x1d2c58189830bf2 0x2b945258a971372 0x85c3128a630aae)) (q (w 0x4f40248b968583 0x6040f781e901ba 0x90c320813702fe 0x2fd446288071032) (w 0x319442b88590d6a 0x260c20081030f9a 0x16f42e08d2d12c2 0x189410b82c11552)))) (q (q (q (w 0x1ce40e08653151a 0x24c02880c91a0e 0x292c54b89b903a2 0x163c5518a631502) (w 0x152465540518072 0x260c49d814705ea 0x6840da89611456 0x1440ca81ab036e)) (q (w 0xe42c78a631546 0x1461ca80b68073 0xfbc049cb8116ed 0x7063ad87788193) (w 0x2f5c21f823d0f99 0x10ac1af41d190de 0x98e0ef826304d2 0xb064c285d31559))) (q (q (w 0xdb45ea8beb0415 0x15fc03081208fef 0x2c043fb4b818b02 0x2372613cbf3195a) (w 0x2f5c4644cab802a 0x2ef61d98bbc995b 0x20d25e2cbc50875 0x3702683c5cf0b92)) (q (w 0x17244444d09857e 0x1f4c4134d1d8b9e 0x2a8400c83448fa7 0x358639c8780868b) (w 0x1ce45628adb16fd 0x368e2498c6296ff 0xfb4542860112f5 0x1d2c5de4dc187de)))))) (q (q (q (q (q (w 0x376656d8aba9baf 0x376e2fc85ff1655 0x1cf410b8d210c81 0x201c09b4d218c4a) (w 0x2c4a6efc8591bbb 0x36142b44de18f32 0xbac171826c9b0b 0x1a043c78aa09bc7)) (q (w 0x7840ee83369bcb 0x379633e8de49bcf 0x1dfa6f4c7bb0e8d 0x3dc00d4deb9a3a) (w 0x46c4a04ded81ea 0x379a6f7c0f51bda 0x36b26f8c9450796 0x15fa6d6c49d094a))) (q (q (w 0x16b46d24df38c12 0x3d4691856909de 0x25044bf855715ca 0x369639e8d1089df) (w 0x37d63a583ef1779 0xecc0ae4df78e4e 0x14bc445883a9bf3 0xc24347869109fe)) (q (w 0x6046a887670c26 0x206c56488af0696 0x246c489891917ae 0x2c0c55e81d70422) (w 0x40c2e987270e96 0xe227fc7390802 0x5423d452f8e8a 0x16fc2b480191233)))) (q (q (q (w 0x264c6fdc0f50b5a 0x37f62ab894b141e 0x2a5400c80151161 0x22dc5648d669bff) (w 0xb54342843f10ce 0x120c24485ad1bfe 0x155c57280f50ad2 0x2f3c35d4d678e4e)) (q (w 0x1b8c10b82110a46 0x2b1446d83470dce 0xec421f886510d6 0x57416a86850742) (w 0x359c4ad894312be 0x25325e7c10307da 0x2a746fd4d679b3e 0x155c57289bf12c6))) (q (q (w 0x12242d68d8a9b3f 0x29f44ab80f50ad2 0x37f46b38d9f179e 0x155c57287991a46) (w 0x367c6ac87c69b3f 0x350c68f4d9f8c1a 0x21943548ac515b6 0xfb416a843f0f0e)) (q (w 0x17044a6894b12be 0x367c3bd85d30f8e 0x1aea68fc60d0aae 0x8443be852317a2) (w 0x314c37386e3042e 0x22dc46d83471a82 0x2194433886b158a 0x1c9c16a8685087e))))) (q (q (q (q (w 0x2194562834a97a3 0x10ec38486fd1a87 0x367e1d98727177a 0x7440bf8157026d) (w 0x55e20081031036 0x1c1435b84df0c59 0x246c68a8b1909fa 0x130c3498157117a)) (q (w 0x36d441e888b1196 0x13fc39c85d3073e 0x327a0e8c2c7057e 0x37e450844c38e72) (w 0x13fe4ff8a09142a 0x1a4e53f8d9f17c9 0x1ade37388ad0c25 0x184c58c86f503a1))) (q (q (w 0x2abc21f81571236 0x130c43287ff1152 0x2a4c4da8aa70ba6 0xfb40818a7f148e) (w 0x74639c8d4c82af 0xcf2445c55715c9 0x7840ee839b1bde 0x11f4458877d1bf2)) (q (w 0x45444f88a1113a 0x155c5bd888b0afe 0x1d343b348ad82e6 0xec434685109197) (w 0x1a141d9851097cb 0x1e644564c9f8e4e 0x168c2448dac9a9b 0x3642b48b7b0b06)))) (q (q (q (w 0x155c18980ef022a 0x354c46e4d9f9116 0x283c2ab888b1b3e 0x136c23d49939326) (w 0x4546f785690912 0x5cc2bf85830bf2 0x37be2ab86d31116 0x136a6fdc0ef1bd9)) (q (w 0x380600d847d0b5a 0x5c0a3895d1b3d 0x15a42448e00828f 0x1b4c4458def1bf6) (w 0x22820a3c1470aae 0xb541d988b10f5a 0x130c432843f0876 0x45444f88a507de))) (q (q (w 0x15fc2c185c701f6 0x22946fb88a09bdf 0x17126fbc89f113a 0x367c5bd85a3099e) (w 0xc4c077811501b2 0x222c3068df7002e 0x155c6a9814702aa 0x7845dc84da8b47)) (q (w 0x1dca5dcc48108fa 0x5c1898d9f0cfe 0x37bc2d185bd1772 0x222c3698d53028e) (w 0xfbc26147738aae 0x37be3548db28987 0x1e843cc84ff1a3d 0x347c2774df78072)))))))) (q (q (q (q (q (q (q (w 0xb5c6904dfb8f42 0x347e68f89409c03 0x2c0a313c67f0c4d 0x28bc5118e03842e) (w 0x3532702c971145a 0x1dcc6a987a10c02 0x10fa3b9c5571326 0xfbc26187a190ca)) (q (w 0x2aec10b8a8e9a9b 0x10fc4328adb16fe 0x338a703c73907de 0x1e2c38f4ce385a6) (w 0x3826621857f0902 0x2274705cdf91161 0x3bc6f68d931a1e 0x372470484b30ad2))) (q (q (w 0x343e4458557061e 0x1e646878df712dd 0x37ca687c0390cce 0x334426b847d09a2) (w 0x155c1878dc904c6 0x174c3c342639116 0xb543548b85970a 0x2844505896f142e)) (q (w 0x1834687826313fe 0x14bc32a8667046e 0x334423e42638072 0x354c08e858316d2) (w 0x14bc11b82630ee6 0x98e01c888b0aae 0x1a4e4c083ed0d25 0xfb45b4c2171825)))) (q (q (q (w 0x364e4c28a8f1a1f 0x219410b8ac5068d 0x327c2208a791b82 0x1a4c16a8d930766) (w 0x36ac26546938f32 0x2cac66885410912 0x3ec34989971252 0x8dc2bf85830bee)) (q (w 0x348c44586550cce 0x382c4504dab8aae 0x15a4077889f113a 0x37ec6d584a50966) (w 0x222c2ab86670f32 0x26026d5c3410ee6 0x343c548415782ae 0x55c16a8d4d130e))) (q (q (w 0x28a42008dee9b83 0x28844b88a2f15fe 0x171c07d8dc115ff 0x37b62ab857f0b06) (w 0x2ee46f7c0ef0ad1 0x37de24e84a50966 0x17042de8d1f1bda 0x1d043068dab0f8e)) (q (w 0x222c2ab86550cce 0x1ada68fc3410ee6 0x28a43428dab8a56 0x3ec3498a21145a) (w 0x338c2bf85830b8e 0x327c45846938f32 0x3bc44f889d1142 0x1a4c25284b30ad2))))) (q (q (q (q (w 0x155c32a87991bf6 0x338c1a087731116 0x85c6df46938cce 0x261c54883ed1bdb) (w 0x171c07d8aff1a9a 0x16f46fb857f0b06 0x1c467186930f8e 0x98c1a087731a3e)) (q (w 0x1d0430685571116 0xe429786550cce 0x14be4158b8c84c7 0x32aa051c0a30671) (w 0x16f438f85ab0626 0x283c6fe84ff0eae 0x13fe2ab8d231116 0x23340bf83890fc9))) (q (q (w 0xb1c2bf86b90b8e 0x10fc21d8493057e 0x21946248c210c82 0x216456288c51032) (w 0x85c312834710ae 0x2a2c08183ed0e7a 0x29fc54989b51302 0x327c5e784ee8713)) (q (w 0xb542ab8d230ef6 0x26140818d9289df 0x15a433d89188d27 0xc4c195832d1bc2) (w 0x16f438f85ab03c2 0x195431387470eae 0x29e40818d0e8657 0xb5434984ef12f6)))) (q (q (q (w 0x1dec32a86670712 0x2c5c45643898aae 0x1d444f44ef8c02 0x15042b484bf01de) (w 0x15fc2fb8b2b0912 0x1dce2ab8d231116 0x12942598def08f9 0x36aa456c88b0aae)) (q (w 0x1dcc2e3892919c6 0x28a434288ad0afe 0xe245108997145a 0xcac33384ef0aae) (w 0x155c4458d2309fe 0x189c333874706da 0xadc368432b8caa 0x13be1428b910713))) (q (q (w 0x12fa27fc4f11bc1 0x98c195477380aa 0x1d2c408432b8072 0x1c9c16a86a91776) (w 0x28445058a17142a 0x2602408c9ff1412 0x2a9c5458aa51c06 0x22b400b81209233)) (q (w 0x155c5bd857f00c2 0x40c1f68bd095ff 0x381c5428987171b 0x381448c82d50d26) (w 0x20442d18aff0b8e 0x10fa2d1c6670caa 0x1d9a349c74b16ce 0xdb42d14811963a)))))) (q (q (q (q (q (w 0xcac01c82630e8e 0x2c761cd8c728b47 0x1aa45c2899312dd 0x28445058a1705aa) (w 0x199c3a3836d13fe 0xcac01c82630caa 0x2e166a988b096cf 0x353416981571b3e)) (q (w 0x15fc2c185c701f6 0x2a9c4db895f115a 0x55e4458557152a 0xfb46df80711b81) (w 0x261c4b282170206 0x1aa44be4bcf9522 0xfbc6a687870206 0xb5457f85c7179e))) (q (q (w 0x4545dc4bcf82ae 0x1b4c2de8b7b0afe 0x318a639c5571aa6 0xd1426d8d4d115a) (w 0x1b4c63985c70bf2 0x222c0ab82d5179e 0x55e2ab85bd0b82 0x376c5eb87cd12e1)) (q (w 0x85c3f9857f1192 0x28bc5148a23115a 0x16f40ab8a21132e 0x32b41a341578aae) (w 0x168c0ab8b66979f 0xdb433386550656 0x55e01c82630e8e 0x26dc6e48cd11161)))) (q (q (q (w 0x98e44585571422 0x270c6e48cd11149 0xcae4458557142e 0x9a42d1c59d0ec1) (w 0x9a42684b67915a 0x15fc2d086090ec2 0x372438f8b671886 0x222c2ab830f19fa)) (q (w 0x32f411c86e298e7 0x32ae46d8c9f8c5e 0x245448b88b71186 0x174c3bf8d0f9226) (w 0x189439a874b12de 0x264c39386850d52 0x31cc5048a0b142a 0x8dc30682630656))) (q (q (w 0x47c2c242638c4e 0x157c23f432b894a 0x2f7c05b87609327 0x2df63408b7d0b42) (w 0x1e943d887bb04c5 0x55c1bb86550e8e 0x148430942638072 0x22bc3168483097e)) (q (w 0x36744298859116e 0x15438f89870602 0x22942e38b7d0236 0x1c9c342857f0b06) (w 0x334439e82170c4a 0x2a145488aad115a 0x189c11b8aa71386 0x2e12639c88b0aae))))) (q (q (q (q (w 0x8dc4db891919a2 0x2d4248cc88b0aae 0x2df448d871f17ae 0x26b40818abd0802) (w 0x1ce4313897d151e 0x1d2c3bf49ad8b8e 0x100448b898516a3 0x1ce43f98db3118a)) (q (w 0x2c0c5414b7d8d52 0x26b410b8b7d12f6 0xd0411b8aff0b8e 0x78438f49ad8aae) (w 0x2bfe2ab88ad16ce 0x1d2c39386851021 0x227447288a10fe6 0x354c57f8583022a))) (q (q (w 0x222c6398919135a 0x1e943d887bb0aae 0xddc32a86270e8e 0x55e01c815704c6) (w 0x98e33385c10f8d 0x1d2c48cc7271815 0x26b46448a2c935b 0x27fc3f988c11592)) (q (w 0x288c131874706da 0x28bc33386551452 0x18345fb8a211ace 0x1e02131c1b70356) (w 0x329c23283e31a1e 0x1cd43a587270d0a 0x247c1e586a90c4a 0x25fc4c0897d130a)))) (q (q (q (w 0x8dc4c3897b1282 0x354c0a34aff9be2 0x1e9432a8aff0aae 0xddc3a387bb0f62) (w 0x6ac0d081b504c6 0x51e01c8157032a 0x1fda0abc6c30f21 0xce2131c36d1972)) (q (w 0x2d9257fc0f5078a 0x37e43be89530736 0x1de41458bf09607 0x1e643ab8cb904c6) (w 0x1ddc19c426386da 0x2d961b68747061e 0x2d9e2e983f50f0d 0x32f45bec8c310d1))) (q (q (w 0xd8c1f1820f087e 0x2e161b6830f17e6 0x25da581c1b71605 0x23445b38b850232) (w 0x3dc07787350d52 0x29941318b6514ce 0x298452d82d51606 0xc3c1b686670caa)) (q (w 0x297c01c8237140a 0x28740db8a591342 0x6dc5c64b03828e 0x63c0b380bc96cb) (w 0x36dc30185350156 0x6ec1f185bf0b5a 0x1c4098892f17a2 0x6dc6fc895300ce))))))) (q (q (q (q (q (w 0x29943bd8b6512ee 0x51c52c8a1d1606 0x1b8c10b86ba8263 0x242441888db048a) (w 0x326c3b38523121a 0x3634243862c82cf 0x235c2608831116e 0x1adc37385e311c2)) (q (w 0x59c382874d10aa 0x20f443d88a711a6 0x1dec5b281311a12 0xe841d88727133e) (w 0x1a145188a5d0efa 0x2c0c5328a5905aa 0x4c60a38a1d036e 0xfbc3b38af9087d))) (q (q (w 0x1a140988a670e96 0x287458181b705aa 0x51c52c8a650e4e 0x4c43338a608263) (w 0x3782098c1470072 0x2324341886f09da 0x189416a8c2118b6 0x122a0b3c2170e7a)) (q (w 0x2d74415864119b2 0x2194434806b158a 0x2fec1f1843f1b7e 0x1e640b386a70d56) (w 0x85c39e862505aa 0x1fcc5be843e82cf 0xb540b38a6707de 0x199c32a8a6114b6)))) (q (q (q (w 0x28740db8b030262 0x2974518899f0072 0xe2098c14714b2 0x40c4bb41678cce) (w 0x1cd43548c9e8917 0x236c32a8a5b0c4a 0x241c4848b5d1172 0x299c3a587671202)) (q (w 0x298434287270f4a 0x51c0988a5902ce 0x4c41bb87470072 0x1ec43a341678072) (w 0xddc0b38a650983 0xe60a380390262 0x51e2ab88ad0afd 0x126a0b3cd6b087d))) (q (q (w 0x163c51544ed809e 0xfac10d83488bc7 0x8741a6487b8e7a 0x20ec41b87d50c46) (w 0x13f427c863c914f 0x30c01680c089f3 0xb3616684409607 0xd1a5b2c5f70afd)) (q (w 0x229a5bec10307da 0xeb43b448a78e7a 0x334007847c970b 0x1842b485b10b4a) (w 0x2e3606a815280c3 0x18825e8c48d0415 0x31ce2f98bf78a62 0x3226354874b15d5))))) (q (q (q (q (w 0xf8264dc83f1225 0xf8639a86a90e96 0x28ea64fc7af0e8d 0x1e8c3a34ca79592) (w 0x13cc0b7809699b3 0x2f40618283006a 0x12c628984b089e7 0x243e342874b121d)) (q (w 0x1d1a667c6bd199d 0x172c3b84d098f4a 0x172e39583ad0d0a 0x1d1a687c79f17f5) (w 0x19243684d1f8f5a 0x1aa43c246498a2a 0x329455f84689a9b 0x2f4601e8bd09acf))) (q (q (w 0x82a61dcc3b0ee1 0x1e0a6c9c33b17da 0xa9c05d4d9f8dea 0xadc65b4dab8152) (w 0x44c08c889a996f 0x3dc077889a9b67 0xc3c66b8bf29b83 0x376e02f823499af)) (q (w 0x30aa6f8c60112d5 0x1c9c6854c2b8e6a 0xca43704d0b8c4a 0x37de3548c2b0653) (w 0x1e543c98cb71785 0x1e943c94bc3883a 0x37e61538234996f 0x30cc3c04dfb86ca)))) (w 0x380e08f8c449bfb 0x47c2c285ef184d 0x613c30f18aa 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019703812),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,130868728892618215167950853),(28,1026920227353051177),(37,13208400238163494363143),(38,9298163434072474353694),(40,9261292448533922095272),(48,579423948211471653439678988439),(73,38388006981236198748946464),(78,3189150858733221330172583010611119795462086660),(79,15503966423),(81,846777897163571333),(91,8412562077158187901096),(100,38388006981236198614687776),(101,129660319644891343849947155),(103,67101286662870320377127054),(105,1126024163603161235),(146,117659959279767),(147,5192876282482411811793592086970527),(152,8412580088252323250217),(160,14094540948),(163,122060220571810),(171,9445881521099398168751),(174,37783101282034713109168169),(179,7261894955399552817959096874819616),(215,12986944728737794727953),(224,1153060608666992827),(232,13023973324872827199510),(251,10773132750418941878276),(252,10773348923201055662084),(259,810742502202318980),(260,1026919682631073957),(261,1026915284316102788),(262,1026919682362613892),(271,10846928735012546469894),(272,17614360195764927671581866039235985412),(280,819750800968704134),(281,1035927981531660455),(282,1035923583082487942),(300,14794766160564486242338),(305,5172640921855320734684142732902562),(318,130870204740245898366582796),(322,1153061709319749822),(333,86441664311034065799340054),(346,1333157302144147492),(352,9372080983420290474079),(358,11806208974138261110801),(366,2271892338242268744948661323317264),(396,837769598330101906),(399,1387141674136010772),(404,1724940787072729168),(405,122060220588167),(408,11437535333329435811878),(418,1144034165945630846),(419,1396149973036613654),(423,9187442420738211446838),(452,1080995317645164735),(453,14093884496544902029359),(478,117268165960611931365933084),(482,8633927506343123763357),(483,9335106447525834768546),(494,1135012671898681500),(496,38388006967749042118574128),(515,120897230824728158263427102),(517,8633945526239057166495),(522,8633945523490613641361),(526,9408893424920318804130),(542,2576145825245690521095919175467039),(568,80273342496835),(573,887298196832829572),(574,896305396087570564),(575,950348591616016516),(576,124804368744580),(579,178125984538628),(581,963857187447693335),(587,115461233888888550155075646),(589,1468220762757849094),(600,1035950524204638342),(608,139104932602040),(609,15237582613718174720022),(611,15053020595190753755202),(613,923326993851793540),(616,932334193106534532),(619,986377388634980484),(621,119860593524899),(628,15495751454661412421644),(630,1468220762757849127),(631,77380661434356521609445582),(633,7674566192526900969608),(636,13208400238163494838351),(639,1148557009912176828),(644,5192876272810820787439669213397137),(648,37783211994006760236384288),(663,1896106156053831718),(715,15827855906080488570906),(721,139654890217658),(741,37783101282035263066349621),(753,136352327540800),(785,14647012062339642089476),(787,15436906723),(804,131957435981998),(827,1603345246199783460),(841,314474553079777614144353992736),(843,122060220317767),(847,1135039063399366860),(848,1080994217999302828),(849,1135039063399170220),(850,1135037413527748780),(859,34156139337734041719144480),(860,13503584177088541343790),(861,13503584176538181550126),(871,1144046262788341934),(872,1080995317645164718),(873,118211594543263),(874,1144045712428351662),(892,1387154319325175837),(904,128150638416193211930918962),(944,1144052860663316666),(953,936857587298787463),(958,37783101282017120587423776),(962,1720444884026638398),(963,38387453479834795660148768),(973,13208364209366676987945),(976,1855518784765689888),(992,122060219670551),(994,1144037465621381278),(997,14351864145614343290884),(998,1396185707164516383),(999,1022563257273840241868556894227),(1000,14647012050793696116740),(1001,10957897438628055236646),(1002,14942159955973048942596),(1003,15089733908562725355524),(1004,7748447747163028619411),(1005,15385147571202888736788),(1006,3514653),(1007,14352044302795457003554),(1008,3547445),(1009,9445602263833815408807),(1010,14499618255385133416482),(1012,3252489),(1014,3318029),(1015,3350797),(1017,108203546837467422882455593),(1018,3318031),(1019,75264044833085625088704680),(1020,3481873),(1021,126034501461787381667758092),(1022,14352044320389790793794),(1025,3449113),(1027,3514649),(1028,3547417),(1030,3318043),(1031,3416349),(1032,1616860993890975852),(1033,3547421),(1034,3383583),(1035,14093884494344469831742),(1036,3514655),(1037,3547423),(1039,3252517),(1041,136904298733752),(1042,3252519),(1045,3449129),(1046,37783101282017120117661734),(1048,3547433),(1049,14499618272979467206722),(1050,14942340130748496445506),(1051,14610298719827390726178),(1052,74960485212607560323203220),(1053,14905446625006743552034),(1054,15089914065743839068194),(1055,126035018231867610875183154),(1056,127243944051482240049889330),(1059,72845455256526777146785932),(1060,3121461),(1063,14056905428455328612372),(1064,2548009),(1066,123314603042287727034376258),(1069,314474553079777626238512054303),(1070,1148554258851012728),(1073,129202415255684),(1079,3547457),(1080,3252549),(1082,3219781),(1083,3252551),(1084,3318085),(1085,11437445232199360462895),(1087,3252569),(1088,3318087),(1090,130568490055422470280331314),(1091,11474446839726003904543),(1092,14610298737421724516418),(1093,14429888645),(1094,3318105),(1095,80273342496803),(1097,80273342496875),(1098,2810177),(1101,756685010740740136),(1102,1026900988382969956),(1103,864771401797632064),(1104,1134987379439861884),(1105,12950091770787864870978),(1106,1143994578694602878),(1107,3456759802610970293228846808983953707645419524),(1110,118210856132770),(1111,3514721),(1112,1080944183911415920),(1115,3416421),(1116,3449189),(1117,3481957),(1119,2941225),(1121,3449191),(1122,3481959),(1125,1711436585663037531),(1128,963850593599782998),(1133,3481969),(1134,819735405523927094),(1137,124826092412252981700476978),(1138,1035908187637710950),(1139,1008886589873487968),(1140,810728206269186100),(1141,657604719426961424),(1142,38388006967746293204910118),(1143,38388006967746293205008422),(1146,3121529),(1147,279804976653788186214161260582),(1150,1878069771338817572),(1151,38884340957047103400135936313234882695),(1153,1148555358832672879),(1154,7748667831708851914846762539794462),(1159,314474553264290115619352199216),(1160,881506399539432151563895119892),(1164,1711436586065731685),(1169,940903648091924295048869347388),(1174,36574359997397222918848544),(1192,15385039458423552778281),(1210,711649014467035166),(1225,968389929234120836),(1228,1134992872366907445),(1230,2150098842092411620113824656441348),(1238,1711437685778686053),(1254,3434472669205577010996348624683282611283591174),(1268,68915560935102388437680265),(1281,1117012568181407864),(1293,15385107034410947723300),(1305,37783101282017120117661728),(1307,4612194980714644938793),(1309,14020088513050473963580),(1311,15975411826677053276182),(1313,37783101282034713109110825),(1314,1724947384947867756),(1316,38388006967745192753815583),(1318,1116972980930379896),(1320,631425591623309979134427627668),(1322,36574359997394473804275732),(1367,11806208974138932191261),(1368,139104864895004),(1369,120410953367750),(1370,828761848849604741),(1371,855785096552554646),(1372,6936804533563372576901),(1373,14093884498194169839678),(1374,14093884498192558907423),(1375,9408893426020367302818),(1376,1607847196761096240),(1377,1148536116574019782),(1378,3383607),(1379,14093884498192760234015),(1380,3416445),(1381,28318010464902690997973752619012672195767316824068),(1382,115457101795695841719935038),(1383,631420148985217471730276384918),(1384,1153061708313116883),(1385,11437535333329435811862),(1386,945879886451055134943434170390),(1387,11437512784544503603222),(1388,11437373172956055117855),(1389,3383679),(1390,3137917),(1391,38388006981248293578178591),(1392,123709488226454),(1393,14094073989),(1394,14094344325),(1395,16845807749),(1396,3121521),(1397,37783433390990833404969040),(1398,11363716799950764785693),(1399,1157562001754161216),(1400,9297884160865784561694),(1401,13208400242012121243718),(1402,3137913),(1403,9150310206077084893214),(1404,3121473),(1405,1157562001888608320),(1406,1148548761762881695),(1407,70728949664524332602507421),(1408,1144019871287582878),(1409,7674638256168252850309),(1410,6641503475754548494366),(1411,9445881521097653362847),(1412,11474397264393022095380),(1413,2629941),(1414,160950945671151468505186172948),(1415,127008023134358),(1416,1013428127752511638),(1417,1153061709319864508),(1418,122060220391559),(1419,140202162249863),(1420,14093884496543291547703),(1421,11437512780696078565398),(1422,1153060609605869629),(1423,2629943),(1424,70729281728435107755532450),(1425,67102393593621030745907350),(1426,11363739315200122454036),(1427,14094073925),(1428,3023207),(1429,981897982156210240),(1430,9150553421901131186296),(1431,38385793097219529056239648),(1432,2150158270771006118241827568320546),(1433,103366442524819),(1434,896315842521899142),(1435,77380144655278989490192553),(1436,968383332164452484),(1437,6936804533563641110676),(1438,36574359997397223053164576),(1439,855785096552300691),(1440,299617157098678046302916575261),(1441,139654620700759),(1442,1053947328648847525),(1443,3416373),(1444,118211594076295),(1445,9334881264245931221140),(1446,3137857),(1447,38388006850631808615448607),(1448,14093884498194169970782),(1449,3449209),(1450,8855473082259450224692),(1451,299617157098678050151677026333),(1452,299617157098894225683039649809),(1453,1013428126947205270),(1454,3383655),(1455,2941285),(1456,13577312605488041033805),(1457,950360688727212182),(1458,1148538315932844230),(1459,38387453493345593602605087),(1460,255035295425001063863829135382),(1461,5071218963364539035397663084396678),(1462,563017027187785757),(1463,1697925787183644732),(1464,1391681012522451004),(1465,37783433390961692521037844),(1466,279804976653788186213557207060),(1467,1711437685778710588),(1468,124259512500402),(1469,14899929238),(1470,1396151622304055327),(1471,124826276771579287776452646),(1472,8191322758107861598354),(1473,2531625),(1474,114852565098911132446892085),(1475,2629929),(1476,93998336330025013019721750),(1477,1391682112235405372),(1478,981886983952621719),(1479,11806488217657465503775),(1480,1153061709319880926),(1481,3137847),(1482,38387896201690914952200230),(1483,2150098843603384418178676142686212),(1484,5132029041279524382573637607260294),(1485,4169450602747180384273),(1486,1878069772278464572),(1487,15237542059880044871702),(1488,11363716799950899028004),(1489,15385147574505182167100),(1490,13134635787014290317348),(1491,1121496924677243028),(1492,11806488200064608370720),(1493,11437512784544503603238),(1494,11437553318590417379366),(1495,107598678045244540162842665),(1496,579411555725583813176189960340),(1497,14094442945647475408958),(1498,10920927384338698674214),(1499,9334881264245931221125),(1500,626461136084909589234153734276),(1501,8855464076159572877366),(1502,37783433390964441904054301),(1503,287221736446443471758726299680),(1504,287221736446443471758726266900),(1505,5192928278685214803058177340702882),(1506,309521886338974364513270726688),(1507,37783433354935644281241632),(1508,114852565098911132782395437),(1509,940872213290279999756806094897),(1510,810733703222796349),(1511,1616826354777767958),(1512,108313439436965),(1513,14020088513050675093573),(1514,846777897297813668),(1515,3547447),(1516,15975411826677053276198),(1517,11437512804885938495526),(1518,13134635787014290317380),(1519,8633945525140149616802),(1520,138003139313814),(1521,1148548759614873695),(1522,37783212016524757567905824),(1523,89464680070542517336350758),(1524,2924841),(1525,1121499673590669445),(1526,828761849185280148),(1527,11437553318590417354790),(1528,1121499673590669476),(1529,1121500773102297238),(1530,3481897),(1531,1153045214564835488),(1532,14093884494344268267571),(1533,1153061709319880894),(1534,819741999438938135),(1535,1711436585662644275),(1536,1927609364018274324),(1537,137454121574547),(1538,7748434239113395355795),(1539,11806208974137992675345),(1540,138553766912117),(1541,14020088513050675388517),(1542,114852565098911132782338093),(1543,7084252354570109820981),(1544,623979815286658158755778363540),(1545,19647332212727234408218646),(1546,123709487833238),(1547,1950085029682266148),(1548,14430011540),(1549,1441220604597764125),(1550,14093884498192089227295),(1551,9150553435095270719608),(1552,108203214782563297228415017),(1553,5192876272810894574414864539975825),(1554,5192928278684144909916849378164881),(1555,345768261637988812022439192702677134147719),(1556,62870636662092569238446216),(1557,14093884496544566927454),(1558,17613853160286055090968586459025743899),(1559,314474553264290115618882584624),(1560,614087781132905173920030982280),(1561,3137895),(1562,117658348609669),(1563,77077839598069161934553250),(1564,5192891141994123632034088530215056),(1565,1607853794233516092),(1566,13171538285660035973180),(1567,1013428127752904902),(1568,118210788769939),(1569,118210789040275),(1570,14430027926),(1571,968389381894627487),(1572,13208332683068297371689),(1573,9408965501208202059959),(1574,8633945525139679756445),(1575,9445881521098324426911),(1576,11806425149670160670752),(1577,202317723689008),(1578,896317493198864519),(1579,7674638256169058181253),(1580,2576140873485644109582156943425570),(1581,292188005484523999757662027814),(1582,569516195697485668369336287366),(1583,1416267480067650669641118391654492923136122914),(1584,162730942472227),(1585,118211594469399),(1586,2576138397605860767789380566040598),(1587,77380144655278989221683360),(1588,5192876272810673208979631618916509),(1589,13208422764408774385734),(1590,37783433323428588294578205),(1591,16712032368),(1592,85837090770293658451419156),(1593,1153045213557817503),(1594,5192893616363044919269152202686623),(1595,9445746393866908729503),(1596,9445818456958974943392),(1597,1153061709118423151),(1598,37783433354955436497272868),(1599,77378373727311667765043360),(1600,3023129),(1601,7932901679850289528979),(1602,5192893616363044901254205212475552),(1603,8523251547150365376687),(1604,38388006981262590115373136),(1605,9408708773487305965734),(1606,6936804533563976507539),(1607,13134969053386245947428),(1608,846777897163235461),(1609,105014636109975),(1610,9445872513900143747260),(1611,9445858995404277252220),(1612,9150454357554480742416),(1613,115759148765143262890180658),(1614,3166850110876437549465608523531967169692860433),(1615,139104932864184),(1616,38388006981262590115184688),(1617,9445602261633180622909),(1618,77380144655275690485457056),(1619,15385147574504980783164),(1620,67102393539577835217404049),(1621,4739395698190227625454252254087537728493994025),(1622,2941239),(1623,9298023808193663434908),(1624,8449437547608159715461),(1625,1153061709118161007),(1626,1153045214564450385),(1627,9408965514402811355326),(1628,5192928284428055190603983178080418),(1629,828762948898250902),(1630,13208400242012121243686),(1631,1148541614467727510),(1632,2576145825245948775514051426197536),(1633,828762946816958503),(1634,13577375657532561612848),(1635,1080943079768596521),(1636,13208400238163696074790),(1637,5152311453301138413230828601655444),(1638,1148524020133961878),(1639,77077913385045457242562722),(1640,7748461272806525780115),(1641,6494006103054195196039),(1642,8855464055267173736489),(1643,9187334333803909259399),(1644,140204444491960),(1645,9335106449725394895010),(1646,7932969247590541836447),(1647,13208440776058035019846),(1648,6936768500364279586829),(1649,1080969466973855761),(1650,8855301925678172479529),(1651,114362363740231),(1652,9297978754048064987190),(1653,77380661380303427791585442),(1654,9298194926832661831741),(1655,93701196901639459355156502),(1656,633902377769191254640641196191),(1657,14093884498192089202719),(1658,11437512784544503349267),(1659,136904298733749),(1660,14093884496544566927422),(1661,1396180759832092691),(1662,968380035039142047),(1663,4612235513113841639501),(1664,869298094457921700),(1665,131957302001836),(1666,77078171589914098054824056),(1667,122408425186410819356295234),(1668,140204444229816),(1669,13134644792563942072388),(1670,1148557007630377119),(1671,1148557009173881022),(1672,108203214751035348977377321),(1673,108203214751036998244818985),(1674,115457101777677044089806879),(1675,99515802632259),(1676,936862535100989575),(1677,13135216812939409236035),(1678,119688342092277903713206338),(1679,139104932995256),(1680,31133566412661804285370376),(1681,140202162667727),(1682,1148557008100139198),(1683,139104865599608),(1684,1148557009845149816),(1685,127008492937426),(1686,9150589481488032718968),(1687,9335169512214403211384),(1688,122406174359337265258348548),(1689,108203546859990918712016966),(1690,108203546859990918712041542),(1691,58337607596435821894566047),(1692,7637744768020833730696),(1693,579421832369791269522193391749),(1694,869299193969549462),(1695,115457101795695840444506143),(1696,1603406819454976035),(1697,11843341154166113714198),(1698,11437512784544503578655),(1699,14020097521898996146236),(1700,115758115495227372037423126),(1701,22972136520616394549673988),(1702,14093884491596093440062),(1703,2804215866271247515654),(1704,208915598835819),(1705,118211594150023),(1706,1711436585662636061),(1707,869298094457921684),(1708,139654956302364),(1709,1148557009375576286),(1710,9445881522747390484639),(1711,9150584977886995742750),(1712,14093884496544365264951),(1713,77077913330981370322133154),(1714,13208400238161615544358),(1715,42540468476324067326170671135197511840),(1716,114861087508183984672219213),(1717,13208400238163695902767),(1718,3088741),(1719,1139516820879220884),(1720,178126320082948),(1721,13134604257418516668484),(1722,1139516820879220900),(1723,216059135696900),(1724,1720444884563615838),(1725,8228216230858358964254),(1726,13208413748962578186278),(1727,940942028867043202432672047140),(1728,11806488233050628382752),(1729,940942028867043206284452593724),(1730,945846641390403718),(1731,11806479192865621934111),(1732,10920657160112907026437),(1733,8634103167071704154212),(1734,1333121018260430853),(1735,13208413752811003355174),(1736,140202162446495),(1737,68915560935102388437680260),(1738,1265537886321950728),(1739,7932955736241568268447),(1740,118207567093831),(1741,14093884494345342009403),(1742,11437512780695877238815),(1743,14093884494345812033598),(1744,9298167939327006572692),(1745,118211593429015),(1746,13208332681418425950249),(1747,1616862092597116990),(1748,72845418376549429549342860),(1749,52896666541324006669254792),(1750,70730204196258027511496836),(1751,15053047628335000698926),(1752,12064648055249806393410),(1753,6752265023136403062824),(1754,122105418783587037975224354),(1755,981902380337037398),(1756,77378373745326066475860143),(1757,77378373745326066475860127),(1758,614081130122138649675026276472),(1759,19647332181198188725927944),(1760,815243901531111464),(1761,74961592138865116760277112),(1762,122060220809351),(1763,33249260523575288627798024),(1764,118211594346631),(1765,114362968227976),(1766,9408956502805039865976),(1767,1950094376940568608),(1768,74961333834901890245099640),(1769,287233222680611878381157646344),(1770,1139547059797999736),(1771,38388006981236198748717085),(1772,15237582630764162039870),(1773,1035923583082487959),(1774,1932061833804546056),(1775,1400637077774827528),(1776,1148557009912430780),(1777,8892384591956164354210),(1778,140753260757118),(1779,103366442524835),(1780,136905372475576),(1781,65804533986295577216752288983165796418),(1782,255035295425001063863829135368),(1783,115461875736723),(1784,9408843898517549547550),(1785,628941247846620404402334777502),(1786,38388006981236198278955037),(1787,38387896287284599861264464),(1788,1035925232349929606),(1789,569509848836932696514374058118),(1790,13245334269154263154750),(1791,8855419053362740494448),(1792,279805582444908603931017486344),(1793,118210789040263),(1796,5213210682546026171505261765771396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3612702c6250c5d 0x2b826c2c1170aae 0x16c400a85310ee6 0x1dce25285a50ace) (w 0x381e0eb81d90691 0x28da705cac511e1 0x2f2c3c04e0d875a 0x219c48989010872)) (q (w 0xc0c1d6883f11c6 0xfbc3a5847908ee 0x106408189729797 0x1d2c529879319de) (w 0x38462c78a349c1f 0x18b2709c3ab129d 0x1c8c70ac7431ada 0x385e342847908e6))) (q (q (w 0x1b0470cc5f10f29 0x38762d98a4e9c37 0x387e00c800f08e1 0x12342b44e218a6e) (w 0x38763908e1c9c47 0x20fc712c8f30e85 0x12344914e278e96 0x11d4688492383ca)) (q (w 0x150c7104d1188f2 0x16344458a308a87 0x388c2ab8a309c43 0xf443bc4e298b1a) (w 0x226234ec69d0eae 0x16345184899947e 0x38b632a8a3c9c57 0x2ebe23c8473175d)))) (q (q (q (w 0x22f260bcc171179 0x12742c14e2f8fc2 0x38ce1818d449c63 0x10ea71ac7990509) (w 0x1a9c31e4d439a86 0x150e52085429c6f 0x2e2271cc74b1631 0xfb40888ad90e7e)) (q (w 0x17d42f689731462 0x2b662e3847708ea 0x1aa467c8c330c79 0x1d9a5c4c47908ea) (w 0x346c71dc8bb1212 0x293c51c87270d0a 0x11d4085857a9c7b 0x10047194e3f88ee))) (q (q (w 0x346c5af8d109c83 0x19b45238a3d1396 0x1cfc33386610caa 0x18f43a48c7a9c87) (w 0x11dc23a8b5d11c6 0x1d247074c7b88f2 0x23244608bd7107e 0x33644e5837d1a22)) (q (w 0x31ec45a8d1b0cc6 0x17b423c84770e7a 0x293c3948e431462 0x28043d189e70606) (w 0x3942da894e9c1f 0x39160e186209c87 0x1612723c5570afd 0x3712255c11b0956))))) (q (q (q (q (w 0x31ec5294e498aae 0x392e40c885898f7 0x160a726c7650c59 0x193471e4e4f80be) (w 0x54e2cf81529c7b 0x1e4a5e5c7291795 0x1d1a1c4c78f0712 0x2f5c5f74e5186ee)) (q (w 0x19143848e539192 0x11e423a86a91712 0xc8a322c3ef042e 0x19272ac3030e52) (w 0xeac1914e578466 0x396e2468c189cb3 0xd2a72ec7151b89 0x1d0a725c17f1c96))) (q (q (w 0x1ccc1f78cf90dea 0x39860d4843a9cbf 0xc0c1914e638766 0x399e0cf843a9ccb) (w 0x542a14e6987da 0x2d7447887428a87 0x39b62ab8b0e9cd7 0x387a737c09f1461)) (q (w 0x1a540e04e1f802a 0x14dc52085428383 0xecc4a7454389d6 0x1d2c564876b0b6a) (w 0x39c65278a5311e6 0x28c44b981110af5 0x11dc23a8c790be6 0x290470f4c798b8e)))) (q (q (q (w 0x387c63c86209c3f 0x194c51e45438a86 0x150c44b88c51a22 0x16c42a1c5a50e66) (w 0x1f3244bc7bf1402 0x85c52988c917ae 0x387c51e8ac31a22 0x16c404f85571b5a)) (q (w 0x16347108a310b4a 0x225c30c81c512e6 0x28043998a411336 0x266e70e8e6a912f) (w 0x344451e858d1cdd 0x272c39986191336 0x1e9c73887429337 0x1ccc4cd85430f66))) (q (q (w 0x28642d889cb1c3a 0x19ac50089cb112e 0x225e14886a28a87 0x38aa4cdc55b1c45) (w 0x38a45208d170ee6 0x16cc70b8a4e98f3 0x280451c8a470e66 0x10e22a1c54318f2)) (q (w 0x2d1c1914c7987de 0x143428787949a2f 0x2b2449183208a1f 0x36c47d88f30fc2) (w 0x1c941818a550e86 0x28e42da894f0772 0x1ccc2d98a4f1c2e 0x11e423b8e269247)))))) (q (q (q (q (q (w 0x385e41f8852929f 0x1e3c07d834b0e92 0x17ac3ca8cbf07c6 0x38ac23c84770aae) (w 0x253c52987a70d82 0x293c70f8923148e 0x1ccc2d985a50b62 0x387a23bc7250606)) (q (w 0x279a491c5a50a62 0x11de500854308ee 0x291c50c87391795 0x1ee43de8a53149e) (w 0x34d22a1c7a30f5e 0x28e45238857118a 0x198c3348e33147a 0x11d42f789730cae))) (q (q (w 0x2b6452983ef0e72 0x38fc0858898929f 0x253c1be48998606 0xfbc44c8a310e8e) (w 0x10bc56c8a530e72 0x11dc52585430636 0x2f222a1c5c71402 0x1cf468848998762)) (q (w 0x292c5008e2d129f 0x31ea56ccb5d08ee 0x1cac2a1873d1a6a 0x286451e8a390606) (w 0xdec32b866313ce 0x1d1c56c89cb06f2 0x11dc5258a0108ea 0xfbc1a5454396ba)))) (q (q (q (w 0x191450c4ad98606 0x279c1bc83771396 0x2f2e2fa8e449793 0x1c45be892b12e6) (w 0xb54464824517ae 0x272c50c82171a22 0x24ae39e837906ee 0x336449585b31c1d)) (q (w 0x150c4138a0114a6 0x384a495c4771496 0x390c68d83230b76 0x198c50c8a390e56) (w 0x150c45a884506f6 0x280418184771496 0x71463b8a308a87 0xd3420089730216))) (q (q (w 0x191410b8a191756 0x2f5c18185431396 0x24ac354863d1192 0x11e4500873d08ea) (w 0x1cf423b8a4b1792 0x292c3a3892b1402 0x11dc5258e2d08ee 0x150c3338a468a87)) (q (w 0x1a8a2a1c4771496 0x2e245234645851e 0x38f2351ca4f0e96 0x28f45238a4f0e96) (w 0x286439c83ef0d46 0x1ee43d18a530f7a 0x292c2a187af1402 0x1574695447788ee))))) (q (q (q (q (w 0x14f449184768a87 0x1cac5d7447788ee 0x248e2c580388d47 0x1a8c4f38477146a) (w 0x28e44a788c1116e 0x195433089cb147a 0x1b92351ca010cda 0x11dc708492b85aa)) (q (w 0x12fa23bc6a31496 0x155c69146a38a1a 0x25ce2ae8580929f 0x1d1a500c20f0c81) (w 0x155c65f4a198f32 0x294e38e8360947b 0x1e3a5c4c4cd0c11 0x11d46994baf8bda))) (q (q (w 0xa24103447588f2 0x2f26212836688f3 0x12fa63dc3ad0875 0x12bc4c94d1180f2) (w 0x2c824c9c5850b02 0xffc5984b2185be 0x3d419d4d1b87f2 0x2fc2699c30f06da)) (q (w 0x1d5c65c87790c6a 0x1bec379834a9a6b 0x156c07787d89c1f 0x33e06680ce8fb3) (w 0x521cbc39702a1 0x2fea708c5310a7a 0x3c6ff4e13883a 0xcb418c4dff952a)))) (q (q (q (w 0x16b46ff40d181a2 0xb412a432d8b7e 0x2674191402d806e 0x2d962ae8b64933b) (w 0x38763a583b90ed5 0x1b4270fc3b70ed5 0x31fa710c2b90a3a 0x19544d54c7f8e2e)) (q (w 0x38a64c8873d1c4f 0x21446304e2b86da 0x26d44e082d517de 0x75c3dc87a31c5b) (w 0x248c4d14e3d83b2 0x26543148e3d1c7f 0x26241b6899106ee 0x18043ca4e3d86f2))) (q (q (w 0xf8c08586a7133e 0xd3465e89c112ce 0x2d745f78b7d1c0e 0xb546308827158a) (w 0x199c32a89b51356 0x38ac71e81d903ae 0xdb44c88377132a 0x3182703c3791312)) (q (w 0x2e1e16a843f170e 0x38ae4e088ef1369 0x327c66c87b9137a 0x262401c89a30e8e) (w 0x223c65881fd134e 0x75c4cf811f022e 0xc3c19c839b174e 0x19b44c44e3d86da))))))) (q (q (q (q (q (q (w 0x39161b684c09c87 0x2fac19c80cd111d 0xd7c11183c71cd7 0x26bc0e98bf319ae) (w 0x268a737c36d061e 0x33047134e71993e 0x19843fb4cc18736 0x6942e98cc10fef)) (q (w 0x327c68f89a3136a 0x2704336898906da 0x1084211899512ce 0x33061f1825b081e) (w 0x10bc215866d016d 0xce4066888f0232 0xf1c5f5836d061e 0x1dec0e989af1982))) (q (q (w 0x389c72289949c4f 0x10740fd82629c4f 0x26bc66083c7066e 0x98e1b6830f03a6) (w 0x223c313839901a5 0x7ec112822704da 0x34e18789af03a6 0x39c2722c0ef111d)) (q (w 0x34c4c4836d1246 0xcdc4e08e2706c6 0x33041e3833917d6 0xdb418781d3135e) (w 0x1aa44d540d384c6 0x268c0cf864d16ce 0x270420d89670b76 0x10244ca82d5083a)))) (q (q (q (w 0x7fc4c4820304da 0x26bc66083c7066e 0x196c4da830f03a6 0x2e1a131c36d01a6) (w 0x265413189430336 0x262420d840912ce 0x80c0ff89b504da 0xf1c19b80d30cb6)) (q (w 0x26bc0e983e31982 0x223a069c36d061e 0x98e06681ff81ee 0xdb40698bf319ae) (w 0x38f421e89669247 0xb544d581a90226 0x26541158943111e 0x2e645a58cb10736))) (q (q (w 0x26bc49183391ade 0x2624187835f19ae 0x2fcc32d89b51cde 0x34d221ec36d01a6) (w 0x74c21e89c10f32 0x38fa21ec36d135e 0x39bc21e89890f5e 0x34e1b6874701a6)) (q (w 0x250c08c80f1111d 0x3340cf81a912ce 0x30743d189c0887b 0x21942c58adb1346) (w 0xecc21e87470876 0x34c4de80f51286 0x335c1f1811912ce 0x7fc08f899f06da))))) (q (q (q (q (w 0x47c6c241ff819a 0x1e8c3dc8e2a887b 0x162c4d147af83ae 0x269c4d587af1247) (w 0x10f44cf86610caa 0x5744da443d8e8e 0x19b433389a71312 0xe6c21e415d8cc2)) (q (w 0x7fc5d389bd0672 0x7fe187836d01a6 0x26f41cd843d174d 0x17c131836d01a6) (w 0xdb4187805f1cd6 0x162c67b89a284c7 0x334447811f133e 0x103c5ef8beb0672))) (q (q (w 0x26bc0e9826306be 0x7fc4ca836d061e 0x268c3d789a683ff 0x26ac0ae86610e8e) (w 0x3bc07b888f045e 0x2f7c1e289951822 0x26f44d781d30736 0xc3c1b18cbb01a6)) (q (w 0x5760ff8bf306da 0x98e3338b871369 0x2d14447828919a5 0x248420d80eb04da) (w 0x6a40d989671286 0x26bc0e98195033e 0x92413189888513 0xcdc1b183e30512)))) (q (q (q (w 0xc3c0ae833917d6 0x7fc5f9836d1976 0x1a1471d8d408493 0x1d2c3dd89b504c7) (w 0x269c3938ccd1382 0x2654204826d0406 0x32ec0e98bf30492 0x57419b89af03fe)) (q (w 0x34c4de836d061e 0x1d1a069c36d0e8e 0x1a14317415d86da 0x92633389b483ff) (w 0x18fa131c263134d 0x380c44742898d52 0x267c456888b1886 0x66c59e443d8b1a))) (q (q (w 0x23e43a147af8766 0x74c21e48ad97ea 0x3502069c0d31372 0x26e20e9c8b70d06) (w 0x3dc722443d8b1a 0x259e3a589c09243 0x269a5a5c58f1345 0xb546304b878c62)) (q (w 0x215c462863e9733 0x18fc35482489983 0xcea69ac1db03ae 0x382c3a14d858e3a) (w 0x5400c888e9c17 0x171c04f488f801e 0x38ae085834c9c4f 0x922491c5b31245)))))) (q (q (q (q (q (w 0x1984098424985aa 0x2624491874706ee 0x4c62d989a30cda 0x26e45a5c5b31695) (w 0x163c4dc41318262 0x1eb471689949c77 0x7640eb87b10f32 0x268c06989911c76)) (q (w 0x18fa098c1310b66 0x19b44dc47ad9b4e 0x4c609889891696 0x31825a5c0d31c51) (w 0x2e4c3c042498492 0x38a638a85809b4f 0x98e4d3872704c5 0x2652716c5c71855))) (q (q (w 0x27045cc8e3d9a12 0x22d44188b5d1a6a 0x1c9c342862f117a 0x26ac4da89a71c0e) (w 0x195433386611312 0x26f40ed81d50cda 0x20a25a5cb4b0262 0x75c1444a1b9436)) (q (w 0x17343bf428983b6 0xddc6f44b998e96 0x1d0c6b68d409a6b 0x264439989a70d0a) (w 0x4c44de872101a6 0x26d43278b4b1372 0x2d2c21e4d6d8ca6 0x33462ad8cd09c0f)))) (q (q (q (w 0x38fe4d386851a81 0x26bc2c787731345 0x26e4703899f1242 0x381c4cf8e5b1696) (w 0x126c6bb887c8ee7 0x18fc320868f0a06 0x22dc5ae8d410c62 0x75c3a188f311e2)) (q (w 0x76c0ea80050006 0x4c44de87210e66 0x269c06989911c0e 0x26e46b689ab0ee6) (w 0x2afc63340039696 0x166b38ca517be 0xc4c687291c7d 0x16fc2d6888e81a7))) (q (q (w 0xdc421e4131935e 0x388c2418b868ee7 0x1ca40ed81d50ad2 0xc9406d8003131a) (w 0x7540ec883f0a9e 0xc4c6872903b6 0x35020edc8b7168e 0x76419087650cc2)) (q (w 0xc4c6872903aa 0x76c21e8b47116e 0x26e4414824883b7 0xdcc4c481db0b1a) (w 0x1dcc4ca858d1372 0x92471589908493 0x76c42981d903ae 0x163433389b88493))))) (q (q (q (q (w 0x20b471e89c0887b 0x269c4d589890512 0x26d433086550cda 0xc4c681d7087a) (w 0x26e412481db1182 0x1f8446441db8b1a 0x76c49189bc8493 0xa261b884c083b7)) (q (w 0x389221ec661134d 0x1b0c66d4765968e 0x24861b88d088ee7 0x1cc44dc873f1322) (w 0x248e0ed87371382 0x26f441481d31bc1 0x23dc4168be70736 0x193432b89a71312))) (q (q (w 0xc4c681d903ae 0x26d449189950de6 0x270439889b90ca2 0x76c39d89ab0e6e) (w 0x75e486876a83a7 0x1984691896704c5 0x250c2e08131137a 0x26d4001898d01ca)) (q (w 0x74c4cf85570cce 0xc94395843c8263 0x26340ea81d90262 0x1b6c61041318006) (w 0x26ac3958e050e7a 0x198432a8991134e 0x26340ea84c106e2 0x26d416a89950006)))) (q (q (q (w 0x198406940038cce 0x26d46308003137a 0x2fd44228b5d0cce 0xe098884b1176) (w 0x390a069c5c71c91 0x36c59340038006 0x7564d7888e8263 0xc820ecc55715c5)) (q (w 0x38ea0edc7e10736 0x16940ea40038006 0x12742bf41d58b62 0x10f62f6857e84c7) (w 0x754131c5eb04c5 0x267c2ab80031346 0x30cc615400383a6 0x7565cf884483a7))) (q (q (w 0x335a416c4f5112d 0x1e7c34e488f86da 0x11d639a84748d3b 0x294244bc7391a29) (w 0x5c66849238eae 0x259e3948e1c9287 0x29524c4c3691909 0xfbc5bf498d8e66)) (q (w 0x26560d88bbc9323 0x124cfc1a516cd 0x1c945a040058f52 0x269e3998b569347) (w 0x360a488c72b1221 0x1c9c6b449ab8e4e 0x26d61388d7e935f 0x309a4dcc2cf17c9)))))))) (q (q (q (q (q (q (q (w 0x96c17f49bd99ee 0x134c30542fd85fa 0x1cdc5cc42ff8c0e 0x182e392898c8c0f) (w 0x26f24c6c7271369 0x1f449d49b586da 0x1dc52649bd93ba 0x33462049c193ba)) (q (w 0x29560fd8d7494a3 0x18c23d6c7350f59 0x2c9e31281ed0e56 0x2d0600180e31a61) (w 0xe14063804b172d 0x90419283210532 0x20c43f08bab069a 0x85c39e830317ae))) (q (q (w 0x9cc1904b4b8006 0x20c43f08b4b0482 0x9025a5c2170606 0x1cf46b582a30fa6) (w 0x1f523e9c79b042e 0xd34013804b018e 0x22dc56283250c62 0x1cac4148827168e)) (q (w 0x18941a084770606 0xc10b81ed0e7a 0x2d2c00f83248097 0xd0423b83030fc2) (w 0x8427184869697 0x2d2c45e86310c5e 0x20ec43c804b0486 0x1f4c31282170e56)))) (q (q (q (w 0x1e6c33a81ed0606 0x15544424b578006 0x21c424345558eaa 0x221627187559112) (w 0x2d5c44285551a95 0x18c431784e304ea 0x11dc3958b4b117a 0x1e6c33a8c490682)) (q (w 0x190412180470482 0xc312873d042e 0x20dc34486b88aab 0x221600188cf0cea) (w 0x90a467c1f50649 0x18c25a5c21900d6 0x2d9e39583251c5e 0x2dfe1c283870691))) (q (q (w 0xa645c3cbdb0c7d 0x1cec5464299853a 0x29f46c5429d8e62 0x116022821e972f) (w 0x2e66087830b0699 0x2e7e39887331409 0x2e7c509873f14c5 0x2f6e5d28a3a977b)) (q (w 0x32225f2cc3b1c09 0x19f461b4c218d0a 0x644754c278c96 0x30de49b8015001e) (w 0x244261dc419189d 0x6cc1664911916e 0x2d605a8612859b 0x310602a80590b09))))) (q (q (q (q (w 0x264a57acaf50e85 0x5c00585ef022a 0x31862478d109327 0x319e3a885d50efd) (w 0xc2ea85db1661 0x243443784388bab 0x33463ce8d5c990b 0x30b204ec0030139)) (q (w 0xc64e4c2d8006 0x317e0018c5e993b 0x273262cc00318b1 0xc11049cd8006) (w 0x1f2e00187ca8443 0x1f5a003c003000d 0xc3e847d78006 0x1f5600187d48fa3))) (q (q (w 0x20f241dc0031075 0xc41b483d8006 0x1f7e00187de906f 0x9623f2c0030fc9) (w 0xc59842598006 0x335e0018db49663 0x353a16ec00305b9 0xc3114d118006)) (q (w 0x229e00188a68c47 0x267268ac0031a35 0xfd473340038006 0x346e2c589ce933b) (w 0x251a698c0ed1135 0xeb41d589df0b82 0x352e433899d1a83 0x1cac4ef83ad16ed)))) (q (q (q (w 0x388c4a389d30b82 0x352c56480db01ca 0x353e2c589cf0aae 0x367a5fcc70317f1) (w 0x2b6c5fc83230de6 0x353c6a0899d10ca 0x352c5a385d307ea 0x2fe40d28bc09a83)) (q (w 0xfd42e987830dea 0x163c5588aa89a97 0xfd42e98abb01ca 0x144c3e24ab19a96) (w 0x19b46a04d4f8b06 0xa94405825903ce 0x4ac0bf81810286 0x174c1fa80df01ca))) (q (q (w 0x219440a8675034a 0x205c3c281a50876 0xfd42e987830ea6 0x6945df8ab11a96) (w 0x174c3c186f517f2 0x7b45df42a587ea 0x193c540865913ba 0x1cb4336880b951a)) (q (w 0x2fe415286f30e6a 0x2ac61fa81a50ba6 0x296c0f68e5b14f1 0x7b44e74d4193aa) (w 0x19546a04d4b94b2 0x2ac45e08bbf01b6 0x1cdc39a872d1016 0xfd45fc82a50de6)))))) (q (q (q (q (q (w 0x246a152c1a50ba6 0xfd4152880b9b9e 0x1aa43d642a5834a 0x1f2c3f34ab18c4a) (w 0x1f5441047e780e6 0x209410f41f983f2 0x54473421f906e 0x20865378019001e)) (q (w 0x18fa5dfc7d7098d 0x2d741a68d418e1a 0x2eaa6b3cbd71abb 0x86c35a83ff1b4e) (w 0x157c08b85809ad3 0x35de0f683249adb 0x12fa3b9c7731a1d 0x5040178d7f89d6))) (q (q (w 0x940fc4d838912 0x1b820fcc3210646 0x2b6c357877f09f6 0x362e47c88db11e2) (w 0xd2c58fcb1f155d 0xbc25f4d9f87da 0x373e01c88209b6b 0xc0c39f810b0695)) (q (w 0x114c22587469c0f 0x19ec34087789c3b 0xd2c07d8e6c9c77 0x1ccc3a188fb17ae) (w 0x27a71ec7250606 0x135420984110c12 0x38f45074e3f89b2 0xf8c2c48db71c7e)))) (q (q (q (w 0x13544108e1d1532 0x257271ec4d9099e 0x16d4564876b0772 0x25fc3a58cf31226) (w 0xf8c20984111542 0x2f5c7034e3f94be 0x38fc507874311f6 0x1c941f1856b0e62)) (q (w 0x35c65f842c9c7f 0x9ac13383191326 0x264c1ad8e6c9327 0x38fc6db85570e3e) (w 0x136426a84cf0d02 0x2a6471e831b0cfe 0x111471d8a9d1c3a 0x93c5e8435b88a6))) (q (q (w 0xcfc19c871d0ad2 0x163452f499384c2 0x18c64985831c7b 0x1c74253864b0496) (w 0x38f2649c67f0cfa 0x19fc340871f0aae 0x218c70e8a991926 0x11144c980ef01ee)) (q (w 0xd6e1ad89f50896 0x2a846f284190c09 0x9124c9c4d909aa 0x85c5d54c9390a2) (w 0x390e62c87809c7f 0x391610b8103068d 0xcda566c74b1599 0x27d418089d9049e))))) (q (q (q (q (w 0xf8c7198d451c8a 0x2a2439784450896 0x25fc2098a0f06b6 0x2a243978e0b0832) (w 0x2082705c72106b6 0x1bbc3108e338b1e 0x2b3455d8a950b8e 0x1364229845107c6)) (q (w 0x2a2439784cf09aa 0x2bd47058aa106b6 0xd6c544872f0e42 0x114c33d8681192e) (w 0x1aa4487435b888a 0xd6c70e8a98888b 0x27d41e6877886b7 0x1a043908725153a))) (q (q (w 0x2dbc3a1490f8cf6 0x22b41234b6f8e96 0x85c1af8a0e9c17 0x123431b4e1d841e) (w 0x904735c1e51ccf 0x39be4ec867f0cf6 0x81c738c30f1c39 0x276410b8a0f04c2)) (q (w 0x257407283249ce7 0x2e3470e81710602 0x23ec3f08e3d023a 0xdc4fa87250e86) (w 0x1cbc739803b040a 0x136413586611532 0x276410b8a0f06ca 0x8ec2468637041e)))) (q (q (q (w 0x8ee4ec867f0cf6 0x39bc11d8e6b048d 0xd6c33f867b057a 0x118422e89d914fa) (w 0x1edc719423b88c6 0x1cbc3a18721153a 0x118e26c84d5099e 0x23e423186611531)) (q (w 0x8ee53e823b17ea 0x399a34bc6970c85 0x1e425c6c67f0cf6 0x37aa70ec67d0d02) (w 0x38438485270fa2 0xc7c19086e50432 0x1f8456d88db0482 0x23ec47888f91062))) (q (q (w 0x16cc00e88210e86 0xe6c4ae89f5040e 0x98471d83d3079a 0x19c426c84d5099e) (w 0x243c39789d91482 0x1b92070c6a903ca 0x2b6c46d877f0c1e 0x1aa439788f111f2)) (q (w 0x171c65a460f8e96 0x2b6c46d877f0dca 0x72c3a188f111f2 0x1d2c54c8a95121e) (w 0x183c3a14cb5953a 0x38454e8cb51042 0x2e3470e8aa10d52 0xaf454c872f121e))))))) (q (q (q (q (q (q (w 0xd6c26c84d5099e 0x2a54133826105f2 0x38611d8a7d0cba 0x38211dc68d1661) (w 0x1e42070ca7d0cc2 0xd6c3c8460f8f4a 0x38ca65ac6810cfa 0x183c54c8cb50f56)) (q (w 0x1354267867d0d02 0x912307c35b09b2 0x37c6884cb5842e 0x24dc17a866e9bd7) (w 0x18a44ec863900e2 0x32d45074e1d81c2 0x9140f689f51ce2 0x1d0470e4e67848e))) (q (q (w 0x39ae0f6831e9c3b 0xaf470e88ad1ccd 0x2a8439a89d906b6 0x22b607087230c1e) (w 0x283c0f6836913e9 0x23ec4188cb5048e 0x276415e8e1d0e86 0x1c8c3078aa10e6a)) (q (w 0x20ea456c8ad01c2 0x12c3e98279074a 0x22dc5ae83210c5e 0x9044148827168e) (w 0xc0c54e872b03da 0x283c71d89f5042e 0x11841b8845706ee 0x3843128671057a)))) (q (q (q (w 0x9e45ab404b93b2 0xc0c71f832107f2 0x2d745628b470e6a 0x20a445b862f104e) (w 0x38ea22bc62503da 0x37a454a47d38f62 0xe6c3e98a9d0d0a 0xd7c6ed83609c3b)) (q (w 0x387419083011bb7 0x22dc3178457141e 0xd6c1338829168e 0x183c55086250c72) (w 0x7b44568a990096 0xf8270ec0e113b2 0x2a7441086850ba6 0x1d1c54a87b10f7a))) (q (q (w 0x25fc038893705ea 0x85c5078365023a 0x38741238241041e 0x3841ad82bd03da) (w 0x36dc3078aa113b2 0x12c26784d509b2 0x283a70ec8ad1532 0x18ba733c2171ce2)) (q (w 0x23b454e4c17982e 0x1d1c3dd87b1152a 0x1cac70e4e6f9cce 0xd6c15e8e6f13ea) (w 0x183c55080e113b2 0xd6e4568a990096 0xf8270ec8ad1531 0x2a5441086850b9a))))) (q (q (q (q (w 0x135426787bb0f7a 0x1d1c54e8e6f89b2 0xaf44568a990982 0x3841ad860f1542) (w 0xd6e22b824081c3 0x12e070804b1c39 0x29f2070c5b314dd 0x14ac07048ad8cca)) (q (w 0x1d0c47c88db0dca 0xbbc61b82bd121e 0x1cd426784d909aa 0xbc454a8a9d0d52) (w 0x243e3078aa10096 0x1b9446c8b5308c5 0x243c3db88210a56 0x13541778c37057a))) (q (q (w 0x2a8435484cf09b2 0x12c1788a950c1e 0x19b454c4463953a 0x118e02584630f6f) (w 0x236c66286851159 0x155c38f490f91f2 0x30de187867f0d02 0xaf4390890f0e85)) (q (w 0x1edc5508a950e6a 0x12c178860f08c6 0x45c63088628097 0x17c17c82310a8e) (w 0x128c32586590ca6 0x163c6db8a6f1cda 0x99c33e82610b1a 0x19fc26c84d5099e)))) (q (q (q (w 0x133e32a8a8888c7 0x2a242318a990096 0x2e0c123404b8096 0x183e038824489b3) (w 0x1d9a3dbc03913e9 0x16cc54e890f8e96 0x25fc10787cc9c3b 0x19fc33e85ef0c96)) (q (w 0x124624886369ce3 0x2a6251fc0fb147d 0x39ce32b846388c6 0x118c739865105ed) (w 0x118e025826704c2 0x69621f81a512fd 0x2f5c56d8bf90691 0x2572328c8fb11e2))) (q (q (w 0xeb41d58a9d0b76 0x2d8c2c04e7393ea 0x2a54179893696c7 0x1f245668c969ceb) (w 0x6e449b82f3152a 0x289c33d868114de 0x2a2439787410096 0x2cc264bc77b08c6)) (q (w 0x138413c84f910f6 0x366c38487050ea2 0x1aa467c8cc50dca 0x1cbc15e8a410ce2) (w 0x2d7456284631512 0x12c51383ef15b6 0x2a8430087968ce3 0x1a042f687969cef)))))) (q (q (q (q (q (w 0xc3c1af4e798cfa 0xfbc73b897e9cf7 0x19f434083e307da 0x9dc13c862e9cef) (w 0x9e62528b3484ef 0x6a473ec5b512b9 0x19f43408bae9cff 0x3a062e083da975f)) (q (w 0x20f2741c11d06c9 0x10e2742c39d0752 0x1cac1ad4b0b9616 0x8821adc21703da) (w 0x2fba743c305060e 0x2f5c39a82171aca 0x35964788b5d11f6 0x220e24d87d71105))) (q (q (w 0xe0a2c4c58914bd 0x6dc21f4e89861e 0xf8c21281a49d17 0x6960258a27057a) (w 0x289c15e8e771d15 0x69450785890096 0x1d0c47d886f0f22 0x2a6453e872f0e46)) (q (w 0xbdc36b8c6f0cba 0x19f43408261046e 0x118c544804b04ce 0x1e3c30085889d1b) (w 0x694214867d0d02 0x23ec437826704d6 0x118c544872f0e86 0x27643328a7d0e46)))) (q (q (q (w 0x1a043c8804b1d1a 0x1d1c54c41a58cfa 0x3a344ec8251034a 0x16263918742834b) (w 0x19b4746c58f1531 0x1bb4130826705ee 0x20da0d2c04b034a 0x35c240fc1f7103e)) (q (w 0x13e4296889110ea 0x18b4373802909be 0x22dc5ae88db0c5e 0xaf447988f111f2) (w 0x1a142318a890c4a 0x1cbc3328a7d0e86 0x1c8405984631512 0x17d43cb4875953a))) (q (q (w 0xbec43a82f69d1f 0x1bb43ce8a99152a 0x12c13382610f46 0x313a17dc1a514de) (w 0x2ebc71e4875884a 0x6960d28a6f05f6 0x31ba627c2510e8d 0x313c748c2f70dae)) (q (w 0x98417d81a51532 0x3a420d2c04b04ce 0x19b4025826704c2 0x25fc7418a0e85f7) (w 0x313e1f183f507de 0x1e1c354866b1529 0xfbc2318a89057a 0x12c51381a51542))))) (q (q (q (q (w 0x171c2f78a6f036e 0x3a0e5bd804b144e 0x1d0c32e872314f9 0x2a2439a84931aca) (w 0x2a640d28aa108c6 0xbdc4ec8a2705f6 0x1614133804b04c2 0x1bd45ca4e919d06)) (q (w 0x171c32887430df6 0x3a0c4ec82171d22 0xfbc2318a890e6a 0xbec54c81a51542) (w 0x10fa5cac04b144e 0x2fd44328cb5026a 0x85c1a38857158a 0x29bc2d98a9c996b))) (q (q (w 0x1d0c2c787211d07 0x19c40d98e749d23 0x21bc46d8c79087e 0x3a4447d88f111f2) (w 0x2e5407d8cb513b2 0x118c5448735057a 0x2a640d28aa107de 0x2e560258a2705f6)) (q (w 0x27642e382170ca1 0x1bb437782f30c42 0x68c5378a95126e 0x10fc5c78671032a) (w 0x23e443788db18f2 0x1cd415e88fb11e2 0x2a841f784631512 0x289c17d8a99034a)))) (q (q (q (w 0x197c4ec41a38096 0x2fbc72f8217152a 0x10fc4328ac515b6 0x29f42e0895d0336) (w 0x1bec3908723153a 0x1cd415e81a30e86 0x2a841f784631512 0x289c17d8a99034a)) (q (w 0x2e544bf41a38096 0x6dc53741a38346 0xbdc37786ed18ee 0x10fc0ca826704c2) (w 0x21bc0258a27057a 0x67c4bf42f391f6 0x289c15e843f05e6 0xbce02588fb10de))) (q (q (w 0x25fc08e8e8906cd 0xbcc1f183f5189e 0x2a840258a2705f6 0xbce0d18a0f034a) (w 0x2a641878e73192d 0x2a840258a2705f6 0x10aa328c39b034a 0x19441b1835f023a)) (q (w 0x944627843f0872 0x23c44378adb05e6 0xaf4135826711f6 0x694550804b144e) (w 0x27d2025c1a3141e 0x1d0a179c725186e 0x118c54487350096 0x283c17981a51542))))))))) (q (q (q (q (q (q (q (q (w 0x12e17d8a990346 0xbec0d1c58d1531 0x380a025c04b14be 0x69611a823300c6) (w 0x692179c0631c9d 0x99c231804b0496 0x20f4469404b9c7a 0x10ae3568b308497)) (q (w 0x12e02582fb1531 0xbee5da88bf1979 0x7b47028b5f16ad 0x1a1451b83b7074a) (w 0x17d43c744638e52 0x1da2328c67d0d02 0x31c0fc465f8e96 0xc0c71f83230696))) (q (q (w 0x2eb444c8a3b043a 0x2f5c3a58729075a 0x244c564891b0fc2 0x18fa063c3ef159a) (w 0x22dc4618e050472 0x244c48a89d903f3 0x1c9c73786070cda 0x1aa434287350c4a)) (q (w 0x1e9455087bb152a 0x2d7445c8caa843b 0x189448089071212 0x11941f18acc8c0f) (w 0x22d449b81c715b6 0xe6c7028b9b12ba 0x27d451d81ed12ce 0x19b44ec80390c0e)))) (q (q (q (w 0x1cd434286a9043a 0x1eec5508a950e96 0x195454487470f4a 0x2a7439386290096) (w 0x19b44ec421d8982 0x8744118a6e8ce3 0x190c6d1834c843b 0x198453e46ed842e)) (q (w 0x33e210ec21d0ddf 0x245c51d86e30862 0x2d744628ac911aa 0x1d2c35486851182) (w 0x22fe1078c4e8863 0x1eda4aec5c70d6d 0x1e1a3dbca7d1486 0x4746278b630b8e))) (q (q (w 0xd6c17d8a0f041e 0xe44cf89f512fe 0x1cd42b58a7d036e 0x2a7450c8aa10d52) (w 0x289c33882d50f6e 0x2a243308c6f043a 0x290e2c58a5f0caa 0x2e3e34486871661)) (q (w 0x29ba328c7a30ca1 0x133a5caca4319b2 0x87451382d507c2 0x31bc53e86850ce2) (w 0x290c5378c9f153a 0x337a63ccb951542 0x19545448c978862 0x31bc10e8a270ae2))))) (q (q (q (q (w 0x23b2655cb951542 0x2a2439a8445117e 0x31e46558a5f0caa 0x31bc16a8c9f153a) (w 0x29bc338821d144e 0x29f45ca8aa11486 0x12cc2c1421d8cc2 0xc6406880d70ad2)) (q (w 0x9ac4c985570e3e 0x1e441b883770cfe 0x1a0410e87451542 0x1a1447e46718cfa) (w 0x214c37788bf83da 0x19c45d78a5f1c0e 0x276450787d3153a 0xdec1b8844313ea))) (q (q (w 0x2a843c883e306ee 0x19f4340821d0e8a 0xe41ed467198de 0x19b433085c113b2) (w 0x19c413582610b16 0x1d1433d8aa11626 0xdb41ed47d3843a 0x29bc32885bb0852)) (q (w 0x99c1308b130fa6 0x2a843c8867b04d6 0x19f4340821d0e8a 0x180452f43db8ce2) (w 0x99c1b984290b16 0x2a843c88de504d6 0x19f4340821d0e8a 0xdb450745bb8ce2)))) (q (q (q (w 0x2a742c587b68fa7 0x31bc2dd89d907b6 0x16ee3308671144e 0x27d44ec8a330ddd) (w 0x10a40cf836d06e6 0x16ec537865112fe 0x9ac13383db153a 0x8743a28aa10f22)) (q (w 0x289c637867d0d02 0x1cac19043db8ce2 0x76c71d442983da 0x118c3f98a9d1192) (w 0x283c18183db0e8a 0xdec4ec81ed06e2 0x8741bb89f50e56 0x76e3778c6f099e))) (q (q (w 0x9ac13083791d01 0x8743a28e3b03b6 0x2dd46f5895084d7 0x13c343836d13ea) (w 0x337c31f86e3141e 0x189439a86a90fe6 0x2d7446d86551512 0x1104432886710d6)) (q (w 0x38ec1cd83db036e 0x276416a821d0e8a 0x31bc0ed8a2704d6 0x31a070c6ef01c2) (w 0x2a2450789f50e6a 0x290432b837306f2 0x289c63783db043a 0x31e0708a9d03b6)))))) (q (q (q (q (q (w 0x27d2135cc851475 0x10c470687f30fa6 0x289c63783db043a 0x27640708a9d03b6) (w 0x31e32a8a89018e 0x1cd45668b4d0871 0x31e06386ee81c3 0x1ca431281ed03fd)) (q (w 0x7fe0638e8c83b7 0x1bc40ff854514dd 0x297c5ad897e843b 0xf6e07d810b0206) (w 0x29ba267c0df114d 0x79431b45bb8b1e 0x19c631188368ca3 0x18dc2b4803b040d))) (q (q (w 0x19fc33d82610aae 0x19ec33e821c840f 0xc82130ca950096 0x1acc3bf46ef860a) (w 0x1efc2dd46b38b9e 0x31c54c8a2704c2 0x30dc5074261952a 0x7a416382468f6f)) (q (w 0xeb4627843a8fa7 0x69461b89f50706 0x264e063842f04ce 0x156c18b81131809) (w 0xd1c24983da9467 0x283c10b83ef1aca 0x163452f8e7f1326 0x2a2447d886f17ae)))) (q (q (q (w 0x2a84329872d0e86 0x27640ff8a6f0f4e 0x1c841308a950cd6 0x19f410e80c71532) (w 0x7fe54a804b0cf6 0x2a6454a87b30b75 0x8740ff8a9d018e 0x2a54025867b0cfa)) (q (w 0x8761f48d9a83ff 0x81c5668333189d 0x388c5448b8d034a 0x1cb4133864f091a) (w 0x6962ab80c71532 0x69453e86851c39 0x23c456d88f31592 0x2a6439687210e86))) (q (q (w 0x399c12041a5818e 0x2b340f2833307c6 0x388c5448b8d040e 0x20c42ab864f091a) (w 0x1d0c4788adb11f6 0x2a644ec872d0e42 0x39c45074261818e 0x27d4251809f186e)) (q (w 0x1a1466288bf1512 0x23ec5eb826114fa 0x1d0c47c88db11e6 0x297c2d98a9d0e42) (w 0x7fc3968a6f0b1a 0x9860638a9913b2 0x81c199833508c9 0x123471183e3171a))))) (q (q (q (q (w 0x1a1436d8a7d0f02 0x31c54c872d0096 0x24dc0e5874b0aae 0x98470e89d905ae) (w 0x2b2456d81a5144e 0x1c843a188f311e2 0x163452f85b3153a 0x2a640ff872d14de)) (q (w 0x8543e841a5818e 0x163c0d24215906e 0x3a3a0d2c0c71532 0x51c1034261884a) (w 0x163452f848d0bda 0x81e0638a991366 0x383465a87b713e9 0xf8c5138a8905aa))) (q (q (w 0x1e5c3d5809f01f6 0x17b42ab858114fa 0x163452f8207175e 0x2a844ec867d0d02) (w 0x7fc2d98a9d034a 0x69653780c71532 0x692103c217068d 0x6960638a990b1e)) (q (w 0x68a199c6591511 0x47460a41a3818e 0x16ee1b58ab687b7 0x982139c2731661) (w 0x30aa130c67d0d02 0x30ac199467b8e96 0x1d2c3a188f115b6 0xf8c73c8aa10e5a)))) (q (q (q (w 0x3a0c3908a6f034a 0x297c0638a9903fe 0x2bd455d43338346 0x24da33ec7210e5a) (w 0x1cbc5ac84b7017e 0x2a240cf802d00f6 0x2c41ae835710c6 0x35b404f8a2712fe)) (q (w 0x312c1308cbf0afe 0x19f455085ed1cf2 0x1a0419985571b92 0x69402584d504ce) (w 0x7fc741872114de 0x68c52f80c71532 0x99e57a867a805b 0x3ec1a583010e3d))) (q (q (w 0x19fc340855716f6 0x13560638a990e66 0x23ec5508bd70bda 0x1ccc19987430cfa) (w 0x68c52f802d141e 0x2a645378e830e42 0x9d4370402d818e 0x163c01641a38dca)) (q (w 0x31ea016c0c71532 0x163c7414333836e 0x1d9a33fc0c71532 0x23cc56486818d16) (w 0x31c71e8a988db7 0x283c73b84d48dc3 0x1ede01685c7186e 0x11941cd8a3b1159))))))) (q (q (q (q (q (q (w 0xf8c200897f038a 0x19fc3a581ff0096 0x6941ba88f31592 0x289c61b8a0f09aa) (w 0x1d0c47d8bd70f6e 0x1c8401685c70e5a 0x29bc0638a990cfe 0x30dc370404b8dc2)) (q (w 0x23ec5eb84d4834b 0x69450787330e86 0x12c5508e7907c6 0x19fc390802d0b8e) (w 0x1b8453780c71532 0x19fc390876a805b 0x39f2025c0c71532 0x23cc564804b0772))) (q (q (w 0x1c84396874b0e86 0x29bc0638a990cfe 0x12a0d2c02d13ea 0x2b245a987430dfa) (w 0x2a64390886710d2 0x1eac51383ad018e 0x69455086e1175e 0xb44fa867f14de)) (q (w 0x7fe099860a8097 0x67c4bf8261141e 0x289c1d6804b0876 0x2ebc73c87ab07c6) (w 0xb44fa81a51542 0x2a6433f8a6f0dc2 0xfa441d402d818e 0x163c016404b87e6)))) (q (q (q (w 0x33e2016c0c71532 0x83c32140c798d6 0x986382863e834b 0x18fa26ac6a91856) (w 0x20ea14fc29f0546 0x1b9233fc83503d2 0x334227dc50709f6 0x2f244a045078bea)) (q (w 0x1ae2370c94b12ca 0x1e523dbcd7d0a06 0x91a431c4250f4e 0x1d3c3b448ad80e2) (w 0x25fe16a8244926f 0x264e0f683ab063d 0x26ce1d481f1063d 0x9b24ecc3a1126d))) (q (q (w 0xd8c204840f03be 0x36224fac02d06c2 0x1d4c69f4a0f803e 0x290613a8246944f) (w 0x7b418181e71595 0x104c4cb841c9487 0xb0c41b4997805a 0xe943774a5f8596)) (q (w 0xf9c1f888368ddf 0xd241c788e294df 0xe3e38487668693 0x287a02ec05d0469) (w 0x1b9a3d9c7b30f6a 0xdc23c4a7d89c6 0x215453e84c688f3 0x7840ef835e94fb))))) (q (q (q (q (w 0x1e7c3ce8a1e9513 0x79c1da831e8f3b 0x2a662098792952b 0x32a54ec2170c85) (w 0x33d2065c13b021a 0xb455f410d821e 0x9b6016826c821f 0x102a47fc02d11fd)) (q (w 0xb45d8440b805a 0xf1601683c49543 0x313255fc02d17bd 0xb46344acb805a) (w 0x2d660168c749627 0x2d124c4c02d1311 0xb420e4b45805a 0x49e0168126883b))) (q (q (w 0xf1a5adc02d19b5 0xb467843c7805a 0x2e560168cca971b 0x308a5d7c02d1971) (w 0xb45674bb1805a 0x3e016800e959f 0x3092284c02d0a11 0xb420a4bc9805a)) (q (w 0x560168014882b 0x34ea00cc02d0031 0xb457f4bdf805a 0x30160168de295ff) (w 0x12030c02d00c1 0xb46674005805a 0x308e0168dac982b 0x384a5e1c02d1785)))) (q (q (q (w 0xb45904c25805a 0x30de0168e109643 0x238a016c02d0ee5 0xc241a447738612) (w 0x1dce3a787728693 0x23a2625c7bf1311 0x4641b24c4d801e 0x31a616a86e6989f)) (q (w 0x23721dec7df0779 0x2282637c00f0032 0x30dc0078c758032 0x239263cc53d0a62) (w 0x31ee0078019002a 0x32163d587a914e1 0x3132655c3c9021d 0x43a626c019002a))) (q (q (w 0x32d6234846f05ce 0x32e600780191135 0x2c860878b2108d9 0x1dc2213c42704d9) (w 0x1c241904ccb875a 0x3c00a8c74999f 0xe741d4883a98eb 0x33461d989468753)) (q (w 0x2472667cccf0ed5 0x77419d4cdb8366 0x18943184cf183c2 0x34ee342863299eb) (w 0x108c20e83c51675 0xf041e78b209677 0x9b21e0c7ab196a 0x7244b84b218292)))))) (q (q (q (q (q (w 0x7144b741bf837e 0x108420d826c92e3 0x6400a801a996b 0x180c4104d3f801e) (w 0x5465c4d7d8bf6 0x31be00a8c6e9973 0x281a6c4c40904d9 0xf8c0c8497192e2)) (q (w 0x36262078d889b47 0x36b6089811911cd 0x2c8e65a8b2304d9 0x29326f1c38b0871) (w 0x6a6f2c1190226 0x27d45ca4e118226 0x30424fac30f17da 0x28ea608c339078e))) (q (q (w 0x17cc5014ae995d2 0x387636286f09c27 0x302a71dc0c31275 0x9c43714bdd97ba) (w 0xc2464d8d9a9817 0x1c243c04c9b8ea6 0xc440fd826c9c7b 0x390a727c339067e)) (q (w 0x86c31f4e439a2a 0x1a2c11d4e5f8d5a 0x399e20c8cb68477 0x39be37384fd0dc5) (w 0x94612982510185 0x39c62f385f11405 0x32f26f1c3f31bc5 0x7947024e739bfa)))) (q (q (q (w 0x39de62a847c9ceb 0x39e608981191141 0x143c501875d1875 0x17d40e2862109d6) (w 0x1cfc505450f8832 0x7241e04c3b8e76 0x39f605580c28783 0x87a73fc3f51a99)) (q (w 0x87e1f483f3059e 0x290a740cb5d0aa9 0x19845044a4383d6 0x22d44188e809d07) (w 0x18940f6862f117a 0x1a740874e818606 0xd2656283488d3b 0x1d5c3c885190509))) (q (q (w 0xd7c3f18dda850b 0x273654a89cc8fc7 0x3a261bb837113c5 0x25aa746c2b30da1) (w 0x199c4fb4e8f838a 0x2d7456d84d49d23 0x57c0438c9c9d27 0x1bdc660834c993b)) (q (w 0x29546c44cc18df6 0x7060e08c0494ab 0x1c7a172c2e51851 0x2d345fc4c2986a6) (w 0x1ba63748c249d2b 0x1ba2612cadb0efd 0x107c21346e98d32 0x109e5608e04883f))))) (q (q (q (q (w 0x31405e82ab05ed 0x2f9c4288baa8557 0x353217bc3eb0422 0x345a1f5ce3f1726) (w 0xb141d448518e06 0x10ae355842a9583 0x2dd274bc1e70641 0x3a545e04e998352)) (q (w 0x319e39b8c669d2b 0x2d425ccc73f1731 0x1c844874e9b8e5a 0x43639f810c921f) (w 0x399256cc73915b1 0x1ca470f4e658e4a 0x3a7639087429c3f 0x1112467c72b119d))) (q (q (w 0x1cd456644458e6a 0x38fe39e8e3e959b 0x303254ec73d1539 0x1cd43594c0d8e52) (w 0x32e2a980ca8d67 0x2e1269dc7271a75 0x1ca46654b858e52 0x397e39e8e5e9997)) (q (w 0x1ba2727cde71c9d 0x33c455046e98dd6 0x2a8639c8d688dd7 0x8ea59dc36b1675) (w 0x19cc5c7423b8ce6 0x143e3d5850e971f 0x33026b4c7351d25 0x19d42154cc18e7a)))) (q (q (q (w 0x2e566788b948857 0x135214cc21b0531 0x33c460844d58e6a 0x326e1fc8c9a9823) (w 0xfaa2aac1ed0aa9 0x11cc53e43eb8e72 0x1bb639e86ec94fb 0xa6222bc72b08ad)) (q (w 0x1cac74042998e7a 0x326e39c8c9a9d03 0x2f6253ecc5314f9 0x35343d6891b0e1a) (w 0x20c415a47ad8d52 0x2f663308a84856b 0x3a4e5ae8bf50aa9 0x23041a385750c81))) (q (q (w 0xd9a2bac73b10a6 0x17a47094e9f8e2e 0x32d46548b228bd3 0x92e12586ba9647) (w 0xc920a5c14b0319 0x17c45fb418d83d6 0x2fde74a843a8d77 0x2f3e10b8bcf0fe5)) (q (w 0x2292654c6a70f35 0x644ba4e138232 0xc7c0fa80029d2b 0x2442750c72b1366) (w 0x16d44b04911968e 0x3a962d98a729d47 0x27e2753c5c112a9 0x162c7524ea98caa)))))))) (q (q (q (q (q (q (q (w 0x16ac2de8cb89d57 0x3abe1b887469d5b 0x3ac60f081df06c5 0x12c21d8ac1087d) (w 0x3ace05581909583 0x9642034eb58be6 0xaa6154826c880f 0x29ca6eac7591ba9)) (q (w 0xb3c0254eb78b16 0xfcc2198ea09d73 0xe7c1d7883a9d77 0x10ec75c8440873f) (w 0xebc12b83a8875f 0x3b447442579582 0x2f5c48d8782875f 0x3ae62c589ec9583))) (q (q (w 0x2cc26bbc72b1aed 0x6fc4a64ebd89ba 0x3afe2c68960837f 0x2ff275cc5b31d71) (w 0x13343024bfd8216 0x16f462646058992 0x2eaa761c5ab1d83 0x2492762c3ff0422)) (q (w 0x36ba763c2d505b2 0x2c2c2144daf907a 0x3b265ae8b569617 0x1552467c0e9119d) (w 0x2fd44628d7701d2 0xc0c4298857168e 0xbc41ba846681d3 0x96c12f842c9d97)))) (q (q (q (w 0xf44087802c9d9b 0x136c2ac871e805b 0x35da1e8c1e103c6 0x22f441887e1141e) (w 0x1cac0f68e811c0a 0xb722acc2170606 0x2c742144297852e 0xc7a507c3030ab2)) (q (w 0x301470e4b1d9c5e 0x20821e1c3c316b6 0x3862740c5ab0b7a 0x3947324ecf882e) (w 0xf341ba83369ccb 0x2efa768c1dd03c2 0x3b3a5dfc13f0276 0x12b43254ecf8d9a))) (q (q (w 0x343a116c6cb045a 0x33407c44ad8d4e 0x2c265848e068d97 0x2f3a687c6d50de1) (w 0x22dc73a4e078802 0x3b4e2f886209ceb 0x13ca76ac6831c09 0x8e46c74ed78156)) (q (w 0x208211cc7231c0a 0x36b41b34ed98912 0x3b6e1f183ef140e 0x22dc66286a90471) (w 0x236c4788b5d11e6 0x319c41a4edd91f2 0x3b86055818e9dbf 0x35a2117c22f06bd))))) (q (q (q (q (w 0x379c4c74ee3842e 0x3b960d489549bcf 0x3b9e355849515e5 0x32e2481c9030dc5) (w 0x18da2a0c5410a6a 0x1aa46334ee98e32 0x39f629a8e7c9dd7 0x15de38585770c79)) (q (w 0xf3452a87b51d95 0x384e0898e1294ab 0x2722776c00f08fd 0x2d041cf4e8f9d1e) (w 0x337c2b88d4c873f 0x3a777cb5d15b6 0x291a778c5330a7e 0xb5c4564a4788ea))) (q (q (w 0x147428c818e915b 0x54410783e30c96 0xc4c188834d0696 0x12fa38dc3010e36) (w 0xdac73d4ef38a6a 0x8142484e7b844e 0x2a442ac8a848923 0x27841f789c69deb)) (q (w 0x1d4c1fc87829def 0x3be607b8cb08ea7 0x29b477dc5ed013d 0x195454b4efd8b1e) (w 0x2a7c52e8a871dfa 0x3bfe33080389dfb 0xb5439581ed084d 0x199c3308a9314f6)))) (q (q (q (w 0x28944eb8eff13e6 0x163c54b89210cda 0x2a7c50686750ce6 0x23d43a14efd9dfa) (w 0x186247806091eb 0x10f4195849d1126 0x17b46b6855716f6 0x29744d88efd14da)) (q (w 0x1a82195ca9f141a 0x13fc31a828b0dd2 0x18d65d78bf11bc2 0x5400780191125) (w 0x1ba652985808d43 0xb54529c66d13ad 0x1e1254fca9318a6 0xd945b183e30b8e))) (q (q (w 0x297424e8e4696c7 0x37861b88822975f 0x224c2ab89b100c1 0x155c5bd8e471b8a) (w 0x2ebc5068a5d1ada 0x17942d886a080c3 0x18652e80610bd6 0x294a350c58f152d)) (q (w 0x1a8653686a11dfe 0x26c6030858f14d9 0x2bcc33c86731021 0x19d42608a9b1023) (w 0x19d44084a538e6a 0x2a7a408c72b0e6a 0x347c5498cdf1652 0x294c51288111536)))))) (q (q (q (q (q (w 0x124c3308a7b0e56 0x19da408c4a3150e 0x1cac0f68af316be 0x198453d46778cea) (w 0x20441b989d70cee 0x128c54387350926 0x171c5228d788cef 0x19dc33c86730afe)) (q (w 0x36d233cc5570e52 0x3c2b488118a1a 0x224c2de848f0b56 0x2a6c2ab8dc90afe) (w 0x19de33b8c430cf2 0x19dc39a8655150d 0x1a844f989b1152e 0x283452e832b00c2))) (q (q (w 0x20f442a861280c3 0x19de2e886128657 0x222108c2110429 0x1a14371421589ce) (w 0xffc10d8e728cf3 0x21243b746a18e72 0x289639c8e409363 0x2d6409383bf1809)) (q (w 0x78c38f4127994a 0x67c48f4a4583c2 0x179c54c491f8366 0x29ee45b8d7294a7) (w 0x299a323c6470c4d 0x194c63d4a9f8e5a 0x17bc0904b299bfe 0x2ebe587857f16b3)))) (q (q (q (w 0xe3a63dc0090241 0x1bd43b8438f8df6 0x45c23d476d8eda 0xee47324ca5823e) (w 0xec41d085d49af3 0x314e6298a929b6b 0x2452720c1cb0185 0x1aa41f0891303f2)) (q (w 0x1a1439386250cf6 0xf861db8e9683f3 0x15fa0a6c14d07bd 0x9aa732c47d08fe) (w 0x2d82135c3ef0e96 0xeac1524b618a4e 0xa961d682a49ce7 0x8ea74bc3151809))) (q (q (w 0x38277ec74f0e9a 0x2b2c23440e185aa 0x3340914eff8392 0x3c0e3dd8eae9e03) (w 0x2c22782c1b3180d 0x2afc7274b098606 0x17dc6264e4f86ea 0xeb421c4f078bfa)) (q (w 0x1d5c2ab8a449e13 0x1cb457a87809e17 0x1782786c7210e96 0x17b472345e19146) (w 0xf463ae83d09147 0x2ee2787c62b0ed9 0x4c0068017093a 0x3c4625c85829773))))) (q (q (q (q (w 0x3c4e2fc85ff09b5 0x26a278ac84912cd 0xf346f349a98cc2 0x3d41ef4f17931e) (w 0x28da6f3cde70676 0x13341e84f198772 0xfe46cd43d189a6 0x19b401c889a9e37)) (q (w 0x16fc27880f90c6e 0x16743b08d2309b6 0x23442ab8569148a 0x4c00680170b16) (w 0x78e13481e303ba 0x78c278c58f1499 0x78e009800d002e 0x124c6b98b5f19bd))) (q (q (w 0x168404f857f11ca 0x3400b89c30ec2 0x1c9c2ab82690026 0x136a2cec9bf0d0a) (w 0x29142ce8d2307a2 0x12242468557113a 0x78c241858b11a2 0x78e009800d002e)) (q (w 0xb541e8c6a9133d 0x195444f889b11ca 0x25d409082890cda 0x270c2c1857f1e26) (w 0x16f42ab8f0b1772 0x3400b858b11a2 0x5c27881e30026 0x18f20f1c013001a)))) (q (q (q (w 0x2b32276c63f09da 0x3c5a2cec9c307c6 0x90a4e1c31b06ee 0x3a4c4254a459706) (w 0x25125afc303108a 0xc0c19280e50b82 0x1cac0f68b5f1773 0x2394336889b1352)) (q (w 0x5c4e188e90caa 0x29124e1c013001a 0x26fc4e18bb900de 0x19544728463042e) (w 0x23a446e81ed0e56 0x3444d837706e2 0x270e33680170026 0x322c5448adb0b39))) (q (q (w 0x15640ed88dd116a 0x19b444d81df03c2 0x239464f89bf0d0a 0x78c4d289c30caa) (w 0x1676009800d002e 0x26942ce8cf7131d 0x16d407c459d83c6 0x5c2ce889c9387)) (q (w 0x16763308013001a 0xfaa522c1c518ed 0x17ac72343eb8802 0x78412e8de68bd7) (w 0x7764c7826903ba 0x6c1d981a90a21 0xde444d82d50b6a 0x227c0f189a503ba))))))) (q (q (q (q (q (w 0x4c00680170b3a 0xc6c4df87270d0a 0x1d2c57486e28037 0x262a0eec6850d52) (w 0x167444f8e0d0cda 0x23a400b8013001a 0x3400b89bf0036 0x3ec09b401b8026)) (q (w 0x16cc00d89a883c3 0x293200dc1e3134a 0x3400d825d8b1a 0x2eba00dc013002e) (w 0x98c26d42698946 0x2694288c5b10b4a 0x6c468855703c6 0x6e00680170026))) (q (q (w 0x78e16c81b30881 0xa6616582990779 0xef62d885a509b5 0xd9a26dc5570a21) (w 0x2c8a288c11d0822 0x192c472459d823a 0x3c324d4c20f113f 0x6c7324ae98d52)) (q (w 0x17bc0cf89749647 0x6dc4104baf9646 0x132c26884d7175e 0x11f44514baf8036) (w 0x134471988a38036 0x2ee600d84d70996 0xd5463bc6010241 0x1e643a3857f0b06)))) (q (q (q (w 0x120438f8bb91406 0x132c268847d09ae 0x379e3ab801b08fe 0x3a4e18183ad1a85) (w 0x15a406d8bff1781 0xeb421d88671592 0xc3c7044f0b8e52 0x23a40908e0982ba)) (q (w 0x15fc2c186011e16 0x2ebc23f847d08f6 0x2ee45018de71142 0x6c26584d709a2) (w 0x25d43008e649773 0x2ee65dc801b07da 0x2ee446e8e0909e1 0x228c410847f08fa))) (q (q (w 0x6c26b84cb09a2 0x38343308b969773 0x163c501866d1136 0x132c26888a31042) (w 0x2ee4474801b09ae 0x1c7c1aa81209773 0x160c50186011432 0x22843ab858f0afe)) (q (w 0x120445188211772 0x132c268847d09ae 0x3992090c01b08fe 0x135c30688a38c12) (w 0x2ee6090801b09a2 0x1e1c35386a9113d 0x19b41ac889b05aa 0xfd45d78481193e))))) (q (q (w 0x160c09088a512ea 0x11f423f857f0b8e 0x1954472489f8036 0x382616a86931bcf) (w 0x3824785c66d1135 0x2ee4410889f1142 0x134426b897507ea 0x22945d7801b0996)) (q (w 0x11fc23e8c470242 0x1a9c4d4489f8036 0x12043c389911a9a 0x219456d801b08fa) (w 0x39924c8c3ef087e 0xb544c889a98b8e 0x4844528baf0036 0x227e785889f11ba)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,77077913200372033191690400),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1335409),(21,130868728892618215167950853),(22,9408979020801700765858),(28,1026920227353051177),(34,10846928735012546469897),(37,14905541226988472623148),(38,9298163434072474353694),(40,9261292448533922095272),(46,1035923583082487951),(48,7181353014),(73,38388006981236198748946464),(78,389300641935207681905832873525591345864708),(79,15503966423),(81,846777897163571333),(90,106389051217802972182487055),(91,8412562077158187901096),(99,7748766872050815147557787460485182),(100,38388006981236198614687776),(101,129660504112334830194294803),(103,8191075032088595030158),(104,837771247731761301),(105,14429511775),(112,314474553079777614144354091049),(116,93997782959210404992327709),(134,1396163717401862163),(135,1148524020670759074),(144,77076953757983526729162817),(146,117659959279767),(147,5192893613642961807120188782674079),(152,14093426709),(160,14094540948),(163,122060220571810),(165,67103463518288104782012566),(166,623979815212817127169307402387),(169,102265185853586),(171,9445881521099398168751),(174,140754199961781),(179,7261894955399552817959096874819616),(198,93091567993669817861308421),(209,1657386792661942317),(210,13208620922792378687558),(215,12986944728737794727953),(223,8301899612812734611484),(224,633901773564567400001813487778),(232,13023973324872827199510),(233,13245334269153927553118),(234,11400619292548458135574),(235,1945623766689022012),(236,14429618309),(237,107599010140683813456879657),(238,38388006967746293205008432),(240,1261090910939283464),(241,1441214007528095761),(251,10773132750418941878276),(252,314474553264290111771061764137),(255,544968543952085025),(259,11437445230550092947478),(260,1026919682631073957),(261,1026915284316102788),(262,1026919682362613892),(264,2150098843603716459575852614696964),(266,9887945740058032709636),(270,14093884494345342033979),(271,21103786607833687818708173732050165766),(272,2150190453584585897409895756611588),(278,1040455772629491847),(279,8523251547150365376647),(280,819750800968704134),(281,1035927981531660455),(282,1035923583082487942),(284,7261984087989334016012984156299305),(285,309519165997544756919495245870),(292,2941237),(293,311994441502579288907440308268),(296,7674678793513708167310),(299,1000352270494138392211066626080),(300,1806001728584532012),(302,1116972980930379863),(304,13208422764408774385702),(305,123709488251087),(307,314474553374993101359086887006),(308,69823768085967384958091398),(309,314474553079768606944965091376),(310,102266259734690),(313,2150158270771006118243477641109550),(315,13134604253569890099245),(316,968383333439651989),(318,130870204740245898366582796),(322,1153061709319626942),(324,139104932602039),(331,277330607695589446404731625488),(332,32704555904609969249849385728529792567512152743964),(333,86441664311034065799340054),(334,136354877857879),(335,13208400238163494690863),(338,4686035998006323879967),(340,860289795288826018),(341,4868293345967529398097962876371080),(346,1950150451093905444),(352,9372080983420290474079),(358,1441187618913361937),(366,277330607695589446404865884176),(370,72845455265533977341075592),(377,118211594215559),(379,292188005152288925255614193705),(381,292187098531873319065309487142),(382,1080969475564830864),(383,1144037465621446814),(396,837769598330101906),(399,1387141674136010772),(404,1724940787072729168),(405,479136350120297425260912114396912823926816),(406,131955221045360),(408,11437535333329435811878),(409,11806479210458210877493),(418,1144034165945630846),(419,1396149973036613654),(420,1022574140041488761575365337126),(423,9187442420738211446838),(429,38387195256937462955900969),(452,77380661420845722727334094),(453,14093884496544902029359),(455,208915598770227),(459,981889732597473426),(463,262463238002875734110222065670),(468,14905446628856040955950),(471,6641535013599545688116),(478,15101182115),(480,77077322904561673680732317),(481,5192923329041194462796328870584482),(482,851279847053607069),(483,1139514621721690274),(488,38387564200849226951163935),(493,123709488029855),(494,1135012671898681500),(496,93091900318791571029205033),(501,314470925933343350887830331423),(515,311992928758686608703401328670),(517,869299742987010207),(522,869296994543485073),(526,1148522920622260386),(527,1148522919883980959),(531,287236245327382478658266857508),(532,11363649245956354228265),(533,279808000370424893023302664236),(536,108505778346419773397311553),(542,1148541614467727558),(546,38388006967746293205024816),(555,89767428043307229095829545),(561,37783101291044110716018729),(568,80273342496835),(570,1612358493171146819),(571,1491011),(572,98967322140813),(573,887298196832829572),(574,896305396087570564),(575,950348591616016516),(576,124804368744580),(579,178125984538628),(581,963857187447693335),(584,1062975421308903557),(587,115461233888888550155075646),(589,1468220762757849094),(597,999917328669073543),(598,1148557006153957487),(600,1035950524204638342),(608,139104932602040),(609,15237582613718174720022),(611,15053020595190753755202),(613,923326993851793540),(615,3456759802610970293228846919682433648594952196),(616,932334193106534532),(618,115465624213973144219402278),(619,986377388634980484),(620,1391638675888308232),(621,15101255843),(628,15495751454661412421644),(630,886463599936557923091402637390),(631,77380661434356521609445582),(632,1116972980930379873),(633,7674566192526900969608),(636,13208400238163494838351),(637,1657386791655301168),(639,1148557009912176828),(643,1148557008301383839),(644,633883637721715641268445642897),(647,9408956494007470645368),(648,7932969247040450379935),(663,1896106156053831718),(672,981899629007347752),(673,127008492970199),(682,7261835529744121302002566739337220),(684,3984960646211910934569),(698,125732085710601214736392230),(699,108203214782563296826024019),(708,206716307161189),(715,15827855906080488570906),(718,4503227301542266204636248473313425),(721,139654890217658),(733,855784546662424726),(741,37783101282035263066349621),(746,2576128491667288936085707345477676),(752,2150173131189928875084353894891550),(753,136352327540800),(756,9150598493085333971064),(757,123709488226502),(770,1008928926440464542),(771,7727890247903576009709022910128169),(773,544968543952085012),(775,1333091880732508177),(785,1787965339640979460),(787,15436906723),(794,633902378470289132129839653026),(802,1135039063399170237),(803,15302680775),(804,131957435981998),(808,1062975421309026341),(815,14020097521899197530172),(824,262463237744594295481530769412),(827,12986944721041146249247),(828,13577366650333441073200),(829,14093884498193834369118),(830,572025880273731646),(831,17614319690372888063741565640026431525),(832,14020088513050675388493),(841,314474553079777614144353992736),(843,886432171444096445264750764070),(846,9408979014204631015586),(847,1135039063399366860),(848,38387896273771052065546287),(849,1004416529646256264),(850,1135037413527748780),(857,14093884496543895789647),(859,34156139337734041719144480),(860,13503584177088541343790),(861,1153061707440578720),(869,810733704968315012),(871,1144046262788341934),(872,1080995317645164718),(873,118211594543263),(874,1144045712428351662),(877,13909408048608418078797),(880,440756830163169145189180882972),(884,8191322747112879743126),(885,6789226077373397647508),(886,7261870225919165879793417120530473),(887,11363757363134139375652),(892,1387154319325175837),(904,128150638416193211930918962),(909,28319170256117296072983805770198671697196708454422),(937,14093884494344268242999),(938,32039854985043497856811012),(944,1144052860663316666),(946,169882667630708),(950,208915598770236),(953,1022576255735541137062188507191),(958,37783101282017120587423776),(962,1720444884026638398),(963,38387453479834795660148768),(973,13208364209366676987945),(974,1157565308946088000),(976,1855518784765689888),(982,314472437459593304486216917030),(983,309521584181342465947833983005),(985,1157564208629153856),(987,60819442221795472521890746632105213990),(992,122060219670551),(994,1144037465621381278),(997,1751936540138848260),(998,1396185707164516383),(999,1022563257273840241868556894227),(1000,1787965337157812228),(1001,10920927390935567114248),(1002,1823994134176776196),(1003,1842008532686258180),(1004,99516138307731),(1005,15385147571202888736788),(1006,3514653),(1007,1751958533056086060),(1008,3547445),(1009,5192866369290580309388714533339304),(1010,1769972931565568044),(1011,19948751844240868136501252),(1012,3252489),(1014,3318029),(1015,3350797),(1017,108203546837467422882455593),(1018,3318031),(1019,9187325326054764413096),(1020,3481873),(1021,126034501461787381667758092),(1022,14352044320389790793794),(1025,3449113),(1027,3514649),(1028,3547417),(1029,1724914395572043808),(1030,3318043),(1031,3416349),(1032,8228180210862131421317),(1033,3547421),(1034,3383583),(1035,14093884494344469831742),(1036,3514655),(1037,3547423),(1039,262460819671553603842240454660),(1040,1008926177124515936),(1041,136904298733752),(1042,3252519),(1045,3449129),(1046,138554573168781),(1048,3547433),(1049,14499618272979467206722),(1050,14942340130748496445506),(1051,1783483730447679532),(1052,74960485212607560323203220),(1053,1819512527466643500),(1054,1842030525603495980),(1055,126035018231867610875183154),(1056,127243944051482240049889330),(1059,72845455256526777146785932),(1060,3121461),(1063,14056905428455328612372),(1064,15385120549605124513812),(1066,123314603042287727034376258),(1069,314474553079777626238512054303),(1070,1148554258851012728),(1073,77077913403056559163367583),(1079,3547457),(1080,3252549),(1082,9445881521098324369567),(1083,3252551),(1084,3318085),(1085,11437445232199360462895),(1087,3252569),(1088,3318087),(1089,25994783133581884581265412),(1090,980486596373007170792585642030),(1091,11474446839726003904543),(1092,14610298737421724516418),(1093,14429888645),(1094,3318105),(1095,1121500773102297223),(1097,80273342496875),(1098,2810177),(1099,14093884489946423025695),(1100,114852565098911132782436397),(1101,756685010740740136),(1102,1026900988382969956),(1103,75263565028561582967103553),(1104,1134987379439861884),(1105,42207532665729141430889152901534498948),(1106,1143994578694602878),(1107,421967749342159459622661963987299036446724),(1110,1333127614860394513),(1111,3514721),(1112,1080944183911415920),(1115,3416421),(1116,3449189),(1117,3481957),(1119,15385147569556372758569),(1121,3449191),(1122,3481959),(1125,1711436585663037531),(1127,11363649242107862032389),(1128,963850593599782998),(1133,3481969),(1134,819735405523927094),(1137,124826092412252981700476978),(1138,1035908187637710950),(1139,1008886589873487968),(1140,810728206269186100),(1141,657604719426961424),(1142,38388006967746293204910118),(1143,38388006967746293205008422),(1146,209465086230644),(1147,279804976653788186214161260582),(1150,1878069771338817572),(1151,4422080338314117699579800034803847),(1153,911200947159412255368883830832),(1154,7748667831708851914846762539794462),(1159,1711437685778751596),(1160,15385071001762416369684),(1164,1711436586065731685),(1167,86871082803233),(1168,140204444229815),(1169,77078282130749907755303060),(1173,13577312605486631624745),(1174,36574359997397222918848544),(1179,14020088509751603200059),(1185,101167217836179),(1191,17114521807),(1192,15385039458423552778281),(1198,67401783894118326287597600),(1203,1711437685778194461),(1208,7121262956101197283358),(1209,122060489285782),(1210,711649014467035166),(1215,10920981434130827100168),(1220,77380144655275140729553056),(1222,14021128846212858257453),(1225,93091014645392451370721300),(1226,37783433390982034291671069),(1227,1148522920622260288),(1228,1134992872366907445),(1229,15369142419),(1230,1441221704109490207),(1231,4685968444011913281567),(1233,36574359767707044047749149),(1235,36574285980734597969993757),(1236,7932829615108083712095),(1237,114861087508179586625601596),(1238,1711437685778686053),(1239,14021128846212858519629),(1240,11400650854583919018044),(1241,11363649248705133256724),(1242,5152348602384162128301071193669767),(1244,4612208498110932295712),(1246,1116968032187777040),(1248,9150242661430939549736),(1249,1013408882205278340),(1254,419247152002633912475140212972383449022470),(1260,14020088509751603241019),(1268,68915560935102388437680265),(1274,76773578771606326192816276),(1280,13208620922791908884550),(1281,1117012568181407864),(1287,6247616059698610531864942471454761),(1292,140204713124024),(1293,10957888456720655335460),(1298,1396185707164639263),(1299,14093884494344268242975),(1305,100615985537171),(1307,4612194980714644938793),(1309,14020088513050473963580),(1310,140202833797270),(1311,15975560476251551883314),(1312,10920963408737201324040),(1313,421971238626495623837783361260723659489286),(1314,9445746393866908999839),(1315,1612420616517640259),(1316,38388006967745192753815583),(1318,1116972980930379896),(1320,118210788761747),(1321,77380661420837475651690679),(1322,76473450290564168848580770),(1327,14610330271413866733609),(1335,14610298723676822274079),(1341,15385107034411081965636),(1342,1010270297401675909507230244912),(1348,104465954168995),(1354,11363433064927097757716),(1356,9445881521098123124919),(1358,13208364209364596613161),(1359,1144031961217425494),(1360,4686022490505305563183),(1367,11806208974138932191261),(1368,38387564200851427920691238),(1369,120410953367750),(1370,828761848849604741),(1371,855785096552554646),(1372,6936804533563372576901),(1373,14093884498194169839678),(1374,14093884498192558907423),(1375,869298644079460514),(1376,11474446838078146068542),(1377,1148536116574019782),(1378,3383607),(1379,14093884498192760234015),(1380,3416445),(1381,869298643609600157),(1382,14093884498193834369086),(1383,77075810226508334890238102),(1384,1153061708313116883),(1385,11437535333329435811862),(1386,945879886451055134943434170390),(1387,11437512784544503603222),(1388,11437553318590417379350),(1389,3383679),(1390,3137917),(1391,38388006981248293578178591),(1392,123709488226454),(1393,14094073989),(1394,14094344325),(1395,16845807749),(1396,4686036011203685048382),(1397,37783433390990833404969040),(1398,11363716799950764785693),(1399,1157562001754161216),(1400,9297884160865784561694),(1401,13208400242012121243718),(1402,210564597858420),(1403,9150310206077084893214),(1404,3121473),(1405,1157562001888608320),(1406,1148548761762881695),(1407,6789217068525882196125),(1408,1144019871287582878),(1409,7674638256168252850309),(1410,6641503475754548494366),(1411,9445881521097653362847),(1412,35062058781549237465686036),(1413,250083535267882063511752671273),(1414,160950945671151468505186172948),(1415,127008023134358),(1416,1013428127752511638),(1417,633883637574137181230851162269),(1418,122060220391559),(1419,140202162249863),(1420,14093884496543291547703),(1421,11437512780696078565398),(1422,1607818055877165076),(1423,11474167580812160262173),(1424,6420241645857945133211),(1425,8191322722920268071025),(1426,11363739315200122454036),(1427,13134545706772720951337),(1428,981897982155554918),(1429,981897982156210240),(1430,9150553421901131186296),(1431,38385793097219529056239648),(1432,262470492037476332793191841836),(1433,103366442524819),(1434,896315842521899142),(1435,77380144655278989490192553),(1436,968383332164452484),(1437,631407152995754114171500994708),(1438,36574359997397223053164576),(1439,855785096552300691),(1440,1823994134915096582),(1441,139654620700759),(1442,105015844151461),(1443,3416373),(1444,118211594076295),(1445,1333122117302255623),(1446,3137857),(1447,38388006850631808615448607),(1448,14093884498194169970782),(1449,3449209),(1450,8855473082259450224692),(1451,886396201694690895436865437737),(1452,68010305569553751114662022),(1453,1139516821281816738),(1454,3383655),(1455,93393320049403090404974596),(1456,13577312605488041173069),(1457,945851176566060885467527635054),(1458,140202431144134),(1459,30528992813381748808515604),(1460,255035295425001063863829135382),(1461,5071218963364539035397663084396678),(1462,563017027187785757),(1463,4686036011204020699196),(1464,1391681012522451004),(1465,37783433390961692521037844),(1466,279804976653788186213557207060),(1467,1711437685778710588),(1468,124259512500402),(1469,14899929238),(1470,1396151622304055327),(1471,11437512783995016241190),(1472,8191322758107861598354),(1473,2531625),(1474,14020088513050138124341),(1475,886458764233279464572287639590),(1476,9371954918370355814558),(1477,1391682112235405372),(1478,77380661294708645384437919),(1479,279807395833728110513388732462),(1480,1153061709319880926),(1481,3137847),(1482,76773873924016205959708820),(1483,1026940575633997924),(1484,1396163716931960851),(1485,4169450602747180384273),(1486,1878069772278464572),(1487,117659958976631),(1488,11363716799950899028004),(1489,15385147574505182167100),(1490,13134635787014290317348),(1491,1121496924677243028),(1492,11806488200064608370720),(1493,11437512784544503603238),(1494,11437553318590417379366),(1496,633883637795502616463772221585),(1497,14094442945647475408958),(1498,10920927384338698674214),(1499,9334881264245931221125),(1501,8855464076159572877366),(1502,136353804632183),(1503,2150128559605231266784510059003908),(1504,287221736446443471758726266900),(1505,633902377326298265033976938658),(1506,309521886338974364513270726688),(1507,37783433354935644281241632),(1508,633902376256405123706014400657),(1509,9445881507353287975057),(1510,810733703222796349),(1511,314470925933374879933646839830),(1512,108313439436965),(1513,14020088513050675093573),(1514,846777897297813668),(1515,3547447),(1516,139654687866980),(1517,7708197100478817968404084289929252),(1518,940942028867043209033701695556),(1519,65893984233300869403254917),(1520,138003139313814),(1521,1148548759614873695),(1522,37783211994027653708873764),(1523,89464680070542517336350758),(1524,2924841),(1525,1121499673590669445),(1526,828761849185280148),(1527,11437553318590417354790),(1528,1121499673590669476),(1529,1121500773102297238),(1530,3481897),(1531,2576153250165031468994611160285204),(1532,1720444882952634419),(1533,1153061709319880894),(1534,100066162040855),(1535,1711436585662644275),(1536,1927609364018274324),(1537,137454121574547),(1538,1085473625552068770),(1539,11806208974137992675345),(1540,138553766912117),(1541,13577312605488510509093),(1542,14020088513050473570349),(1543,7084252354570109820981),(1544,475426708082689692630238068884),(1545,19647332212727234408218646),(1546,9408924972108614082722),(1547,287234733838021500808156463140),(1548,14430011540),(1549,1441220604597764125),(1550,14093884498192089227295),(1551,9150553435095270719608),(1552,38388006981262589779812432),(1553,8043748802220791185540),(1554,15237582629114894729310),(1555,631419243840446821342454792354),(1556,9224389965832101765303),(1557,14093884496544566927454),(1558,2150128559605231334346751075393563),(1559,314474553264290115618882584624),(1560,614087781132905173920030982280),(1561,3137895),(1562,117658348609669),(1563,123709689569415),(1564,5192891141994123632034088530215056),(1565,126456051982423),(1566,13171538285660035973180),(1567,1013428127752904902),(1568,122060220211335),(1569,118210789040275),(1570,14430027926),(1571,968389381894627487),(1572,13208332683068297371689),(1573,72846082535909922618753184),(1574,981897982156111924),(1575,7010591510957521100935),(1576,11806425149670160670752),(1577,202326246514736),(1578,896317493198864519),(1579,7674638256169058181253),(1580,314470321470415540720478142508),(1581,292188005484523999757662027814),(1582,569516195697485668369336287366),(1583,172884213875445638383925584918761343156265),(1584,114362498031749),(1585,118211594469399),(1586,2576138397605860767789380566040598),(1587,1720444884026613847),(1588,13577312604387119996969),(1589,13208422764408774385734),(1590,37783433323428588294578205),(1591,981897982156128310),(1592,85837090770293658451419156),(1593,1153045213557817503),(1594,1135026966690889852),(1595,77077249216663469924958342),(1596,1135030815786934396),(1597,819742003734659205),(1598,37783433354955436497272868),(1599,77380513590157164810723488),(1600,3023129),(1601,7932901679850289528979),(1602,1157565304919687264),(1603,8523251547150365376687),(1604,38388006981262590115373136),(1605,9408708773487305965734),(1606,6936804533563976507539),(1607,13134969053386245947428),(1608,846777897163235461),(1609,1400645875143065608),(1610,9445872513900143747260),(1611,38388006967746293205090369),(1612,9150454357554480742416),(1613,38387674912839417496821815),(1614,386578382675321619935310031556661039235089),(1615,139104932864184),(1616,38388006981262590115184688),(1617,9445602261633180622909),(1618,7932987261437885997188),(1619,15385147574504980783164),(1620,13208945173718607781929),(1621,9408708777335999340706),(1622,2941239),(1623,9298023808193663434908),(1624,8449437547608159715461),(1625,1153061709118161007),(1626,860288145685758111),(1627,9408965514402811355326),(1628,981897982156013608),(1629,828762948898250902),(1630,13208400242012121243686),(1631,1148541614467727510),(1632,4317033565835585962006),(1633,828762946816958503),(1634,13577375657532561612848),(1635,1080943079768596521),(1636,13208400238163696074790),(1637,1711436585125814325),(1638,1148524020133961878),(1639,114859316620752905803571236),(1640,6198808639032118452264),(1641,6494006103054195196039),(1642,8855464055267173736489),(1643,14905446628855839596585),(1644,140204444491960),(1645,702640711069343772),(1646,7932969247590541836447),(1647,13208440776058035019846),(1648,6936768500364279586829),(1649,1080969466973855761),(1650,8855301925678172479529),(1651,114362363740231),(1652,9297978754048064987190),(1653,77380661380303427791585442),(1654,9298194926832661831741),(1655,93701196901639459355156502),(1656,101167217795220),(1657,14093884498192089202719),(1658,13134604254669603110948),(1659,136904298733749),(1660,14093884496544566927422),(1661,1396180759832092691),(1662,968380035039142047),(1663,4612235513113841639501),(1664,869298094457921700),(1665,131957302001836),(1666,77078171589914098054824056),(1667,122408425186410819356295234),(1668,140204444229816),(1669,13134644792563942072388),(1670,1148557007630377119),(1671,5192925804921273132636621099106478),(1672,342311506240749574),(1673,108203214751036998244818985),(1674,2576128490155799620174094440783916),(1675,15385107008019447037972),(1676,936862535100989575),(1677,117659019255848),(1678,119688342092277903713206338),(1679,139104932995256),(1680,31133566412661804285370376),(1681,140202162667727),(1682,1148557008100139198),(1683,139104865599608),(1684,1148557009845149816),(1685,127008492937426),(1686,9150589481488032718968),(1687,9335169512214403211384),(1688,6198813155830516449320),(1689,1121496924677243037),(1690,136905372475573),(1691,58337607596435821894566047),(1692,7637744768020833730696),(1693,13134644792563807584292),(1694,869299193969549462),(1695,981897982155915292),(1696,13208400242012120834086),(1697,292173496603584993957834391574),(1698,11437512784544503578655),(1699,14020097521898996146236),(1700,115758115495227372037423126),(1701,8412679160296561352741),(1702,14093884491596093440062),(1703,76775054691294902970728598),(1704,208915598835819),(1705,118211594150023),(1706,1711436585662636061),(1707,869298094457921684),(1708,139654956302364),(1709,1148557009375576286),(1710,1022632168554671294810721402902),(1711,9150584977886995742750),(1712,14093884496544365264951),(1713,77077913330981370322133154),(1714,113945944435582770830827561),(1715,1072180899965941582507935055894),(1716,15237582624166085640230),(1717,13208400238163695902767),(1718,122060220588179),(1719,1139516820879220884),(1720,178126320082948),(1721,13134604257418516668484),(1722,1139516820879220900),(1723,11363649242107862130708),(1724,11363757365882650009629),(1725,8228216230858358964254),(1726,9408848406517640323168),(1727,112713231007880),(1728,11806488233050628382752),(1729,115462479855749),(1730,950360688592978068),(1731,11806479192865621934111),(1732,869299743725289634),(1733,113945944521177555251593295),(1734,1333121018260430853),(1735,13208413752811003355174),(1736,140202162446495),(1737,68915560935102388437680260),(1738,1265537886321950728),(1739,7932955736241568268447),(1740,118207567093831),(1741,14093884494345342009403),(1742,11437512780695877238815),(1743,292173496529775496914805170198),(1744,9298167939327006572692),(1745,8191075032088662097983),(1746,13208332681418425950249),(1747,11474446838078146199614),(1748,72845418376549429549342860),(1749,52896666541324006669254792),(1750,8264965591174996852832),(1751,277332120402588641210264829996),(1752,12064648055249806393410),(1753,6752265023136403062824),(1754,21104029996757999467943174895263260718),(1755,981902380337037398),(1756,77378373745326066475860143),(1757,77378373745326066475860127),(1758,614081130122138649675026276472),(1759,19647332181198188725927944),(1760,815243901531111464),(1761,74961592138865116760277112),(1762,122060220809351),(1763,33249260523575288627798024),(1764,118211594346631),(1765,114362968227976),(1766,9408956502805039865976),(1767,564568365803740094410720460841),(1768,74961333834901890245099640),(1769,287233222680611878381157646344),(1770,1139548711078707320),(1771,38388006981236198748717085),(1772,15237582630764162039870),(1773,69520245219352135872135336),(1774,1932061833804546056),(1775,1400637077774827528),(1776,136904298733751),(1777,945882908765622199109221318703),(1778,9150409306713055330424),(1779,1121476580557750374),(1780,136905372475576),(1781,342311508388257798),(1782,255035295425001063863829135368),(1783,115461875736723),(1784,9408843898517549547550),(1785,628941247846620404402334777502),(1786,38388006981236198278955037),(1787,38387896287284599861264464),(1788,1035925232349929606),(1789,569509848836932696514374058118),(1790,13245334269154263154750),(1791,1080983771162443888),(1792,279805582444908603931017486344),(1793,118210789040263),(1794,13134604257418516668452),(1795,314470925933374876084416536598),(1797,36574359997387875794845704),(1798,4612194980714980483113),(1799,1396180210076278806),(1800,55314223014629288371585052),(1801,9371770235597569949822),(1802,36574359997420865170718788),(1803,93998484012079937745469490),(1804,9445881514501254799550),(1805,9445881516150522241214),(1806,77380144848943670346776751),(1807,1711436586065240109),(1808,131957436235919),(1809,15369650324),(1810,228706539716724),(1811,15503908959),(1812,138003609215126),(1813,11437512798288398925862),(1814,14094316844858177626215),(1815,2924853),(1816,118211594543254),(1817,1008926177124515961),(1818,1148557009912316094),(1819,13208945181965079560262),(1820,14093884498192558989367),(1821,614081130122143145027645145104),(1822,14093884494345342009395),(1823,11437445230550093045801),(1824,68009752068149049088393352),(1825,34894767854672817187228721417342538835635474980908),(1826,11437445230550092947487),(1827,14899929286),(1828,14899929223),(1829,2393557084698662332589892580884502),(1830,881451091441475228111125119037),(1831,7121258459653295325332),(1832,140754200043701),(1833,13245334237813953413158),(1834,11363757332347545362452),(1835,4665444488107986224187216522969223),(1836,93091568047714663261249556),(1837,15369691284),(1838,138003609215111),(1839,13208377720165357772847),(1840,1441187619047702557),(1841,1441220604597878813),(1842,8191322731717166416004),(1843,9408965514402811355295),(1844,1441187618913443871),(1845,11363649245956354154516),(1846,15503909014),(1847,1657386792527716400),(1848,9408956494009484279928),(1849,4685909879623765975069),(1850,15385327715191205191781),(1851,60150848751903525773131908),(1852,9297983259302731743356),(1853,1040435979809628329),(1854,7637744768021773295752),(1855,115457101755155197461012511),(1856,139103254986848),(1857,136901412290614),(1858,15089914069593136472110),(1859,2150190453584401461496005454520324),(1860,1121502422502916148),(1861,1441205211435089968),(1862,1080995317645164711),(1863,8301791526421677801502),(1864,136901278171188),(1865,309520675531379683284700364822),(1866,65894058146376852752597022),(1867,8892199938873414262946),(1868,279804976653788186213557182484),(1869,14093884498194371297374),(1870,206716575621238),(1871,1130507972356915350),(1872,51177428023221085793878941840464576518),(1873,136354542321692),(1874,139104864895072),(1875,139103254085660),(1876,127005673586740),(1877,139104864895063),(1878,139102046715944),(1879,140754200043703),(1880,101167352012950),(1881,67103020796430335752716433),(1882,68009715161141307633746065),(1883,136354475212887),(1884,139100301221940),(1885,419248979691214774351046960173838067990534),(1886,507587455961990950708201242668),(1887,136349911539740),(1888,1139530566318063668),(1889,139102046814260),(1890,93696437024583479422476329),(1891,756683909819277361),(1892,1022569606016082725675769102377),(1893,77380144655278989490167977),(1894,1144019320927789214),(1895,9445881507353221144751),(1896,1139516820744904867),(1897,9445881507353288368288),(1898,13135149197371475009572),(1899,62871780292670594393186440),(1900,1008926177124458592),(1901,4543700508048247943509575008264255),(1902,933445177480570523726381883433),(1903,8215321714056394086118746592215106),(1904,67103020796430335752749201),(1905,124826276857168573564903465),(1906,1008892084880941089),(1907,108203214796074096110788687),(1908,1062975420302393508),(1909,14093884491596093415511),(1910,65894242622850079749456006),(1911,124826276857168574034927678),(1912,132505782591621),(1913,932353987671367816),(1914,628943061603883831368224251945),(1915,9371765736939972976680),(1916,1031425481885761669),(1917,140203236532439),(1918,37783470270965980770877486),(1919,633893309312767021187264168093),(1920,963857191810539654),(1921,136905372475575),(1922,1441187618913329169),(1923,9408843898519966613556),(1924,11806479192865823432752),(1926,572025880273862718),(1927,14020088501502648746021),(1928,118211594076297),(1930,1391682112234889245),(1931,1139516820946182196),(1932,4612194980714175078429),(1933,14093884494345341984823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fc2c18b591041 0x11f426b89918b1e 0x6c23f84cb09a2 0x2ebe44f8b59949a) (w 0x2ee645085b31041 0x19f25d7c341175d 0x16cc4ba88a107ea 0x160c41085c7023a)) (q (w 0x2ebc46e858f0afe 0x11f426b889f149a 0x6c23f84cb09a2 0x2282090c121114a) (w 0x1c845dc489f8b66 0x29325d7c7430b1e 0x8ac32a89919322 0x134423f84cb09ae))) (q (q (w 0x2642115c01b08fa 0x135c23f82310cae 0x6c23e84d10996 0x26b4450422b8456) (w 0x23a401c88210b66 0x2b2426584d70ad6 0x89c44d874311e6 0x193c44e87230456)) (q (w 0x2934396801b09a2 0x12fc30a86088463 0x19c736809f023a 0x20c411881ed0486) (w 0x1cb4391874311f6 0x227423d84d7149a 0x11f4268877b0c9e 0x89c44d820f0036)))) (q (q (q (w 0x37ca115c6550456 0xd9408e87470f7a 0x484595847f06e2 0x8ac1f184cb09ae) (w 0x6c268877b08fa 0x3a6c44f86088463 0x15fc2c185c7023a 0x1cb43a188f115b6)) (q (w 0x135c23f8231149a 0x1cac115864b0d4e 0x13443bd864f113a 0x2d64240801b08fa) (w 0x208c6e742318caa 0x15ac32b83771136 0x193c11888e909e2 0x134426581211656))) (q (q (w 0xd7a30ac01b09ae 0x2084134830f06d2 0x8ac11888e90c2a 0x13440908b2b08fe) (w 0xf8c00d84cb09ae 0x2b6c2e38e9a8457 0x16cc47888a10afe 0x33dc5268231975e)) (q (w 0x484595847f08fa 0x6c26584d709a2 0x8ac47287350d52 0x11fc23e823084d3) (w 0x6c26584d709a2 0x394459542318d52 0x135c26584d10242 0x9a441084f10036))))) (q (q (q (q (w 0x6c26b84cb09a2 0x2cac67e88a28c2b 0x1344134877b0242 0x195e00d84d70996) (w 0x132c26882691c65 0x2da44fc01b09ae 0x61c232824f0cc2 0xefc1bb857f0b06)) (q (w 0x1ec43b083bf066e 0x1c7c44f8a0306ee 0x2cac23f847d0902 0x13441f1877b0242) (w 0x185400d84d70996 0x195c46e840112ea 0x19b4376889a913f 0x246c48a8bd71186))) (q (q (w 0x11f42bf85c71856 0x2394354801b08fe 0x1ec4450874b0456 0x132c26881211656) (w 0x237430a801b09ae 0x13c444f83010cae 0x132c26882691042 0x13b2134c01b09ae)) (q (w 0x1cd4118461590ee 0x135c719822b11ca 0x8c600d84cb09a2 0x1344118866d1405) (w 0x195e00d84cb09ae 0x2f5c462891b09a9 0x318c1a6489f90ae 0x171c44f48a38606)))) (q (q (q (w 0x226c10b88a31cca 0x11fc23e88dd0cae 0x23a411588e50e6a 0x1822115c01b04d2) (w 0x11fc23e8e65188e 0x48459583711046 0x6c26b84cb09a2 0x280c11582698ef6)) (q (w 0x135c26584d10462 0x2dac260422b8036 0x1a9c45087490c96 0x1e1455d878311ca) (w 0x11fc23e84811a9a 0xc0c47442318036 0x226a304c3770696 0x193433188e5040e))) (q (q (w 0x22843a58919172e 0x2f5c56486090982 0x3ec118891b1226 0x2cac23f847d0b06) (w 0x237439c822b0242 0x135c26584d104d2 0x81e00d89a90036 0x8ac59185c70cf9)) (q (w 0x16cc1038a4d1142 0x132c1038a4d1c66 0x81e00d84d709a2 0xdc47328c770b05) (w 0x229423f847d1a12 0x13440908b2b040e 0x13c400d84cb09ae 0x81c45285ed1042)))))) (q (q (q (q (q (w 0x6c26584d109ae 0x6c23f847d0afe 0x81e2c588208243 0x132c26881211b6e) (w 0x15a44e1801b09ae 0x6c18d847f08f6 0x36dc336825c8457 0x132c26884d70242)) (q (w 0x16346db42318036 0x135c26884cb0242 0x85c6f3425d8036 0x2cac0688d0884d3) (w 0x10ac26f8c690ad2 0x236c31681e90f36 0x215c45b88fd118a 0x11ec26b847110a6))) (q (q (w 0x6c23f84cb09a2 0x3461a087270d0a 0x4846db873f1c55 0x135c118889b04d2) (w 0x34400d84cb09a2 0x1d343a7871f0622 0x11fc38487490e0a 0x198444e822b11d2)) (q (w 0x280c32a88e51136 0x134426b823104ba 0x346240801b0996 0xc243b985790699) (w 0x7bc5cc87d51076 0x1904317849903d2 0x2f5c5ae88b90d5a 0x243448089070c0e)))) (q (q (q (w 0x239406886251232 0x11c444982690caa 0x1c9c34282311136 0x9745018661113a) (w 0x13440908db70e7e 0x34600d84d70996 0x24045ae87f31bcd 0x344452874b1232)) (q (w 0x198444e82311136 0x134426b825d1406 0x48a068c01b0996 0xf7c0b58163031e) (w 0xd7c6ed825b0562 0x1d1c3c5878d06c2 0x1d8432a81211242 0x1c7c118866100a2))) (q (q (w 0x8ac474836d061e 0x120400d847f09ae 0x38140f28ba717e2 0x241c45c865511ca) (w 0xc3c38f87491232 0x1a1439380d111ba 0x9745018661113a 0x134426b847f0902)) (q (w 0x8ac474801b0996 0x16cc10340518ec6 0x4846db80511142 0x6c26584d109ae) (w 0x9941cc8dda80a3 0x4862f28dc481a3 0x3a6a0b1c19f169d 0x322a0b5c4fb0d5e))))) (q (q (q (q (w 0xc3c1b48ccd00be 0x8ae56d8d4c840f 0x10da118c0df000d 0x21bc312829f1ad6) (w 0x9764788b5d11f6 0x59e312829f02cd 0x9966ff800f00a1 0x9a629e8c370032)) (q (w 0x199c5ec8e0d154d 0x219c564876c8733 0x2f643be8aa687bf 0x25941d981a90cce) (w 0x3142238c9e10b6a 0x12063b6847f95f2 0x10a226bc3b30352 0x10a65a38ac917fe))) (q (q (w 0x333a0dcc1b9180d 0x29da27dcb471592 0x19b455545798b16 0x6a42da89648c13) (w 0x11c4517464b945e 0x327c55687470f7a 0x155c2bc8a6688e3 0xcd42388bd10ad2)) (q (w 0xa1e5558287065e 0x2f62197ce1306c5 0x27842c580390c52 0xcd655589fd0c12) (w 0x305a238ccf70c95 0x2a442bcc2170c4a 0x2f6432a87270d0a 0xcbc58087f68c53)))) (q (q (q (w 0x21a44158241041e 0x229444783e3087e 0x28bc4f0830f17d6 0xcbc3148a16865f) (w 0x1d1c3dc8aa705aa 0x27845998c9f155a 0x1a142bc432f945e 0x16cc16a8aad0e4e)) (q (w 0x19543338a91154e 0xcbc1b68a1717b2 0x28bc23889e103ca 0x135c4b2432f99ee) (w 0x29da238c6850b6a 0x18241438335065e 0x2782143caab13fa 0xcbe2d98aad0732))) (q (q (w 0x36744c381c518e5 0x2a44181873d042e 0x3abc32a8ac5142e 0x28bc18f87bd108a) (w 0x2ab4072832f0772 0x16d42d9834512ca 0x27840f285b10b4a 0x2f642318aa6865f)) (q (w 0x195450b8a910cce 0x2f6219ac9e11d5e 0x1eec3b68aa70d0a 0xc7c3f0890d066a) (w 0x2f7a1ccc0e50772 0x2e6c13f893f038e 0x19843428209041a 0x2a9c4f081e517b2))))))) (q (q (q (q (q (q (w 0xcbc53b831b0f76 0x25942d685bf066a 0x3672104c1e50732 0x1b4c5ec898701d2) (w 0x85c2c58a670aae 0x285c54883030e7a 0x3abc32a8965068a 0x2bec2e085ab0b7a)) (q (w 0x27845178209155a 0x2a9a104c32f14ee 0x27843338bd916ea 0xcbc53b81b70756) (w 0x2c6a19ac96501ca 0x31841064399842e 0x162c533849d0cba 0x3c14553893f0a92))) (q (q (w 0xeb427d886718a2 0x16fc55683450e52 0x6dc19a85c10b5a 0x278418d81e50412) (w 0x826555832f14ee 0x2b2a197c1c71a71 0xb5412042e185c2 0x18262fc8972866b)) (q (w 0x822314c2d51e11 0x28ea104caab0cda 0x2424190864b8e12 0x381445e88bb0fc2) (w 0xa1a326c7290d0a 0xec2b442098412 0x98c1a2403b807a 0xa1e2ab85b10b4a)))) (q (q (q (w 0xa1e143858f14ed 0x16b400746578412 0x12a461f47738b7e 0x1e2e2d2800e8f0b) (w 0x18945b3478d8b62 0x33406a81708f73 0x3941dc831e8f77 0x224e2ad8dee8fef)) (q (w 0x228e1dd868d0ed9 0x21cc3ef830d0f95 0x1634533430d890e 0x82610486570f97) (w 0x6b61d981ad0881 0x25ca32bc1ed0f71 0x192c19345e58bca 0x22f445d87e11212))) (q (q (w 0xc9e34287291c0a 0x192e333858f1555 0x39323dcc6671555 0x1ca406448dd8e0a) (w 0xdce1b98cd89323 0x1a142dc8bcd0901 0x19844fb8c4d13de 0x25b43338515033e)) (q (w 0x27ec1ab811d0f2a 0x1d743ab8cbf087a 0x27142f687a30e2a 0x33641b889e506e6) (w 0x1e4c1ab8b7a86e7 0x17b43d18cd906e6 0x26a62c589ea86e7 0x3a2a6c50d0a99))))) (q (q (q (q (w 0x16ac4e1cc23093a 0x155c2de857f1577 0x2c062758c4c95f7 0x2f1258dc5990a1a) (w 0x3132591cd9f0e12 0x328c2224b598b4a 0x2b745664b6b83ba 0x11b41cd83e30ed2)) (q (w 0x1a145b582bd08de 0x2fba5b5c74b0e4e 0x1aa439a82171a82 0x1cd46fe879a972f) (w 0x2ebe1ef81ac9737 0x385a5dccc390f21 0x2f461858b990aa6 0x35cc5efcd7118d1))) (q (q (w 0x2ffe32a89f097df 0x1e643a3866d06f9 0x191c2c14c0793f6 0xd4e1a983570e3e) (w 0x13fc2d58d231899 0x1d5c1a98c070886 0x155c4fd87990e8e 0x17dc76043538cc2)) (q (w 0x1e641a98e35050a 0x3ae44f5435393f6 0xd4e4fd83530887 0x40c4f78e0713e1) (w 0x3a243308655138a 0xd4c4fe84c106f6 0x191e4fd866713ee 0x20cc68e87511855)))) (q (q (q (w 0x20da419c87d10ee 0xcc45cd46158c2a 0x23245eb82170e72 0x84c5c743318f36) (w 0x236c65e8d9b0dc6 0x17642ef8b5d15b6 0x10fc3c3886510d6 0xb5439a819f07ea)) (q (w 0x2e6e2d989fa90ef 0x27b2603c11d1351 0x270c2c14c179352 0x16f45bd85f91847) (w 0x301c60b8c398aae 0x27ec4c78b9b13da 0x47461c4b9b86fa 0x30e633089ee982f))) (q (q (w 0x19544f88b5510ee 0x199c4fb8b9b12da 0x27141a989fd13ce 0x1b4c7614b9b93ca) (w 0x27ec2ab864712da 0x110e4fd8b9b0886 0x191e22184c113f5 0x1cd41f782170f59)) (q (w 0x12c2918ede8f5b 0x1a1c34486e5122e 0x32f462d88d5118a 0x173439a8d691562) (w 0x25b2558c6250d52 0xf8c1fa8365180e 0x246c4378e8a9737 0x2ac41078b9b1a9a)))))) (q (q (q (q (q (w 0x1eb44f1866113de 0x27144f989e705aa 0x191c4f2865513e2 0x27b41a989fd0b9a) (w 0x1eb64fd8443193e 0x263c60b899f12d9 0xcc2558c9c505aa 0x27bc55889e307de)) (q (w 0x2d543d689eb0cc2 0x191c4f28d1f13ee 0x327c32a89ed13e2 0x27f44fd89c50886) (w 0x3e21a9c66d06a6 0x230c5c344438012 0x142c580464797ae 0x15fc3a3844d0c42))) (q (q (w 0x1e543c78ad10eba 0x31323d6c7bd0bda 0x181c48c4ab184c6 0x1d2c39386851603) (w 0x2d5461c873506a6 0x2e1e4e289f10dae 0xf8c20c8e4512d9 0x249c0388e009737)) (q (w 0x12e425b82ad1c82 0x98c21e86d10926 0x2f5c5cd8cb70e2a 0x38844f8879b1192) (w 0x2714333865513ee 0x278c2f689ef0cda 0x19843d686a706e6 0xdec5c38e9086e7)))) (q (q (q (w 0x1a1476e47ad9046 0x22a456d8c2a970f 0x30fe39a81f8980f 0x19b44f889f7138a) (w 0x27bc1a986551bd2 0x181c4e24c478cc2 0x27c45aa866d0e6a 0x27dc34287270caa)) (q (w 0x318e1a9866113de 0x10ac3c8826f021d 0x359c4804c778d4e 0xc241084ca3921a) (w 0x7bc50d8d8c997b 0x32fe2da89ec9437 0x1e6a667c9eb0b16 0x2b145ae8b9b1966))) (q (q (w 0x33f674b84669967 0x342268ec66713f1 0x3c1a68fc9c506f6 0x333c3d287950b7e) (w 0x19242bf4d3993f2 0x1b42324c7930e2a 0xab432485fd0caa 0x333c68e87a51a72)) (q (w 0x112c68442ad93f2 0x1b9a156c9f9055a 0x236c05c88ad19c2 0x1c416b87f917ea) (w 0x112e5cd8bfe8173 0x27dc29580b910ae 0x27b40d082ad1a3a 0xf3c4fc8ccf06e6))))) (q (q (q (q (w 0x4da05cc98f021e 0x120c11f8c1901b6 0x35cc70283cf8dce 0x214c42b88b711b6) (w 0x27bc72287270d0a 0xd4c32a866113e2 0x34744fb81030342 0x27e4667837313da)) (q (w 0x2c42af8d228c93 0x30462b807511d2 0xab43248521018a 0x105c1f18ccf02e6) (w 0x2e4493808f038e 0x112a05cc98f021e 0x27e405c87ff158a 0x1d2414c8a3a8173))) (q (q (w 0x1a1465983f70dce 0x19844f889ef1c8a 0x2b145ae88db0caa 0x20043ff88051592) (w 0x5543d2842f13e6 0x27e468e89f706a6 0x18b41e7862e8533 0x31321e7c8bd11c2)) (q (w 0xc0438f875d0b7e 0x1a141e78bd7069a 0x189410b873d0e4e 0x19844f889ef0c4e) (w 0xd4c2ab86551a46 0x68468e89f70532 0x27e4667837313da 0x1ac18642998206)))) (q (q (q (w 0x35cc1228d8d03d2 0x22e436e8d9d1c0a 0x241c6518bd71062 0x1c9c3428771121a) (w 0x27c44f782170e7a 0x27cc4f386550cc2 0x2b2c14a810306a6 0x249c0e3846b0736)) (q (w 0x2e414c85270a56 0x34744fb87a5131e 0x27e4667837313da 0x3a2468440b9855a) (w 0x63a05cc9f90172 0x11ac56582b902d2 0x106430081bd0f2a 0x1e944c780b912da))) (q (q (w 0x347c15689f9199e 0x148c30940b993f2 0x228c16188af1662 0x1e6c3038c5b118e) (w 0x1a143a6874f18ee 0x5a639e82170c4a 0x2c120decd0913f1 0x2d920e3c0fb0206)) (q (w 0x1d8c60c8da10966 0x246214cc55706a6 0x3c1c48084dd02d2 0x279c1c48cb30b8e) (w 0x6ac3d2898f13e6 0x27c41b989ed0dae 0xc320b4c3530e4e 0x4dc6b9806b00de)))))))) (q (q (q (q (q (q (q (w 0x202445c86ad069a 0x241c30384dd17ae 0x24646368c4d121a 0x1cf40b487490eba) (w 0x1c9c3428625042e 0x198432a89ef13e2 0x71c14c80db1a46 0x1dec4f989e70aae)) (q (w 0x271474483530ad6 0x25240de81ab06f6 0x27e41b989ed0172 0x313205cc9f91d22) (w 0x16640b4c5b10be2 0x1e940e585470c42 0x71e16b860e837b 0x32cc41381bd124e))) (q (q (w 0x19844f78d1d13ee 0x1e9432a89f1042e 0x27e41bd89c51d12 0x2d7465487948533) (w 0x9143108827089a 0xb5c03885f10a62 0x6f42d88927189a 0x19844f78d1d13ee)) (q (w 0x1e9432a89f1042e 0x27e41bd89c51d12 0x34244f682990eba 0x2e44f5858b13f2) (w 0x6f60fc8c388173 0x27c439c835313ee 0x3a2405c89fd0caa 0x27e4333837b138a)))) (q (q (q (w 0x162c4f58e270533 0x1a3c5bf8e42855b 0x245c3b3876b0d22 0x23044628bd71592) (w 0x1c9c39c874b1192 0x19042498e468573 0x27cc4f386250572 0x27c410b873906a6)) (q (w 0x171c2e485cf055a 0x27142c589eb0532 0x2e44fe8e8906f6 0x191c48a42b993f2) (w 0xc3639c87811236 0xdce66080fb16f5 0x345446d82cb0dc5 0x32243b385271212))) (q (q (w 0xfe41ff823b06e6 0x196c4fb8b55061a 0x27c410b82b913de 0x171c2e485cf055a) (w 0x27142c589eb0532 0x27cc4f3837b1d12 0xd4c05c89fd0e96 0x318c3b3429993f2)) (q (w 0x17242e783730476 0xffc1fc89e70b8e 0x27dc1a9874b061a 0x1c342ab86ec855b) (w 0x227c48a88c30c7e 0x1ce41a982ad16a2 0x27e44d489f7042e 0x27e46f480b913fa))))) (q (q (q (q (w 0x37a45aa42ad8532 0xa644fc8639055a 0x27c2156c0b913fa 0x1ba2156c2ad1d52) (w 0x174c4b68411023a 0x311c4fc42b98b8e 0x30621b9c0b913fa 0xae41b943cf8906)) (q (w 0xab44f180b913fa 0x6f44f842998532 0x195439b85cd06a6 0x2e44fe829913d6) (w 0x3c0c4fb41bd93f2 0x27e415689e3037a 0x2b6c41984ec837b 0x19b44fc429996ba))) (q (q (w 0x14220dec1bd138a 0x1eb2156cb1305c2 0x27e40de89ed0caa 0x70205cc0b913fa) (w 0x2d620dec2e316b6 0x168438f41c18b62 0xb8606b871e8573 0x243a171c58f13d9)) (q (w 0x14c4626437391ea 0x112e4f684eb0b4a 0x112a284c3ef1ac1 0x1df44f7444b8b16) (w 0x391a2afc9c50cc2 0x36c60c450b8a16 0x166c25b857e8b43 0x112c4f5850b189a)))) (q (q (q (w 0x31a225cb1b09d6 0x31e3548b5d15b6 0x142e390872d16dd 0x35320d7c52b035d) (w 0x1ed40de459b95ea 0x1e7c34e8284837b 0x18b6249863c8c1f 0x191e2a7870b0afe)) (q (w 0xd4c4fc85b305c5 0x142232dc7630c93 0x151c5e546d195a6 0x1bb624784be8dd3) (w 0x3162385c4c91711 0x17f46ad474f944e 0x6ec2ce47718d82 0x12be25785828377))) (q (q (w 0x167618b811706c5 0x2823d6c5571691 0x50c2628591016a 0x20ec3fa880d111a) (w 0x5fc1d983b10536 0x10fc6c08cfb0302 0x21945eb881b0876 0x38e426181d11236)) (q (w 0x19f405c89e5033e 0x15ac4f987390802 0x278c020865b13f6 0x46c4b680fb1b92) (w 0x155c6e285c70f5a 0x122422584be816b 0x371405a89fd1e0e 0x155c25287ad00aa)))))) (q (q (q (q (q (w 0x50e200867c816b 0x2bca0e8ca7b11ad 0x2d544f787350862 0xd4c32a866113e2) (w 0x27dc3a080b913ca 0xa6e3338e470926 0x19b44f781f91389 0x2ffc1a987350cc2)) (q (w 0xa6c2e3866713ee 0xebe07983ae8537 0x39245bd80cd08f9 0xb8c4fc444b9c8e) (w 0x2ac23d6c29b098b 0x1eb62ab87ad0b4a 0x27e43d685b105c5 0x4422147ad8536))) (q (q (w 0x353466184d48887 0x197e390865e89ab 0x27b21c4c75d0711 0x155c691858f0382) (w 0x157a3fac7ad13fa 0x2f3432d89fb0cda 0x196c4fd866713ee 0x16b44e1455f836e)) (q (w 0x7044f6855f0b7e 0x1fd44fc80b913ca 0x155c691857f131e 0x26aa0e0c7ad13fa) (w 0x1b8a2afc8b71592 0x196e35481d183a2 0x1fd62478ca51cd9 0x1fe673f8c3319bd)))) (q (q (q (w 0xaa2118c0e70461 0x2a7a154c3930502 0x3944a943939686 0x231e39388ca9067) (w 0x1c7424981a51b2d 0x69608e85810b0a 0x1f42474c021090d 0x1f7a07ec0fd0202)) (q (w 0x1f62080c3f107ce 0x29c0bd88a10272 0x391c28f81250132 0x1904353849318c2) (w 0x216446288190f36 0xfb45be810310ae 0x70c0e58985145a 0x31d430e8619032a))) (q (q (w 0x85c31285b10b4a 0x277c0ae8a150e7a 0x187c3368655151e 0xfbc3ca8aac8133) (w 0x42c28f83470312 0x391c3cd8a650d4e 0x209c2498ac516ba 0xb4c0e682451a42)) (q (w 0x24f40388217085e 0x2ab47038aa48273 0xddc0818cd91bd2 0x26409c8a2d15e2) (w 0x5743368a1513be 0x187430c85b50c1a 0x2a3c2d885a518ea 0x367204cc61f0caa))))) (q (q (q (q (w 0x85c39e80e90606 0x19b475789df142a 0x3a63068a2d15e2 0x39403884d91325) (w 0x277a09cc2d303da 0x13945df417b8cda 0x2c9c0af815b0046 0x2fd445d87dd1696)) (q (w 0x3944c9884b109a 0x4e449e81c3130a 0x3a41d5817b03da 0x195404c8a8f13f6) (w 0x187c0ca8a4f1536 0x31d427b85b512c6 0x2de204cc5b10b4a 0x3bc19e40e98ac2))) (q (q (w 0x6c32e89b68273 0x158602888b089b3 0xaaa00dc01b136d 0x1d7c61348b1812e) (w 0x263e2c58a1e927b 0x25fe4e7897f14c1 0x362455f82031a01 0x26ae0cf89409353)) (q (w 0xc3c5f68acf1729 0x29ee6638ce4936f 0x24ae4e8892b14e1 0x32e254dc7a302b9) (w 0x6b254fc5a50b62 0x348c1de4ab185a6 0x16344d288d10aae 0x4c00680170b1e)))) (q (q (q (w 0x1c1471b87969597 0x16c45014acf8e92 0x5240c74ad38b4a 0xe4e3a083928293) (w 0x3b3a578c5b31d01 0x17d46be4af58f56 0x85613d8214960b 0x3ad213dc0f5075d)) (q (w 0x3b4452a43af8386 0x294e3ae8a5294ab 0x4823a9c7390ea5 0x1ce478d41218aba) (w 0x26a620789a88abb 0x15da589c73b1dcd 0x1e6431a45778e02 0xf8639483e08c6b))) (q (q (w 0x34246ec6f511b9 0x1c4c49e40d1862a 0x24f633a8dae862b 0x27d22aac3030aa9) (w 0x1ed41e149f599e2 0x49e3df81268787 0x2f4227dc72909f5 0x1cd40634b1b8e7e)) (q (w 0x26de67889b6818f 0x2eba214c7270851 0x1c043234b498766 0x6660cc8c9c8c8f) (w 0x33aa380c4d30e35 0x2b2c20e471b883a 0x2d6629b851e9597 0x32ba487c23b121d))))))) (q (q (q (q (q (q (w 0x2c9c535425b84b6 0x1d343b54b7994d2 0x30745a6899c9713 0x2efe138862e975f) (w 0x2f461b48d8906bd 0x2bb639483b915d9 0xe1e1c383850695 0x2d9a5e7c3ef179d)) (q (w 0x90c5af8021003e 0xc0c10b84571742 0x3a6a00fc1ed0c4a 0x31d2010c5010a06) (w 0x377442645038b62 0x16c42d289c296bf 0x2d9e2f689bf1c8e 0x23145eb89170da1))) (q (q (w 0x246a368c3ef1192 0x153c2848583147e 0x153e1f7870f0e0e 0x258a387c5b51331) (w 0x198454149998b6a 0x19545478bcf147f 0x140a5e7c17b0216 0x2e5c54787850b4a)) (q (w 0x10fc4328ac516ba 0x155c2da89630352 0x5ec16a8bcf14ca 0x199c552450387de) (w 0x31d2281c5030f0b 0x16942d88c791da6 0x140e2818aad0f46 0x140c33080991505)))) (q (q (q (w 0x140e35483308133 0x155206ac0d5031d 0x214c5a38d7701ce 0x155642b88c517ea) (w 0xd325cbce5106a5 0x2e5c1818bcf8aaa 0x2bbc51686611506 0x85c39e860d0132)) (q (w 0x31e45224b9782f6 0x40c53289850bca 0x28b45cb80fb0216 0x266306809915de) (w 0x26604c8655151d 0x2e5e5168aef1d5d 0x1ba25ffc7a310e9 0x1c3c62846e98f46))) (q (q (w 0x183404c8a15172e 0x91c09a817b0f0a 0xb540f688671052 0x183404c8a15172e) (w 0x2662387c17b0f0a 0x5ec3878b471326 0x183404c8a15172e 0x3bbc413470f947e)) (q (w 0x2adc10783e30482 0x2f5473c81e506c6 0x309e187836d17d6 0x376c43283e31ddd) (w 0x309c1cd825b0882 0x299411b89630352 0x261416a830f19ee 0x195454786a910ee))))) (q (q (q (q (w 0x1e14527860d172e 0x2ab41b686611506 0x285438783531536 0xd4e2da817b0132) (w 0x261408e8c5d1621 0x2a0c4da86a910ee 0x2e5c32a8661151e 0x18344df8a4f06da)) (q (w 0x26450a817b046e 0x1c3e5b38aad0f0a 0x2a0c43b83db1309 0x285452786a90cc2) (w 0x1e145b38aad0132 0x18345cb835302f6 0x19545478099142a 0x27a401e84be86a7))) (q (q (w 0x19841b6830f174e 0x27ec0728998807b 0xf44dac3531333 0x26450a817b046e) (w 0x1e3201ec35301b6 0x364a01ec03d0a62 0x27a61b6830f0cc2 0x285411b803d1332)) (q (w 0x5ec1a980db0132 0x232415a835e807b 0x2a0c0918af3196a 0xb5438787350d52) (w 0x198462a81e50016 0x27a45cb8aad172a 0xdb41878ba717da 0x124c4da8a9b19ee)))) (q (q (q (w 0x36c32a8a8f007a 0x26450a878506a6 0x18344df817b046e 0x85c39e82fa807b) (w 0xb3c0f485788133 0x20ec44286b9080a 0x1f4414f88d310be 0x18fc3eb80070faa)) (q (w 0x2d741a48b99068e 0x189410b873f158a 0xa7e1698dbe82f7 0xa045dc8c7f05f1) (w 0xad6209846d08d2 0xbe63ae85fb0f25 0x2b521a4c30f06c5 0x8a415d43538802))) (q (q (w 0x1c8c3128e14880b 0x1c3e2008d4488d3 0xcec1cd81e517c9 0x11023c2c6850672) (w 0xb1c1d8869107be 0x25245e68c7090bf 0x50442a80db04f6 0x1804783861312da)) (q (w 0xa6c4fe81c10b8e 0x155c433880f13f2 0x22bc2c589eb016a 0x27cc4f381b710da) (w 0x13d435240b58b1e 0x16344f5427b8522 0x1a4413b865e8523 0x6b214dcac9116e)))))) (q (q (q (q (q (w 0x1d0c75444f585b2 0x22e44f8862f0dfe 0xec448381dd16a6 0x1a14393889903d2) (w 0x19244fd46ff8e96 0x203e77d82e28c93 0x1d34151867f0c5d 0x24dc51d84390e0a)) (q (w 0x13f447d886f0e4e 0x31a44d782d50cf2 0x2b2434288f911b6 0xa4221cc8f3116e) (w 0x26b2407c9f1101e 0x3a74436c8f31592 0x203c4fe88858e5a 0x203e4f88ea90c92))) (q (q (w 0x8e634282390cf1 0x10ac3c784df12b9 0x174435b44df8d4e 0x220442a84070936) (w 0x20ec41e8e8b0b16 0x238410c821310de 0x1bf426f86790c7e 0xb5431289190e92)) (q (w 0x6dc3be83b10742 0x2bca203c685118e 0x101c3a486fd09be 0x203c34288c71232) (w 0xec41d089fd05aa 0x27cc4f381b70efa 0x21e46b844078c92 0x19e415184df9076)))) (q (q (q (w 0x236c7458d8d18d2 0x2434484886f1062 0x1df41d083b1080e 0x192434289f3036e) (w 0x276426f42a385aa 0x1ab4109863e880f 0xd041518cbe8ba3 0xa8e3a080b913ca)) (q (w 0x232c28086811069 0x1cd40fc86070096 0x1bfc66f8b55088a 0x1b5c4f389f30e96) (w 0x203c31c86850e4e 0x25220fcc2d50c92 0x27940fc82a309ae 0x192434287410172))) (q (q (w 0x7a435684068547 0x23547028c690cf2 0x23045ae88b71592 0x101e16a86850e4e) (w 0x101c11b82a306f9 0x1a1431282d51436 0x27cc324880f0e4e 0xa8e3a080b913ca)) (q (w 0x1a0648488db17bd 0x1ade48c8be30d6d 0x10fc1f1868109be 0x20ec41e8879016a) (w 0x7e44fe86a70d5a 0x189416a8a1b080e 0xe8440787270d0a 0x27cc0db877d0762))))) (q (q (q (q (w 0x140430946818c92 0x162c42a84ed0dff 0x2bcc41d883d1102 0x231c48c86fd0ba2) (w 0x235c46f8ac9115e 0xe841d886810cf2 0x1e8c4f681b70efa 0x101c0fc89fd0546)) (q (w 0xb5450d89e713e6 0x18943a080b913ca 0x19243938685101e 0x1a1446388548547) (w 0x27cc41e8cbf0d03 0x192460d894913ce 0x1d0405c89e505aa 0x19c0ca82aa906b))) (q (q (w 0x1f4c6288081124e 0x7a41d8827d059a 0x14844ec883504de 0x20c446b890918d2) (w 0x22dc45d86ad10de 0xa8c6b981d1117a 0x203c34287270dae 0x279416a8649046e)) (q (w 0x10aa151c7410172 0x231c293877d0762 0x1c9c34289d9036e 0x294c0b48794859b) (w 0xb8c0b4c4130f56 0x236c4fe82390d4e 0x23e45c388b716ba 0x1cbc74e88f311e2)))) (q (q (q (w 0xa8c4fc838306fe 0xa8e4078649046e 0x203c324843103f1 0x278c5cd879483f3) (w 0xa443d581690bda 0x8e4353858f13da 0x22dc5ae88db13fa 0x23c447c8b8717ae)) (q (w 0x1cbc74e88fb11e6 0x2e6324880f0172 0xe841d884df18d1 0x11a447c843911b6) (w 0x1ab4342872f1d3a 0x5a466c89f882d3 0x286c15189e713e6 0x1a14407862505aa))) (q (q (w 0x27940fc89fd0e4e 0x33620b4c6490172 0x27940fc89fd0546 0x1cbc74e42398172) (w 0x23645a9823913f2 0x192440781690cf2 0x5a605c89e505aa 0x1a042c586ff0935)) (q (w 0x86441d883d1102 0xe845798c5b0ba2 0x2b240db877d0762 0x101c46f88af11ae) (w 0x1a143128a1b03a2 0x203c4f989e70e4e 0x279432482d50cf2 0x7460b489ed0172))))))))) (q (q (q (q (q (q (q (q (w 0x2b240e886fd1231 0xb54324867911ae 0x2fba0e8c0b913ca 0x241c48488b911b6) (w 0x20ec43c86850e4e 0x8e416686b68473 0x20f405a8e8b07c6 0xec40e886a70d5a)) (q (w 0x27b40db877d0742 0x286c4f389f302d2 0x1a14407862505aa 0x27940fc89fd0e4e) (w 0x19844f786490172 0x2d63a08d1d13ee 0x2d605a866d1389 0x211a05cc02f1831))) (q (q (w 0x1eac5294169811e 0x27e43d6829083a3 0x2d426241f9816a 0x27ac2f681c08473) (w 0x27f405a89f90b1a 0x8d205ac23903f2 0xab415a41c186de 0xd1a0fcc7ab0782)) (q (w 0xfbc10b8d650f82 0xe2211cc8fb17ae 0xaf4581429189a6 0x3012156cc1b0547) (w 0xbc41e681bd016e 0x6f61e18778816f 0x14dc3ca82a90de1 0x16dc6db85f10d82)))) (q (q (q (w 0x268434a8c950b4e 0x39144bb42b58eae 0x2d2166c3e30832 0x2143fd42e3957e) (w 0x1a4413b81e90592 0xf3405a4277916e 0x179c2f88db68593 0xf42c58a7485e3)) (q (w 0x9e013875486ff 0x218a1c1c75d0f25 0x4cc72a43898d7a 0x2b646a18853168e) (w 0xeb4181873307de 0xba420581488783 0x17f46824149882a 0x105649180b4880f))) (q (q (w 0x2982185c30b1979 0x2dc237442b8b16 0xe44ed4439879a 0x10ac2b5866d0cc2) (w 0x137e4118a70898b 0x13161bb8d35098a 0xd342aa866114fd 0x14de0858303042e)) (q (w 0x1cfc29b86551515 0x169e2fb82908a6f 0x3ec3008e291ccd 0x15546ce834d1302) (w 0x16de181873d042e 0x158216ec07105b9 0x168a324c0f301da 0x3cc0ec40d181a2))))) (q (q (q (q (w 0x344601856103b3 0x198431385571b92 0x3cc57140d18caa 0x1a0610b8bce8b47) (w 0x9d47628b7f05b9 0x155400f82430ce6 0x7b42ac835b08ae 0x7e10b83030e6a)) (q (w 0x38fa16ec84f0ecd 0x399a1adc3030aaa 0x212470f46738c02 0x67409b469587c2) (w 0x1ade4438a24833b 0xdc4333858b09bd 0x1af678a87f689bf 0x34240688aa712be))) (q (q (w 0xa2455289db03da 0x19b41b8866114fe 0x2d433384df14c2 0x14dc4ed40d1898a) (w 0x2d40688a110cda 0x1a0226fc667098a 0x2a9a29bc3030e7a 0x195454585b7003e)) (q (w 0x29843308a7f0e56 0x284433689db09be 0x199c26280b501a2 0x4a412140d1885e) (w 0x16c41318dfe8253 0x29c4262c5570b4a 0x16de2c78a6109bf 0x4545bd46818b1a)))) (q (q (q (w 0x1bfc2d185608dff 0x2a8a37fc557162a 0x2af2340c0d10d02 0x25ca3d6ca251726) (w 0x163455147c18bee 0x1fee06d8e5a8fa7 0xcb62ab8d230659 0x12fa407c3690169)) (q (w 0x1582031c06300ae 0x298241ac11f022e 0x20f63e984c5898a 0x197a3f1ccfd0fc5) (w 0x1c941dc865f91ea 0x17ae24e85ea908f 0x1cbc52d478d8f1a 0x386c00748638e62))) (q (q (w 0x21e63df841314a6 0x221e228845f1bf5 0xe4c532837314cd 0x19743418c090b1a) (w 0x71461a88870de2 0x1efc25885150c42 0x16cc43c80090a8a 0x12c63c586530cd6)) (q (w 0xee405a83691921 0x254c5338b6f0736 0x30242c6839314ca 0x12c425f865d0b66) (w 0x21e42a285b5091e 0x1e2e2cc86208963 0x1a043c685b10961 0x1e364c480b48963)))))) (q (q (q (q (q (w 0x3c3243cc72106e5 0xd9437883e30d4e 0x12fc1238055057a 0x24bc250806300e2) (w 0x312c4a181cb11a2 0x18ac3fb80b506d2 0x29942a287bf0906 0x16d44a989a10b66)) (q (w 0x1012315c683139e 0x2afc22d86c5015e 0x250c5ea88d1088e 0x2d40f283691896) (w 0x273c4d08b2719ea 0x2bc3158878815f 0x23cc41887e1116e 0x1d0c52c8a5b11f6))) (q (q (w 0x299c335865d0ca6 0x16cc53287210726 0x2bc2098e1a815f 0x1efc2c685a51b6e) (w 0x270a057c4b10d02 0xe4e08b8c430bca 0x47c0908ae10029 0x2d41cd84288243)) (q (w 0xf8c4c488f308d6 0x19f40e582f50b12 0x30c439788a500fe 0x239444d85c70bda) (w 0x3994450889d08fa 0x11ec335865d0ca6 0x4843df85b30726 0x34405784db0243)))) (q (q (q (w 0x343a057c4b10d02 0x36242078c050d36 0x132a1c9c4c90812 0x358c05a4405822e) (w 0x11ae17a8e40888f 0x2cda057c5b1015d 0x1bf45b6447b86de 0x100c59844b18e06)) (q (w 0x222c47344cb87f6 0x17c2c68a57022e 0x136e4d2830f17a2 0x179618783691919) (w 0x47c315c58d14ad 0xf242f280a311ce 0x2d4187836909b6 0x17745bd8a5689b7))) (q (q (w 0x10444bc867d0b8e 0x29d426d8d3d07c6 0x136e05a80af0b1e 0x119c7658c151bf1) (w 0x1e408b88e68bcb 0x9ec35280bf0c0a 0x73c2a486f10cba 0x2afc22d86c30562)) (q (w 0x61c2f283cb0792 0x358c66682071916 0x29dc2098c85000a 0x1a6e1878369134a) (w 0x2fc30280790809 0x1bc432e827b0d4a 0x33340c381cf0a92 0xda43d480051ac6))))) (q (q (q (q (w 0xefc60283c90796 0x2afc15982b10452 0x77e34d864b03be 0xda40ef8c8b0c95) (w 0x34020efc69b061e 0x1a0405781df0412 0x322c54485e48453 0x8a420987a9040e)) (q (w 0x2bc34084db03be 0x77e05a830f06d2 0x104c29f86530725 0x1d426886d48453) (w 0x152437884bf0ca6 0x1a6459981cf1cee 0x5b42b3820b0826 0x19742338db91b76))) (q (q (w 0x35bc21c80b70146 0x1ed452a83cd1aea 0xda418781df1e2e 0x77e0578681016a) (w 0x15a201dc03b0419 0x295a01ac48f006a 0x13442ce827b8b1e 0x47c13d42b3846a)) (q (w 0xda45bd827a86d3 0x1bc436a85190566 0xa4c01a80950a92 0x8a420786530076) (w 0x1c542048c051b12 0x17042c687790cba 0xd63da8d890d32 0xd41ab8c2304f5)))) (q (q (q (w 0x1d6438a82290b1a 0x1ed46c486990ef2 0x1a040ef831b015e 0x269201ac6810cd6) (w 0x2d6c01a403b8b1e 0xd6057840f0076 0x1d6c3ba8c050de1 0xd542bf871f0a32)) (q (w 0x2bc42998e31093a 0x1f8c2c787b50aae 0xd423d865d0c4e 0x18aa01ac6810f6a) (w 0x194c05780350b1e 0x163c53440358d02 0x208429983c28453 0x22ec70286830b56))) (q (q (w 0x39418f884b0b7a 0x2744535895503da 0xe6c39282290b1e 0xd4057865307a6) (w 0x1a0432e81df0d02 0x2bc01d86810cd6 0xee2fd814a806b 0x2f1c43387091a2d)) (q (w 0x8a63848b848297 0xe0a159c03d14e9 0x7b447e43558bce 0xe0e46b867886d3) (w 0xc8a1c9c11b095d 0x7240fc42298452 0x255c706894c83f3 0xf0e2118c86877f))))))) (q (q (q (q (q (q (w 0x254a1e6c40f190d 0xf4e53283ab0b82 0x2c2a01cc0390169 0xe76182839d07d2) (w 0x101650e8e0d14c9 0x1c9c45b8ac917b5 0x54c0b844098d0a 0xeac0728e98881f)) (q (w 0x136e27d886688f7 0x16a62dc85a9001d 0x30022f2c2d50cf1 0xa3c35245fb900e) (w 0x4e618981388c0b 0x1c9c45b8ac917b9 0xeb472a46998d0a 0x171c37a8b188d37))) (q (q (w 0x1b0e5ce88668d4b 0x34ea362c3ed1a85 0xc2c1a346d597d2 0xd2e1a084770696) (w 0x2ec23acc6c71c31 0x1df23bacbc91956 0x3c3c204477d8766 0x1f8e56486850abe)) (q (w 0x2e123ecc7d90169 0x19fa43cc727174a 0x1c14373862f0a4e 0x2c643a98b8f0dea) (w 0x2b6c45b88db102e 0x21ac33a86b10d5e 0x10fc3c3886510ce 0x1ce416a834108ee)))) (q (q (q (w 0x42c245467f87de 0x1b9e60d891c8917 0x14f42988c371dd9 0x10ae2158a708a7b) (w 0x277a3a9c68509ad 0xb5460d481799a2 0x22761498b8c910f 0x254a40bc8171391)) (q (w 0x732469ca1d0766 0x188428f80a7015a 0x2f4141809691b3 0x5413240c38186) (w 0x3d405a42658032 0x13fc2cc82648507 0x16bc2e1826491bf 0x16ac2de826491c3))) (q (q (w 0x246c5eb8a2491cb 0x248e424876c91eb 0x1eb44bc492795da 0x1360268b7a8f5b) (w 0x1f8445d890d10f1 0xeb439483211096 0x1da44248e548643 0xee458448498e52)) (q (w 0xde405a487981ca 0x250e56e8d4686f3 0x9c402549498cf6 0x2b3470286e31102) (w 0x2b6c45c88db09da 0x2404483890909f2 0x189439a89ad15d6 0x1d2c34286a90862))))) (q (q (q (q (w 0x9c631285ca8097 0xfd44ce8b4d1599 0x2f5c48d8acc89f3 0x3a4a2e5ca250802) (w 0x1a2c68a488187de 0x25760d48cda929b 0x25b618183ef1781 0xa6210fc499043d)) (q (w 0x246457589010a4e 0x189439a86a90d0a 0xa663a586b30e96 0x109a293c4831ae5) (w 0x1ace167868903e2 0x2a7a19ac2170669 0x2d235dc7a30d76 0xddc05a43cb8796))) (q (q (w 0xe561ca876092e7 0x2a7a3b0c8c119bd 0x26263de81c518e6 0x394405a88f51a99) (w 0x171c2f889e10802 0x199c4ed865513aa 0x271c4c4896b0f7a 0x19844e949999bc2)) (q (w 0x199c4ed8a49135f 0x37844e3898912d6 0x1d244d88aec9313 0x1a1439383030772) (w 0x11344e980b5196e 0x278466c866106ee 0x26642d989df1312 0x37844e3866713b6)))) (q (q (q (w 0x277a4ccc1c9128e 0x1aec4f085b31312 0x26262f589cf1332 0xa4632a85e70521) (w 0x36724c4c989153d 0x1cf410d8e5f195a 0x2bb41dc89229333 0x1a142df89471247)) (q (w 0x32e44e980b50606 0x169c3308377138e 0x1e9468489211a46 0x155c33389db0caa) (w 0x26244e8858b139e 0xa6456e89ac86ef 0x19844e989b18e4e 0x272c2c5837713c2))) (q (q (w 0x274432a89d513ae 0xdde33389db1312 0x25aa44bc8f5112d 0x278435488970da6) (w 0x16f42d58cb91a46 0x276c32a89d50aae 0x271c4c489d10cce 0x1ec472880b50512)) (q (w 0x34521bbc37713be 0x162c4e848f596c2 0xdde1bb89cf1312 0x17f456185151721) (w 0xddc2c789dc9313 0x28e05180b4936b 0x15a2301c6031d65 0x17ac54f49bf8e2a)))))) (q (q (q (q (q (w 0x27744e2c58d139e 0x26d64da89d106ee 0x16124f1c58f13a1 0x302c31749e5822a) (w 0x3cc69849e78d12 0x360c528889a93d3 0x15024f5c5570282 0x27822a0cc610b32)) (q (w 0x162469188f10986 0x396c0a089d31972 0x26d44e487330aae 0x27ac02a8d7e93db) (w 0x348c65c8c450912 0x30dc4e849ef8aae 0x27c602a84bf0b1e 0x27ac01786a31971))) (q (q (w 0x306452889f11136 0x27ae62285570afe 0x32942b389ed138d 0x262c2cc89eb091e) (w 0x3ec2ab857f0b8e 0x2d944f749eb988a 0x21f427b849a93db 0x279c4ef87e51d5a)) (q (w 0x326c4d789d7135a 0x383c027863b0436 0x235448d8bd7068e 0x153c6a68901116a) (w 0x15ac4e483ef0986 0x311407d8e470b8e 0x27843548735136a 0x277432a89d513da)))) (q (q (q (w 0x1e1a027c49313d6 0x15040cf83f51d8e 0x272408e883512d6 0x26d472385c7188a) (w 0x27b44f086a90dae 0x27ac4ee865513aa 0x150402789c68a83 0x34c261404f8926)) (q (w 0x39845d78865139e 0x370407a8947102e 0x1d8c0818881016a 0x67c21784010e72) (w 0x34c4da89c881a7 0x276c3428b2281a7 0x27240cf810307da 0x1cf44e986670e4e))) (q (q (w 0x205c4a3865513aa 0x278466c837d01ea 0x34c4da87630682 0x37146e040f58cc2) (w 0x273c05a85570bda 0x2774399858d1d26 0x2784081819f01ea 0x34c4da89c907da)) (q (w 0x27b413c80b481eb 0x39a44338b471caa 0x27244f080db1316 0xa0a069c0d3136a) (w 0x27243b18817075a 0x27440698d1a84f3 0x34e4da827901ea 0x3d63e08e311971))))) (q (q (q (q (w 0x1ffc3788adb092d 0x15063c280b4892f 0x24045b68adb1209 0x2cc43b688610e9a) (w 0x1b7c36e8259185a 0xccc220838d058a 0x148c39481b71372 0x153e39487da84b3)) (q (w 0x112c2e382590c25 0x20ec3f68089003a 0x78c220838d058a 0x56c2a788670666) (w 0x251c3ee88af02be 0x1ca42df8c011372 0x13744c589d71396 0x155c0a0827901b6))) (q (q (w 0x9661bb89c9036e 0x271c77b8e691be1 0x272421d83e3111e 0x12944f6438d86ee) (w 0x219456d867b13c2 0x370422585c7071a 0x6dc12c80b501ee 0x276c2ab814104f2)) (q (w 0x27544ef898b0cce 0x346c1bb89c90caa 0xe366ec886484b3 0x17e44b5899d07ea) (w 0x2dec71885c71972 0x1cd42ab83771392 0xe3231dc65513aa 0xe364ce83f50ba6)))) (q (q (q (w 0x37044e388810169 0xe344b5811b023a 0x275439a863b01f6 0x9e44e481b70caa) (w 0x2304567438d86ee 0x350c2a78b6d07c6 0x2d44a3873d0606 0x370424980f3138e)) (q (w 0x391c22580fb023a 0x262c3008b7b1c92 0x6dc06d865513aa 0x18ee1bb82791392) (w 0xb3c1f881790655 0xccc6c3844102b6 0x219c45587dd13b6 0x164c2a78c010cce))) (q (q (w 0x2d407989470b8a 0x33408f8dc11136 0x36c30689d71396 0xddc13c89c9036e) (w 0x18ec4b580d3138e 0x277c12c838d13c2 0x155c1c689e101ea 0x2d207ac25913be)) (q (w 0x5840c8417997e6 0x3d468d41618326 0x1f04170889a81eb 0x189c65c84a50eba) (w 0x396c691848f13da 0x306412c86550aae 0x199c4ed419381ea 0x274c393804b04b3)))))))) (q (q (q (q (q (q (w 0x15ac0c989e11cb6 0x19544ea89df13ae 0x12e07a83771392 0x2d207ac3130169) (w 0x1c245e0419397d6 0x1ca41d589950362 0xb8621282f884f3 0x34fc63a83b31655)) (q (w 0xcae1ea80b48627 0x2d2100c2010169 0xc6c18c41fb83f6 0xcde19b80b48633) (w 0x2d219dc33b0169 0x2adc05a438d956a 0xce619c80b487ab 0x2d21b6c36d0169))) (q (q (w 0xcf405a43c98792 0xcfe19f80b4867b 0x3e231dcab90169 0x3c405a40f98636) (w 0x3ae07580b481e3 0x2d2077c0ef0169 0xdd405a40f781ee 0x7f60fe80b486eb)) (q (w 0x2d21b5c36b0169 0xc4405a430f861e 0x80e10180b48623 0x2d2102c2050169) (w 0xc6c1be46dd95ce 0x83618d820c86fb 0x2d21eec31b07b9 0xf5c05a43d987b2)))) (q (q (q (w 0x1b7e5ea80b487af 0x2d23c2cbf10169 0x2edc05a46eb8dd6 0xf161e280b48fb7) (w 0x2d2430cba70169 0x324405a4881999a 0x24165f680b49137 0x2d21e3c3c70169)) (q (w 0x32c405a499d9976 0x279e69e80b4936b 0x2d24f5cd010169 0x355c05a48399072) (w 0x27c657280b493df 0x2d24f9cd370169 0x2bfc05a49f79b82 0x223e44780b493f3))) (q (q (w 0x2d2002c0050169 0x222c05a4147828e 0x27ee69980b49117 0x2d24fecb350169) (w 0x27d405a45bb8b76 0x28ee60880b493eb 0x2d2527cb3b0169 0x1c0405a4a539cf6)) (q (w 0x124624880b48e03 0x2d2093c1270169 0x393c05a46358c6a 0x5760ae80b494ab) (w 0x2d2365c31b0d95 0x224c05a4ab59b26 0x2ade59980b49127 0x2d223cc31b08f1))))) (q (q (q (q (w 0x2a6c05a4207840e 0x26a64d480b49537 0x110a4dbc9b70169 0x3be405a431b8636) (w 0x2ae65e880b48887 0x2d21a4c3490169 0x10e405a4abd9b0a 0x4e609c80b48873)) (q (w 0x2d205bc0b70169 0x79419e40b58eea 0x189435484ec8eeb 0x177c2ec84ca89db) (w 0x23c456d816a8997 0x23420b5c8f911b6 0x239255fc1190226 0x16fc1324ac3850a))) (q (q (w 0x198452c4ad58b5a 0x20cc1818d7715b3 0x273c4b9842f069e 0x3b143384ae386f6) (w 0x1e4a338c303069a 0x1a741428c9511be 0x1ec44d08a670eae 0xb2c037867091bf)) (q (w 0x2b0a120c2410486 0xbe46db84ff005a 0x36741668977050a 0x1cf44b983031342) (w 0x273c217834f042e 0x1ec432a8a5b06f6 0x1bdc31f402d94ce 0xe6c5fd83230d4e)))) (q (q (q (w 0x170446f869d1066 0x15545a388c514b2 0x299c016885310ae 0x1cf44b983031342) (w 0x273c217834f042e 0x1ec432a8a5b06f6 0xb2e2e08ae2805b 0x34217cc853168e)) (q (w 0xb2c4258bf50482 0xfe407f81071486 0xb417c8bab069a 0x25cc1818a3114ba) (w 0x10bc1a782170e7a 0x195452d837b139e 0x3440ed8ad8805b 0x212c45d802d14ca))) (q (q (w 0x296c1bd89cf12e6 0x19846a540ff8caa 0xb2e76488268483 0x2b620c6c0e70319) (w 0x297c41b86ad0132 0xf845188a5d0c46 0x63432a8a5b01a2 0x1ca4377837b139e)) (q (w 0xc0c07f802d14ca 0xb6217834f12e6 0x296c016853715b1 0x10bc1a789730caa) (w 0xdec120837b139e 0xfe4338402d92e6 0x2660f581e71756 0x1d1a07fc74b16d9)))))) (q (q (q (q (w 0xb14597418d805a 0x16c417842418436 0xe141c5827285e3 0x197c6c586e31196) (w 0x23e446d88f31592 0x1b6c4788adb1e1a 0x1d2c390872d0e86 0xfec201890e84e7)) (q (w 0xbe62ec85df0bc2 0xd3e00a800f1d29 0xf21c2c3b30901 0x16cc554438b8b66) (w 0x29321fdc38b07c3 0x284a27fc07518c2 0x7346df8875042e 0x24ec16b81951456))) (q (q (w 0x1ca443c46239546 0x11340878a13120a 0x19c27f86230826 0x1e4c28a83e3097e) (w 0x298c13286210f1e 0x14f438e87151cb6 0x39c42d2801b1336 0x193c54685b512c2)) (q (w 0x1234711866513ba 0x188e2d883fb0cc2 0x124403388b11275 0x13ec12388ad0406) (w 0x21a431b882b03ca 0xb54628868310ce 0x28ac26b83b30352 0x2774311861f0f56)))) (q (q (q (w 0x14f455189610cca 0x266c33085b50e32 0x6c2d2848d1c46 0x27c2101c5b107f6) (w 0x3943378251157a 0x318401b815f093e 0xde05e80c30102 0x12fa128cc5113b9)) (q (w 0x196428b8a8d0a4e 0xde4b08a81006e 0x94401b84f51275 0x241c43788131172) (w 0x16c4569876d121a 0x2a8c54086850e4e 0x28ac4b081a90766 0x1f8c43384f4806f))) (w 0x196412844918766 0xecc54087e310ce 0x27dca2b0352 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,77077913200372031916605492),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1966243),(15,2576153255606599785452628997480489),(16,14093884498194371043399),(19,32039854985043497856811029),(21,130868728892618215167950853),(22,1121513967912951894),(26,9372085506265330950256),(27,2765619113577603307547368594755863734089916536),(28,1026874047126208553),(29,77077101530108795473338518),(30,138555177050236),(34,10846928735012546469897),(37,9298280527665604337704),(38,9298127369541327487006),(39,968366286445273128),(40,80273342496881),(46,1035923583082487951),(48,7181353014),(49,114362363994247),(73,38388006981236198748946464),(76,51510160994871042077953842285075808293),(78,389300641935207681905832873525591345864708),(79,15503966423),(81,846777896961876020),(87,1013416031312355440),(90,633902376256387097212742672436),(91,76473450290564718335901748),(92,118210654445701),(97,515044717463179285298995593348),(99,15237582624166085443646),(100,38388006981236198614687776),(101,129660504112334830194294803),(103,8191075032088595030158),(104,16711688304),(105,6198777113834055598111),(106,67102393472023290514137230),(112,314474553079777614144354091049),(116,124259512238227),(117,86321663205428),(119,10000425012),(120,86321663090740),(122,12013690932),(123,10000310324),(124,702643465285042229),(126,1787965338030366724),(127,572025875709968413),(128,14352044306644888551455),(134,1396163717401862163),(135,1148524020670759074),(144,41210956487184877080956477596763193465),(146,117659959279767),(147,596755108134178579246958764084),(148,10920657160113913782293),(152,14093426709),(156,103365100068916),(160,14094540948),(161,4686036011202409586719),(163,122060220416052),(164,4503172830366779974592985813885070),(165,53337808919304938368753045164637028372),(166,623979815212817127169307402387),(169,102265185853586),(171,9445881521099398168751),(174,140754199961652),(176,67102393467518591308046478),(177,4686035992508765700127),(179,886461786547796974848522444832),(180,72845455256526777952116878),(181,113945944534690003400908848),(188,1121500773102043188),(189,20740316598281378493028230468547118406716635767372076351012868),(198,1153058408167383126),(201,1121499673590276148),(204,47189743978921096183509524786616369169),(206,10330316304961767612424),(209,1657386792661942317),(210,7261652348471514111895649844576359),(214,11806479192864883712017),(215,12987016787982039621649),(220,11806353092076122742801),(221,549710363957796167558068674705),(222,5192923331761462150471321870934178),(223,8301899612812734611484),(224,69520355904320177488322694),(227,1333127614860410897),(232,1148541614736023735),(233,13245334269153927553118),(234,11400619292548458135574),(235,1945623766689022012),(236,14429692037),(237,107599010140683813456879657),(238,38388006967746293205008432),(239,869295341517537332),(240,1261090910939283464),(241,1441214007528095761),(251,10773132750418941878276),(252,631421963886624947013768462493),(253,95119098552372),(254,92919806599220),(255,544968543952085025),(256,95118829854772),(257,9408920467411622330488),(258,125905155432500),(259,1148524020133584948),(260,17047003262),(261,1026915284316102788),(262,1026913085091250229),(264,2150098843603716459575852614696964),(266,1207024624592855044),(270,14093884494345342033979),(271,1416251145350903081435342660979653779625672743),(272,2150190453584585897409895756611588),(276,7708078258235046549356053585633300),(277,15237582624166085640254),(278,1040455772629491847),(279,8523251547150365376647),(280,1769950940997263366),(281,1035927981531660455),(282,1035923583082487942),(284,933473892936837304670130462761),(285,309519165997544756919495245870),(288,314470925933212746498435309600),(292,2941237),(293,311994441502579288907440308268),(296,792356584742105985792734625824),(299,1000352270494138392211066626080),(300,136900472864808),(301,1135012671898640540),(302,933442456733339537319280369696),(304,13208422764408774385702),(305,123709488251087),(306,131956026753228),(307,314474553374993101359086887006),(308,1080987620258488526),(309,314474553079768606944965091376),(310,102266259734690),(312,37783101291044111588532277),(313,314474553374970580062079631426),(315,8458074324795143364359369208864785),(316,37782510824075525559132180),(317,123159664599126),(318,130870204740245898366582796),(321,10537312308),(322,1153061709319626942),(323,139652406165625),(324,139104932602039),(328,9445881520549575532763),(331,277330607695589446404731625488),(332,519972560685215494413157337093200862167106),(333,1032480380771010931502919467053),(334,136354877857879),(335,19647332149671341664116744),(337,7674566190327676313649),(338,4686035998006323879967),(340,105016045478050),(341,4868293345967529398097962876371080),(342,6490886104587260233808294204416029),(345,138555176222816),(346,633902378470253128074651156566),(348,1017936126030790834),(352,9372080983420290474079),(356,139101174472756),(357,735367516901874501899172282409),(358,6288178391236706028203118634131497),(366,309521886338974384303875850260),(368,1153061707037728927),(369,869298643609600052),(370,72845455265533977341075592),(376,1148541615004631126),(377,118211594215559),(379,292188005152288925255614193705),(380,34712080154090341327987238398079206686231716421663),(381,292187098531873319065309487142),(382,1080969475564830864),(383,1144037465621446814),(389,262463237633895815541051154436),(390,38387896273771049448300582),(391,12282388532),(392,12550823988),(393,76170370343991461681528893),(394,77078282306397989200248994),(396,837769598262722613),(397,85771907293237),(399,1387141674136010772),(400,37782916814576383022219300),(403,309519165776233357734404456468),(404,1724940787072729168),(405,103915459944500),(406,1148549860804501616),(407,62569032400989367489888392),(408,38387453520386983515840553),(409,11806479210458210877493),(410,89464680079549716725309476),(411,846777896962129972),(412,846777896961998900),(413,828760198978109492),(414,846774597487591476),(415,846777896022474804),(418,1144034165945630846),(419,1396149973036613654),(420,828762947891413044),(421,6287839163020111044943508718927876),(423,981897982155931678),(425,945879886451055134942964211734),(426,1153061707440677054),(429,3800484176835083935785),(436,15385147566807593689129),(437,101717107875892),(438,136901614297140),(441,4686036011204020699244),(442,106115288604724),(443,136902151045160),(444,136901614182452),(446,864792845495894069),(447,138555176222807),(449,15348254081409558028336),(450,37783101313542316703875101),(451,11437512783995016241174),(452,77077913371531361771774111),(453,16711950460),(454,828757449729155124),(455,208915598770227),(457,1040449725516734599),(458,1144052860663316669),(459,981889732597473426),(460,93696104915636158239940630),(462,38387121307833780555612201),(463,262463238002875734110222065670),(468,14905446628856040955950),(471,8301967182756440096913),(478,15101182115),(479,564558692109422070631152033820),(480,38388007003754196415979542),(481,9408879910273146044591),(482,851275997957562420),(483,1139514621251829812),(484,106115557072948),(485,106115556941876),(486,8523265057949247488175),(487,14429618245),(488,38387564200849226951163935),(489,7895764957184844603445),(490,855785096552300596),(491,139100905906228),(492,139100905775156),(493,123709488029855),(494,1135012671898484789),(495,176480005750844),(496,136354542354552),(501,314470925933343350887830331423),(509,15100510328),(514,623986464415239727803475075113),(515,9408956492909435781240),(516,15385147569556372815908),(517,869299742987010207),(519,465521675725584822268471689356),(522,77078282130749906077515828),(526,1148522920622260386),(527,1148522919883980959),(531,287236245327382478658266857508),(532,15385147562956551528489),(533,131956429471856),(536,108505778346419773397311553),(540,633901773564405265465680855092),(542,1148541614467727558),(545,1031425481684066356),(546,38388006967746293205024816),(547,77077913330981370321977396),(549,999917325649092740),(555,89767428043307229095829545),(561,37783101291044110716018729),(564,4464643549974282149956),(565,72846082603469412171366536),(568,628941546683469021197246144553),(570,1612358493171146819),(571,1491011),(572,92370050850869),(573,4169419059958408093725),(574,896305396087570564),(575,14056927926662725967904),(576,37783101313542317979017248),(579,178125984538628),(581,117658347823127),(584,4612194980714980286481),(587,382519920603645035289997698139170039119934),(589,1468220762757849094),(597,999917328669073543),(598,1148557006153957487),(599,1040449725516660871),(600,68727463125021),(608,139104932602040),(609,15237582613718174720022),(610,131956495745110),(611,15053020595190753755202),(613,314468810017930061362114166815),(615,3456759802610970293228846919682433648594952196),(616,932334193106534532),(618,7748766889280406320438368174661726),(619,4612194984563271082013),(620,1876131),(621,1445724203889631268),(623,131955824656480),(628,15495751454661412421644),(630,7261909813400660793041611460886606),(631,77380661434356521609445582),(632,1116972980930379873),(633,7674566192526900969608),(634,11806479219254303629329),(636,38388006967746290789089311),(637,614088083364211418652346294301),(639,74961075553434672305348728),(641,38387564200851425773150249),(643,1148557008301383839),(644,14093884496544365289527),(645,69827377963068),(647,9408956494007470645368),(648,7932969247040450379935),(663,1896106156053831718),(667,3800484172986658922518),(672,3732404118460760487623551271870516),(673,127008492970199),(678,8855446084306689687696),(679,1878069768117198868),(682,93997782959210404992401449),(684,3984960646211910934569),(686,1720444884026351671),(687,15385147566807593812028),(688,131951194325124),(698,125732085710601214736392230),(699,13208364209366274596947),(700,287234733911821991750637264932),(708,206716307161189),(715,15827855906080488570906),(717,314473344338484013438461526078),(718,968375087236694163),(720,14430011413),(721,14094147717),(723,9445881515601102069975),(724,123708883837061),(731,131949516423254),(733,855784545856962612),(741,38388006967746290117943327),(744,108203214796074095909134377),(746,2576128491667288936085707345477676),(752,2150173131189928875084353894891550),(753,136352327540800),(754,111225787599531549271793705),(756,9150598493085333971064),(757,15101255887),(765,1265580218794811412),(769,77076658808251026444042385),(770,1135037413527748797),(771,7727890247903576009709022910128169),(772,120410952949910),(773,544968543952085012),(775,9408979014205570556066),(778,487303957775049238012145820516508590522412),(787,15436906723),(788,96718677764131257546350633),(789,123159664599136),(790,13208765037980454543458),(794,77078356174431381487894580),(797,6936804526965497307188),(802,1135039063399170237),(803,13208868674098198011987),(804,131951932645510),(805,139654150996065),(806,37783101291044111051563044),(808,1062975421309026341),(811,31133566403653505653219348),(813,314471832996706020120186093616),(825,9408965514402341593247),(827,12986944721041146249247),(828,13577366650333441073200),(829,14093884498193834369118),(830,572025880273731646),(831,2576145824641596676777217221795872),(832,16107708528),(841,314474553079777614144353992736),(842,4612235486722341052457),(843,886432171444096445264750764070),(844,1878069771674361924),(845,11363757335096324431892),(847,1135039063399366860),(848,38387896273771052065546287),(849,1004416529646256264),(850,14094316844857841688631),(857,287236245327359959558202499117),(859,4686035998005652791327),(860,13503584177088541343790),(861,9408960997605420302376),(862,572025875709853725),(865,1445724208050896956),(866,292173496529775496914872295446),(869,702644564997996597),(871,1144046262788341934),(872,108505778314892924187762710),(873,118211594543263),(874,10957928991866080493604),(877,13909408048608418078797),(878,16845414452),(879,846777897297674292),(880,440756830163169145189180882972),(883,96719821601908401537155088),(884,1148554809277931665),(885,6789226065278165745716),(886,114362497958021),(887,11363757363134139375652),(892,1387154319325175837),(895,1080985970789310621),(896,3456929961077072285345394696245677665022279702),(901,1144037465621373086),(903,11437553347727475490847),(904,128150638416193211930918962),(909,77380661380303427321823394),(935,519972560543226244764445460867938014035999),(937,4612194980714980384797),(938,32039854985043497856811012),(940,9445881510652964102334),(944,15348263088608343007302),(946,169882667630708),(950,208915598770236),(952,1148557009375387855),(953,13825712261),(954,846774596413063205),(958,37783101282017119312281629),(962,1121499673590530100),(963,38387453479834795660148768),(965,1153045214363517088),(966,77380144655275139454468148),(973,13208364209366676987945),(974,1157565308946088000),(976,1855518784765689888),(982,554644894855761138465722785845),(983,309521584181342465947833983005),(985,1157564208629153856),(987,60819442221795472521890746632105213990),(988,139654150996088),(989,6936696433976968110220),(992,140202431144086),(994,1144037465621381278),(997,139652339056761),(998,1396185707164516383),(999,1022563257273840241868556894227),(1000,1787965337157812228),(1001,136355548889175),(1002,1823994134176776196),(1003,1842008532686258180),(1004,84672462872628),(1005,9334881264244320411700),(1006,3514653),(1007,1751958533056086060),(1008,3547445),(1009,1878069771674361916),(1010,1769972931565568044),(1011,19948751844240868136501252),(1012,3252489),(1014,3318029),(1015,3350797),(1017,108203546837467422882455593),(1018,1040449724644516002),(1019,1387177408263913501),(1020,314470925933374897526839713823),(1021,15369691157),(1022,14352044320389790793794),(1025,3449113),(1027,3514649),(1028,3547417),(1029,1724914395572043808),(1030,3318043),(1031,106115288719412),(1032,8228180210862131421317),(1033,3547421),(1034,3383583),(1035,9298023796647515365416),(1036,3514655),(1037,3547423),(1039,262460819671553603842240454660),(1040,1008926177124515936),(1041,136904298733752),(1042,3252519),(1046,138554573168781),(1048,3547433),(1049,963856087936049173),(1050,1080982120351064196),(1051,1783483730447679532),(1052,74960485212600413229056052),(1053,1819512527466643500),(1054,136355549814896),(1055,126035018231867610875183154),(1056,127243944051482240049889330),(1059,38388007003783337030885405),(1060,37783433354932895636430868),(1063,14056905428455328612372),(1064,15385120549605124513812),(1066,123314603042287727034376258),(1069,314474553079777626238512054303),(1070,1148554258851012728),(1071,4612140917726900461600),(1072,1121496923536261172),(1073,126458199482487),(1078,1697926886896574565),(1079,3547457),(1080,3252549),(1083,2576145827361901163364765198000159),(1085,11437445232199360462895),(1087,3252569),(1088,1148524020133707828),(1089,25994783133581884581265412),(1090,572025880273887333),(1091,11806479219254303727645),(1092,14610298737421724516418),(1093,14429495348),(1094,3318105),(1095,1121500773101920308),(1097,13154541620),(1098,2810177),(1099,4685968444011242233887),(1100,114852565098911132782436397),(1101,846777894210412596),(1102,348491517656604999445188895271806561411212),(1103,11474446833129337110566),(1104,1134987379439861884),(1105,1711436585461194781),(1106,1143994578694602878),(1107,421967749342159459622661963987299036446724),(1110,1333127614860394513),(1111,3514721),(1115,3416421),(1116,3449189),(1117,3481957),(1119,15385147569556372758569),(1121,3449191),(1122,3481959),(1123,1711436585126109275),(1127,11363649242107862032389),(1128,963850593599782998),(1129,7896071240446439505981),(1132,42540123635743097766670349649155686535),(1133,3481969),(1134,13134644798061365723197),(1136,139104328728733),(1137,124826092412252981700476978),(1138,16980508878),(1139,1008886589873487968),(1140,178125984538633),(1141,657604719426961424),(1142,38388006967746293204910118),(1143,38388006967746293205008422),(1146,33615953909756782696645977944067175188302676811820),(1147,279804976653788186214161260582),(1150,1878069771338817572),(1151,4422080338314117699579800034803847),(1153,911200947159412255368883830832),(1154,828760199582089268),(1160,15385071001762416369684),(1164,1711436586065731685),(1167,86871082803233),(1168,140204444229815),(1169,563009330606391325),(1171,4612172440176049930269),(1173,911196412728114770315097800769),(1174,36574359997397222918848544),(1179,14020088509751603200059),(1182,33854018585804027250196524),(1185,14130777986341253455932),(1188,38388006967746293205286972),(1190,172884213875453066930966378404622432133164),(1191,17114521807),(1192,15385039458423552778281),(1198,85771571175457),(1203,1711437685778194461),(1206,314471831225602389870454767636),(1208,7121262956101197283358),(1209,136902151184436),(1210,711649014467035166),(1215,732933046702085116059212627976),(1220,9445881522746920943823),(1222,14021128846212858257453),(1223,123158187925568),(1224,38388006751549868504162336),(1225,93091014645392451370721300),(1226,37783433390982034291671069),(1227,1148522920622260288),(1228,34155954874775461760983071),(1229,15369142419),(1230,828762948495392820),(1231,4685968444011913281567),(1233,36574359767707044047749149),(1235,36574285980734597969993757),(1236,8449478085502699847732),(1237,711654507393851420),(1238,1711437685778686053),(1239,136900472766504),(1240,2576175538829649066693219771400258),(1241,11363649248705133256724),(1242,8449437545956878884916),(1243,7084378487251285475380),(1244,4612208498110932295712),(1246,1116968032187777040),(1247,16845930644),(1248,9150242661430939549736),(1249,981902929958592674),(1250,123706333405224),(1254,419247152002633912475140212972383449022470),(1260,14020088509751603241019),(1265,123156577591336),(1266,999917328065093779),(1267,869299193969295412),(1268,756691059061342248),(1269,869298094457782324),(1270,1148536115768393768),(1271,869298094457651252),(1272,14093951028),(1273,58337607596433072041746484),(1274,9371774752391269875764),(1275,756686660007526440),(1276,6789203555527171481652),(1277,1121496923536334900),(1278,896305396288897076),(1280,13208620922791908884550),(1281,1117012568181407864),(1287,6247616059698610531864942471454761),(1292,140204713124024),(1293,35062833720461608985370629),(1298,1396185707164639263),(1299,14093884494344268242975),(1305,100615985537171),(1307,4612194980714644938793),(1309,475426708082676179631124676660),(1310,140202833797270),(1311,138555176222820),(1312,10920963408737201324040),(1314,9445746393866908999839),(1315,1612420616517640259),(1316,38388006967745192753815583),(1318,1116972980930379896),(1319,631407152995700067127346233396),(1320,118210788761747),(1321,1040435979809529908),(1322,7121226931706654785588),(1327,14610330271413866733609),(1335,14610298723676822274079),(1341,1080969473349263401),(1342,1010270297401675909507230244912),(1348,104465954168995),(1354,11363433064927097757716),(1356,9445881521098123124919),(1357,1148554809278128180),(1358,13208364209364596613161),(1359,123708883927080),(1360,4686022490505305563183),(1367,11806208974138932191261),(1368,11806479192864413949969),(1369,120410953367750),(1370,68915560921586090655121460),(1371,103366442246196),(1372,58337423106472138188800052),(1373,1139528916916560034),(1375,7896030709700805820502),(1376,11474446838078146068542),(1378,3383607),(1379,14093884498192760234015),(1380,3416445),(1381,1148522920622260345),(1382,14093884498193834369086),(1383,886442145340542829721786572870),(1384,1153061708313116883),(1385,136354543026296),(1386,16107815069),(1387,11437512784544503603222),(1388,136903559774294),(1389,3383679),(1390,3137917),(1391,38388006981248293578178591),(1392,123709488226454),(1396,4686036011203685048382),(1398,1387177408264028189),(1399,1157562001754161216),(1400,16980230240),(1402,1148541613930717359),(1403,9150310206077084893214),(1404,3121473),(1405,139103120842914),(1406,1148548761762881695),(1408,20771662180299868307491892001707434025),(1409,7674638256168252850309),(1410,1148540514217484384),(1411,9445881521097653362847),(1412,35062058781549237465686036),(1413,250083535267882063511752671273),(1414,160950945671151468505186172948),(1415,127008023134358),(1417,13208377720165559361615),(1418,122060220391559),(1419,140202162249863),(1421,36876517584271886373928979),(1422,1607818055877165076),(1423,11474167580812160262173),(1424,6420241645857945133211),(1426,11363739315200122454036),(1427,13134545706772720951337),(1428,981897982155554918),(1429,981897982156210240),(1430,9150553421901131186296),(1432,262470492037476332793191841836),(1436,968383332164452484),(1438,36574359997397223053164576),(1439,855785096552300691),(1440,1823994134915096582),(1441,139654620700759),(1442,105015844151461),(1443,3416373),(1444,4612172442924493283345),(1445,1333122117302255623),(1447,38388006850631808615448607),(1448,14093884498194169970782),(1451,886396201694690895436865437737),(1452,72846562295392469364818062),(1454,3383655),(1455,1391629878520086536),(1456,13577312605488041173069),(1457,945851176566060885467527635054),(1458,140202431144134),(1460,255035295425001063863829135382),(1461,5192774759006483017719016221106277),(1462,563017027187785757),(1464,1391681012522451004),(1465,37783433390961692521037844),(1466,279804976653788186213557207060),(1467,1711437685778710588),(1468,881482829618542753614930550825),(1469,14899929238),(1470,1396151622304055327),(1471,11437512783995016241190),(1472,8191322758107861598354),(1473,2531625),(1476,1711436585662898236),(1477,1391682112235405372),(1479,279807395833728110513388732462),(1480,1153061709319880926),(1486,1878069772278464572),(1487,117659958976631),(1488,11363716799950899028004),(1489,15385147574505182167100),(1492,11806488200064608370720),(1494,11437553318590417379366),(1495,4686035992508765798431),(1497,14094442945647475408958),(1498,10920927384338698674214),(1501,8855464076159572877366),(1502,136353804632183),(1503,107598678076771388835110957),(1504,287221736446443471758726266900),(1505,633902377326298265033976938658),(1506,309521886338974364513270726688),(1509,9445881507353287975057),(1513,14020088513050675093573),(1515,3547447),(1516,139654687866980),(1520,138003139313814),(1523,89464680070542517336350758),(1530,3481897),(1531,2576153250165031468994611160285204),(1532,1720444882952634419),(1534,100066162040855),(1535,9408965514403012599967),(1536,1927609364018274324),(1537,137454121574547),(1538,1085473625552068770),(1539,13023973340269412933726),(1540,138553766912117),(1542,14020088513050473570349),(1543,7084252354570109820981),(1545,19647332212727234408218646),(1547,1139528915506970783),(1548,14430011540),(1549,1441220604597764125),(1550,14093884498192089227295),(1551,9150553435095270719608),(1552,38388006981262589779812432),(1554,15237582629114894729310),(1556,9224389965832101765303),(1557,14093884496544566927454),(1558,2150128559605231334346751075393563),(1559,314474553264290115618882584624),(1561,3137895),(1562,117658348609669),(1565,126456051982423),(1566,13171538285660035973180),(1567,38388006967746293205286953),(1568,122060220211335),(1569,118210789040275),(1570,14430027926),(1572,13208332683068297371689),(1575,7010591510957521100935),(1576,11806425149670160670752),(1577,202326246514736),(1581,292188005484523999757662027814),(1583,172884213875445638383925584918761343156265),(1584,114362498031749),(1586,2576138397605860767789380566040598),(1587,1720444884026613847),(1589,13208422764408774385734),(1590,37783433323428588294578205),(1591,981897982156128310),(1594,1135026966690889852),(1597,819742003734659205),(1598,37783433354955436497272868),(1600,3023129),(1601,7932901679850289528979),(1605,9408708773487305965734),(1607,13134969053386245947428),(1609,1400645875143065608),(1611,38388006967746293205090369),(1612,9150454357554480742416),(1615,139104932864184),(1616,38388006981262590115184688),(1618,7932987261437885997188),(1619,15385147574504980783164),(1626,860288145685758111),(1627,9408965514402811355326),(1634,13577375657532561612848),(1636,13208400238163696074790),(1637,1711436585125814325),(1641,6494006103054195196039),(1642,8855464055267173736489),(1643,14905446628855839596585),(1646,7932969247590541836447),(1647,13208440776058035019846),(1649,1080969466973855761),(1651,114362363740231),(1652,9297978754048064987190),(1654,9298194926832661831741),(1655,93701196901639459355156502),(1657,14093884498192089202719),(1660,14093884496544566927422),(1663,4612235513113841639501),(1665,131957302001836),(1667,122408425186410819356295234),(1668,140204444229816),(1669,13134644792563942072388),(1670,1148557007630377119),(1672,342311506240749574),(1673,108203214751036998244818985),(1676,936862535100989575),(1677,117659019255848),(1680,31133566412661804285370376),(1681,140202162667727),(1682,1148557008100139198),(1683,139104865599608),(1684,1148557009845149816),(1685,127008492937426),(1686,9150589481488032718968),(1687,9335169512214403211384),(1693,13134644792563807584292),(1695,981897982155915292),(1697,292173496603584993957834391574),(1698,11437512784544503578655),(1699,14020097521898996146236),(1700,115758115495227372037423126),(1701,8412679160296561352741),(1702,14093884491596093440062),(1703,76775054691294902970728598),(1704,208915598835819),(1705,118211594150023),(1706,1711436585662636061),(1708,139654956302364),(1710,1022632168554671294810721402902),(1711,9150584977886995742750),(1718,122060220588179),(1720,178126320082948),(1721,13134604257418516668484),(1723,11363649242107862130708),(1724,11363757365882650009629),(1725,8228216230858358964254),(1729,115462479855749),(1731,11806479192865621934111),(1734,1333121018260430853),(1735,13208413752811003355174),(1736,140202162446495),(1738,1265537886321950728),(1740,118207567093831),(1742,11437512780695877238815),(1744,9298167939327006572692),(1745,8191075032088662097983),(1746,13208332681418425950249),(1747,11474446838078146199614),(1748,72845418376549429549342860),(1749,52896666541324006669254792),(1750,8264965591174996852832),(1752,12064648055249806393410),(1753,6752265023136403062824),(1754,21104029996757999467943174895263260718),(1758,614081130122138649675026276472),(1761,74961592138865116760277112),(1762,122060220809351),(1763,33249260523575288627798024),(1764,118211594346631),(1765,114362968227976),(1766,9408956502805039865976),(1768,74961333834901890245099640),(1769,287233222680611878381157646344),(1770,1139548711078707320),(1771,38388006981236198748717085),(1773,69520245219352135872135336),(1775,1400637077774827528),(1776,136904298733751),(1777,945882908765622199109221318703),(1778,9150409306713055330424),(1781,342311508388257798),(1782,255035295425001063863829135368),(1786,38388006981236198278955037),(1787,38387896287284599861264464),(1788,1035925232349929606),(1793,118210789040263),(1794,13134604257418516668452),(1797,36574359997387875794845704),(1798,4612194980714980483113),(1799,1396180210076278806),(1800,55314223014629288371585052),(1805,9445881516150522241214),(1806,77380144848943670346776751),(1809,15369650324),(1810,228706539716724),(1814,14094316844858177626215),(1815,2924853),(1816,118211594543254),(1820,14093884498192558989367),(1821,614081130122143145027645145104),(1822,14093884494345342009395),(1823,11437445230550093045801),(1824,68009752068149049088393352),(1826,11437445230550092947487),(1827,14899929286),(1828,14899929223),(1829,2393557084698662332589892580884502),(1833,13245334237813953413158),(1834,11363757332347545362452),(1835,4665444488107986224187216522969223),(1836,93091568047714663261249556),(1837,15369691284),(1838,138003609215111),(1839,13208377720165357772847),(1840,1441187619047702557),(1841,1441220604597878813),(1844,1441187618913443871),(1845,11363649245956354154516),(1846,15503909014),(1847,1657386792527716400),(1848,9408956494009484279928),(1849,4685909879623765975069),(1850,15385327715191205191781),(1854,7637744768021773295752),(1857,136901412290614),(1858,15089914069593136472110),(1859,2150190453584401461496005454520324),(1861,1441205211435089968),(1862,1080995317645164711),(1863,8301791526421677801502),(1865,309520675531379683284700364822),(1869,14093884498194371297374),(1870,206716575621238),(1871,1130507972356915350),(1872,51177428023221085793878941840464576518),(1873,136354542321692),(1874,139104864895072),(1875,139103254085660),(1877,139104864895063),(1878,139102046715944),(1879,140754200043703),(1880,101167352012950),(1883,136354475212887),(1885,419248979691214774351046960173838067990534),(1886,507587455961990950708201242668),(1887,136349911539740),(1891,756683909819277361),(1894,1144019320927789214),(1898,13135149197371475009572),(1899,62871780292670594393186440),(1900,1008926177124458592),(1901,4543700508048247943509575008264255),(1904,67103020796430335752749201),(1905,124826276857168573564903465),(1906,1008892084880941089),(1908,1062975420302393508),(1909,14093884491596093415511),(1911,124826276857168574034927678),(1912,132505782591621),(1913,932353987671367816),(1914,628943061603883831368224251945),(1915,9371765736939972976680),(1918,37783470270965980770877486),(1919,633893309312767021187264168093),(1920,963857191810539654),(1922,1441187618913329169),(1926,572025880273862718),(1928,118211594076297),(1931,1139516820946182196),(1932,4612194980714175078429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35cc45d89090ed9 0xecc34287270a2f 0x145456885688a4f 0x149c24184bf0c3e) (w 0xdc27d8a8d15a6 0x2a042d88e711546 0xfec51589610406 0x9443f18866806f)) (q (w 0x13d2128ca8100fa 0x1a14128893b07be 0x25840d483b31502 0x14c456942519456) (w 0x2a8c1018251006e 0x66201bc5b507f6 0x39541fe884d0fba 0x6661dc80e51612))) (q (q (w 0x2a3438b87750af1 0x22b2128c7590f26 0x114414981e50daa 0x277416b8251021e) (w 0x2a5c0cc8a5505c6 0x2a0434287271496 0x24ec57a84f70f56 0xee44f742518396)) (q (w 0x22ec484876f0736 0x1d643a48a8d1ae6 0x94450984131532 0x1a14241848f012a) (w 0x14c431081cb12c2 0x1c9c56985eb14c6 0x16c473885b51502 0x295433742518f56)))) (q (q (q (w 0x1e3c50986c70332 0x298c12889bf1532 0x1d8c34f801b0bd6 0x25845518a4b152e) (w 0x24ec57a84f70b6a 0x2b4c29886210396 0x2a04393850f1306 0xdc2d88e710f56)) (q (w 0x158201bc20307f6 0x123c25d80d900ca 0x26fc28a851d029e 0x1e5438a87170ebe) (w 0x2bd42268233196e 0x18843a3866d0caa 0x9942f885b50a62 0x1963d185b10522))) (q (q (w 0x3663af83110e3d 0x236405386cd1cad 0x3640a787d90ac2 0x123c2b184b30976) (w 0x14c431085b5039a 0x1d42b040a78be2 0x2b4428a8c61097e 0x29c2b48893029f)) (q (w 0x494032837d039a 0x17ac3a3866d0caa 0x17c42da85310c42 0x1e8c2d8829104ca) (w 0x24a43be892480cb 0x371c51140a79266 0x4963428ce309ae 0x4947478ec71691))))) (q (q (q (q (w 0x37b451041258d0a 0x4944e98a7919aa 0x27fa092c195014e 0x271c0cccbbb09ae) (w 0x3b1c6f64125824a 0x6fc4a5894712b2 0x371a092c195024a 0x2a2c508893919c6)) (q (w 0x19c09289db14fe 0x1a9c28a83e3097e 0x15a44df8ad10f26 0x14c4310866d0caa) (w 0xa4413285f10b6a 0x5ea092c7a30b62 0x15bc413849903de 0x1c41228d211ba6))) (q (q (w 0x42c6718727042e 0x2a2c5498a111272 0x11dc53089db14fe 0x288427a893282f7) (w 0x22dc4358d0b12ae 0x85c122882917ea 0x25643be8a22837f 0x29c48e41ef94f2)) (q (w 0x6fc0cc894a814f 0x6660f78a7b00e2 0x1a6476388670359 0x66474789d3128e) (w 0x494241817b014e 0x1940b981c50dd2 0x19b432a86270ef6 0x6542da85eb09ee)))) (q (q (q (w 0x9942f885310c42 0x1962d887a30522 0x1b3404a820d1139 0x10944df8795091e) (w 0x6c0e682fd17fe 0x16d429886210cda 0x16c414882650be2 0x2563d1815d1bc2)) (q (w 0x274c4e48527128d 0x153c43340a793aa 0x7b463e412598a2 0x3940928a210d0a) (w 0x29e05383bf0772 0x2c9c0bdce2f0fed 0x29fc545895f03da 0x30a43c9419993b6))) (q (q (w 0x158c0cc80a70e92 0x53a053c6270906 0x25405385690ab6 0x1946f0815d07ba) (w 0x14c431085b5032a 0x1d1c14882650be2 0xdc32a87a30cda 0x1d8c2d882030d3e)) (q (w 0x14c4134403787f6 0x2565278a5280cb 0x6cc16c814b03c5 0x132456940a7875a) (w 0x1ca418783668297 0x85c649834c829f 0x66637986fb0216 0x36c4c18105026d)))))) (q (q (q (q (q (w 0x21a401b84251006 0x6cc349843f1556 0x53c1f189a91456 0x2a3453181991426) (w 0x19944ee82d70c9e 0x53e4dd87290dae 0x53c0a58ae11405 0x19c27f80551276)) (q (w 0x18c3948893097e 0x169436b8065091a 0x6664168ee88297 0x81407b803f0ad2) (w 0x38ea01fc893149a 0x9820d6c5210a56 0x162c53141bf8dfa 0x80e5b88e5483df))) (q (q (w 0x18f428081350c25 0x1c1477e85230d56 0x1cf4525876b0eda 0x180455542058e52) (w 0x260c4b0867b0dfe 0x4dc0d081ab0c22 0x24341a6821b040a 0x2d7456d8807115e)) (q (w 0x211442687e1158a 0x1b5c39e83031caa 0x2aac6918ad4840b 0x2a043f189130532) (w 0x3944b085571cb6 0x2a5c36b820501b6 0x83653187291496 0x36c2119c66b13b9)))) (q (q (q (w 0x5fc2768b61027e 0x245c40d88c311b6 0x3534354891b122a 0x8cc5518659151a) (w 0x292c54b803913ba 0x100454081ab0e72 0x1f9a128c4f70206 0x6041da8043013a)) (q (w 0x35dc4678323026e 0x4ec5a388071032 0x2894725885310b2 0x944181872b01ca) (w 0x260c3e284010206 0x1dec2e38a4b152e 0x25840d5860d0e72 0x10e5318e5b1502))) (q (q (w 0x155c02181411a59 0x85c119404394c6 0x1cf41068d9d1546 0x19c25f84a3151a) (w 0x18044c18103026e 0x201c48689671556 0x211442687e1158a 0x298c18183b915da)) (q (w 0x154622420d8356 0x293425284bf0467 0x2aa410680ef1116 0x36c53185bd09d6) (w 0x2b14722420d8ace 0x39b409b8a8d0ffe 0x26ec26889c100aa 0x2892128c0670206))))) (q (q (q (q (w 0xbc12880ef1bbe 0x12fc200810300ce 0x270c55589830a1a 0x8342038d2d1406) (w 0x298c4dd80db0ace 0x101a106c1ab0b32 0x8340218aab0282 0x10e4b08a630aae)) (q (w 0x8362cc84eb1405 0x1ca45a38ac90451 0xeac38489268453 0x2a8c27c8aaa84a3) (w 0x28ac4c18a8d075a 0x1b5c13242619552 0x153c47942699652 0x3941dc82938e86))) (q (q (w 0xbf624d8da48533 0x16942ab82630031 0x1a0451443dd8b62 0x155c131826487bf) (w 0xd3a131c5b10b4a 0x31bc52282170f9a 0x1dac18981210f7e 0x23ec4798bd71592)) (q (w 0x19ac3a58a9f0e86 0x11f4390843d068a 0xef40078c750e5e 0x17ac5698269002a) (w 0xf7413185450cce 0x16cc2d285b10b6a 0x1e9c5e541218aae 0x9a613a8bbe84c7)))) (q (q (q (w 0x1a646aa8029103d 0x9d63428ac911fa 0x305a189c1211409 0x48450f4345934a) (w 0x16c42d28b2a869f 0xf760f38a40877b 0x10f618183ab1a85 0x254a1e9c3ad07a5)) (q (w 0xfbc281447d8b6a 0x17044198b748967 0x250c56643d387a6 0x1c2472981be89a3) (w 0x6fa27cc3ef061a 0x13ee42b830d118a 0x14061f78bad0d52 0xc3610b83ef0619))) (q (q (w 0x140e531802d1a11 0x2d5a287ca1914cd 0x13ec71f451d87ca 0x19ac53044fb842e) (w 0xb3417887948a4f 0x296c2c488fb17ae 0x19743298a5714b2 0x28145cf87a90b1e)) (q (w 0xad453242cd939e 0x1d0c2c4872114b2 0x1e6c32e8a58856b 0x296c15a88f116ba) (w 0x295c16686530d4e 0x28145cf87a90b1e 0x298450e8527139e 0x2874057827a856b))))))) (q (q (q (q (q (q (w 0xad650e8503056a 0x1da2093c1c5024d 0xee450a42cd8e12 0x6c409242f19296) (w 0x140e27585c48363 0x6e20d8c3b90361 0x174400144db89b6 0xc8c0f381eb0e1a)) (q (w 0xee42a74003863e 0x85c0888c1283cf 0x149e29a8d188223 0x28120bac175026d) (w 0x55a245cbfd0916 0x3a8c53941578f52 0x14c651581b70352 0x66229ec5b514e5))) (q (q (w 0x2f41778e2308f2 0x1e4581803f09e6 0x3a940ca848d0012 0x19742d280650a62) (w 0x24ec5398ad30156 0x25840cb8983034e 0x33c4cd40bd8a7a 0x2f406180750ac2)) (q (w 0x16c456985e90156 0x65c0d389831276 0x1694032853d12c2 0x2f60ca865d14e6) (w 0x149a067c0ed1335 0x13fc25f419980ea 0x2ac6de81490a26 0x13640678ad50a6a)))) (q (q (q (w 0x14c40ca865d091a 0x6844c181b51276 0x2f605e81ab12c2 0x5265398e5b03dd) (w 0x172c55541b58b6a 0x298c6e4894f1426 0x2934327858b151a 0x6d42b2828301e6)) (q (w 0x17045398aa9019e 0x260c32e8aa30b6a 0x14340b2818a85df 0xadc20c86ce82cb) (w 0x3ada0b0c51f02c2 0x193c53181610be6 0x2b4264865d1ba2 0x3b40798a4d0942))) (q (q (w 0x2934056805502ca 0x6d417780ed01e6 0x4920b0c65d15aa 0x27042e08aa9075a) (w 0x33c71185a301b6 0x2f432e8aa30e32 0x194426d41659456 0x13fc240893b0d06)) (q (w 0x12f433284b913ba 0x17045398aa9075a 0x1974551848d0b6a 0x33c0b28a2b017a) (w 0x59414181b482cb 0x5840e4814882cb 0x5940b0816d02ca 0x155c0668f108293))))) (q (q (q (q (w 0x5862c58a631cb6 0x372462080431425 0x155c01781610ac2 0x19742c58a631cb6) (w 0x365409b41618292 0x2aaa0b2c10b042e 0x15cc515867b1102 0x201c435813709ea)) (q (w 0x209c4178bf515b6 0x26a4407836482db 0x219c77e8b9c836b 0x84c55883b3070a) (w 0x13dc0a7816d048a 0x292c2d98ad31552 0x6d4515814912c2 0x2a8c16b81651426))) (q (q (w 0x2f4033864f151a 0x484531865d09b2 0x15c49d816114e6 0x27042b0807500aa) (w 0x52406d802f01f2 0xee4001414f8cba 0x26a43f088c301ca 0x2b34515891b122a)) (q (w 0x52c1b383e30d26 0x292c020805500ae 0x3940f3416d952e 0x1914662833d11ae) (w 0x253215bc6370d06 0x228c3b38acd18ce 0x5b45648adb1426 0x158441488270296)))) (q (q (q (w 0xadc0f28031115a 0x13fc354893b05ae 0x199425c8a8d13ba 0x1c6427b874b0c9e) (w 0x2aa45558b430e3a 0x16cc01b8e2304ca 0x123426c814f0b62 0x2f454b8a4b1546)) (q (w 0x1694032814912c2 0x29cc0908a630cba 0x15cc33d414b82c2 0x153c4038913026e) (w 0x199403f414f9802 0x52c008800b0166 0x39c43d5862080ff 0x5b40a78aaa82db))) (q (q (w 0x26f40928a2b0396 0x2f4551807f1276 0x19742d2806500ce 0x3942d8812114c6) (w 0x25842d98aa90772 0x12340a588930292 0x2a3203fc16114e6 0x1fe03f81498c9e)) (q (w 0x15fa0a5c83513cd 0x3bc2b040438086 0x53e32e8e5b1116 0x16cc56984a1007d) (w 0x19742d28065097e 0x3adc01fc07f091a 0xa0c0218a1282c3 0x155c0a784a51b92)))))) (q (q (q (q (q (w 0x29cc0b08a631cb6 0x84c4e6403f807e 0x243432187e10432 0x1d2c2a7876b1182) (w 0x10e1dc87290d52 0xf8c2098b091425 0x10c55587ab0f2a 0x1ca41dc81251456)) (q (w 0x2aa4289851501ca 0x16d42d98ad312c2 0x124c546829d13ba 0x12fc531864f0cca) (w 0x29cc2d2812100ca 0x292c32e8aa3091a 0xfc03f80bd152e 0x1f8456781d682c3))) (q (q (w 0x1ac50980030826 0x2dec07d8137040a 0xe3948a971496 0x1db43b586d918d5) (w 0x2a540f5808880d7 0x1ac48687e10fee 0x260c09f88550fde 0x18040d7861309ba)) (q (w 0x1ca400185c7080e 0x1f740af815b1182 0x298c0d88a2b1802 0x79c45588010b16) (w 0x27745258a9701ca 0x12fc5b285028007 0x128c0018a8c80d7 0x162c531806b0926)))) (q (q (q (w 0x2aa425881550c1a 0x1974551848d0cca 0x58401f807f017a 0x2b544a781ee8007) (w 0x1974001806b92c2 0xcbc49d400382c2 0x1aa044c2bd05ae 0x58432e80030772)) (q (w 0x30ba001c03f1552 0x374429089830ba6 0x5bc07984bf0112 0x162c5318e5b093a) (w 0x193c54687350d52 0x1fc551848d13ba 0xc5558aa902c2 0x1ae2df865d15aa))) (q (q (w 0x9845318d2d0dfd 0x193c332806b0b16 0x58401f865d0b7e 0x174c6af406b8006) (w 0x162c33d8a630b8e 0x2b6c72a8a130292 0x259c48689010fc2 0x1ac4b080e50772)) (q (w 0x197455180031556 0xe5548161007e 0x3ec3728c81026d 0x1614354807105ae) (w 0x143454689dd1276 0x193c33285210a6a 0x253c24e8aab097e 0x123472d80db1a4e))))) (q (q (q (q (w 0x1fc05e865d1546 0x5840f7806b8006 0x2261b6863480ff 0x2f61ea84431b65) (w 0x278a0a4c7a71c35 0x174c5134155938a 0x5b63928e5882c3 0x16f44c58abb13d9)) (q (w 0x1b4c2d5826482df 0x155c33381af8b7a 0x251a0d8c15513ba 0x27244f489f71ce6) (w 0x75e0aa89dd06ee 0x75c3fc8e2313a5 0x13c0b789e10ba6 0x199c09089db13a2))) (q (q (w 0xddc4e4865513aa 0x25ac0aa89dd0aae 0x66475641d78362 0x267c4e98ec7091a) (w 0x278402786a90ff2 0x4840b789db13a2 0x272432a89d50cce 0x171c0d8896b06ee)) (q (w 0x5544ee81d71b8a 0x4844e8404f8aae 0x5544ee804f0096 0x3bdc26889ae8097) (w 0x27543bd83771392 0x13e0aa89dd0caa 0x24641f180bd13a5 0x244c4378ac90876)))) (q (q (q (w 0xdb41bb89c91236 0x2f6187815513ba 0x376c6d9825b0325 0x2f43c083e307aa) (w 0xc3c2da89470352 0x1cec1bb89c906da 0x1d2c3b1804b139e 0x277432a89d50d52)) (q (w 0xa8c6d940bd82aa 0x2ac29c83af0dc6 0x24941f1823b0386 0x378c10e87811dd6) (w 0x21bc56d88db09ea 0x251c48689011212 0x2a7c2da876b09ee 0x1cec1bb89c91396))) (q (q (w 0x1aa43a5804b139e 0x5544ee865513aa 0x13e02780bd0e52 0x276c0aa866713b9) (w 0x16d440b404f809e 0x5544ee8377009e 0x1a144d7404f8ec6 0xddc4e48ec71692)) (q (w 0x964492815513ba 0x27742da89470386 0x13c4f086bb02aa 0x27741c5815513ba) (w 0xfd4405404f82aa 0x139461640bd983a 0x2d740af815b02ce 0x2404138886f1026)))))))) (q (q (q (q (q (q (q (w 0x26e43b68a9b121a 0x34c3938685138e 0x198401b89d301b6 0x1cec4e589d713b6) (w 0x2f44f0865513aa 0x27240cd804b139e 0x277c0aa89dd06ee 0x13dc4a388170cce)) (q (w 0x25ac54f85b30b6a 0x5544ee8377009e 0x27440258d1a809f 0x1d24481404b809e) (w 0x226434682cf083e 0x38b4323404f84de 0x31ea05ec6a90e0e 0x74c66f400b8016))) (q (q (w 0x556681877881a7 0x5be6a38add1839 0x33e20cdc3b30a15 0x1aa45ae8adb037e) (w 0x123c05c84be8363 0x19b402541d38a1a 0x7ae332804a83af 0x219a102c7210f5d)) (q (w 0x6c4413423b90a2 0x25fc09686d084b3 0x219441381bf1752 0xb5435481b1061a) (w 0x195452d873d14c2 0x632096c23707de 0x121c32b418d8f62 0xc0400e822101be)))) (q (q (q (w 0xf8c1b2835f157e 0x20ec4398d070f0e 0x83c10986870fbe 0x1acc17d842712ee) (w 0x1cd4354899f073a 0x6dc16a8a3114ba 0xe46a5850f0e56 0x12c32a8a5b14b2)) (q (w 0x63450e866714c2 0xf4c52c41b18cc2 0x199c530804b0cc2 0xdb40c68a1d036e) (w 0x16cc52b41b18362 0x2e0c5f341b18362 0x298452c8039141e 0x4b453387990eae))) (q (q (w 0x199c32a8a5b042e 0x28140c68a1d0096 0x19842d98a570362 0xca43c0412d8cda) (w 0x6c65b08b30831b 0x12fa0dfcd490f05 0xb2419c42139de2 0x52e4d4814a84c3)) (q (w 0x12fa137c7b50871 0xa8e2be870b0a9a 0x219c37d87091745 0x216a15bc43b1a86) (w 0x30cc54e42ef842e 0x1db2194c6a90cf6 0x19ac025432f8772 0x18c43868d7686ef))))) (q (q (q (q (w 0x15a44aa848301ca 0x1cac0f685570b82 0x189462482fc870b 0x29dc256863e85fb) (w 0xfb4200870d143e 0x40c1a3834d07c6 0x230442982170e66 0x17fc2fc882087a7)) (q (w 0x16f40a78b150833 0x18ac392872314d2 0x10e62de8aba883f 0x11e639c8ac115ad) (w 0x2ef4256c65514b5 0xf12258c3410e7a 0xc3c544835f0446 0x96c6ed44b986d6))) (q (q (w 0x103a25ec30f0146 0x97c195808f0f76 0x16ec054805c8657 0x1b842fa84250322) (w 0xc3c1a0895d1282 0x6a40cf877b032a 0x16fc410405d8b6a 0xec26cc603081f)) (q (w 0x25544988979084a 0x6dc0d9819500ba 0x2ea02ec1a9033e 0x37e411a80a900f2) (w 0x2ee6d6808b0232 0xdb426dc62b14e5 0x109418780bb06be 0x12e431d40bb823a)))) (q (q (q (w 0x36b421280bb06d6 0x2ee4aa893112f2 0x67c0d4805d0b6a 0x13760ca81b3036e) (w 0x169469f81511dc1 0x3afa0a8c25f0b62 0x250408e89531536 0x6a402e80bb09ba)) (q (w 0x6540d981b7033e 0xa540a8826c80bb 0x39bc353824b15fa 0x236c02789d90bca) (w 0xb5447988f91592 0x1c843988e9d0d0a 0x255c4b1895312be 0x6a44ae895b12c2))) (q (q (w 0x193c31c877b032a 0x141c2fa83890036 0x1094529804b0caa 0x47408985b500ba) (w 0x260c2c68976809f 0x13c02e8655033e 0x5460d489aa8177 0x1e9c44d861b0555)) (q (w 0xc3c1e18bc3078a 0x1e5a04ac08b012a 0x16a40a986c70ebe 0x9920a9c08b02e2) (w 0x1d7418a87a70952 0xf1436487970f2a 0x107404a835902a6 0x247c07885b90656)))))) (q (q (q (q (q (w 0x5440cf896912ea 0x2ec2f68117023e 0x1740ca842f009e 0x6dc0cf8978809f) (w 0x136a05dc11d012b 0x13c05d8655036e 0x6dc772404f80ba 0x5c62c6895282a7)) (q (w 0x6a402e865512c2 0x1760278153147a 0x1364498424b8b6a 0x109401d81b3036e) (w 0x65402e824b012a 0x16d404a403b809e 0x1760db8930809f 0x474758899d13f1))) (q (q (w 0x92e2da8095061e 0x16d412581b70c55 0x1e145a28cd28497 0x3ac1e2808f11ce) (w 0x267465a841b01e2 0x29cc0bc89f506c6 0x6540db830f134a 0x17404a824b0076)) (q (w 0x36ac1af40eb8366 0x22c65a83c50062 0x3c448283390676 0x3ac0db89a51b5a) (w 0xc3c04a81b300ba 0x151c5814031832a 0x1582054c0a90117 0x2a46f280eb8cce)))) (q (q (q (w 0xd7c0898119054e 0x27e2054c30f0842 0x199c4dd425f861e 0x2a6054825f0036) (w 0x260a12fc19f12d1 0xa0c19c42ab833e 0x198c4bd4315861e 0x25f4334898109a2)) (q (w 0x199c4c0432b8caa 0xf8c195804b01c2 0x19544be803b130e 0x3343308ab48657) (w 0xac4045830f12ea 0x223c1af84b9054e 0xf141ec803d0656 0xc3c0cf83150736))) (q (q (w 0xc405482ab04be 0x24e2045c24b032a 0xd7c10788ef0cce 0x24cc01e8cb50736) (w 0x26d43ed838d0146 0x23ac49a800d01e2 0x24fc08c81130caa 0x22c0d9891f1276)) (q (w 0xc4125803b061e 0xec14189f48063 0x6a44b040318062 0x3045a286de8117) (w 0x62c2f98d3f0122 0x32d408c8011072e 0x246052841b0026 0x1334061805706c5))))) (q (q (q (q (w 0x464004830f0122 0xa340604009814a 0x2942a380090502 0x54c0ca81a912ba) (w 0xc40a88013196a 0xc40a8811907aa 0x6a41ed81708013 0x15e018815302a2)) (q (w 0xbc062854b12bd 0x28ec15480e1011a 0xe6c12d83e3196a 0x10bc18780a3097a) (w 0x2360258959128a 0xc3c1b1899d0469 0x1954046803c8123 0x19b432a80911c22))) (q (q (w 0x6a44ae8965193e 0x54c00480570116 0xec0ca803102a2 0xc61ed81528013) (w 0x1c843478bd308d1 0x6a4018817080af 0xc6004836d0116 0xd5c0c5408d8b6a)) (q (w 0x170453a4091831e 0x193c53486850153 0x30653886a914d6 0x3a743a1841f14e9) (w 0x10640558da28187 0x1d242e188e10f02 0xf643158779023a 0x1782062ca730e5a)))) (q (q (q (w 0xfcc2198b890baa 0x1a347868e9b02d6 0x13840628a750e42 0x1a0c060821d1256) (w 0x1740188173032a 0x1f245368a350366 0x23cc56482d5085e 0x23e446d88f115b6)) (q (w 0x29dc3968a710186 0x2341b68a730076 0x241b5804b036e 0x29a443680a88183) (w 0x3046628a6b0c9e 0xb5406188f911b6 0xc41b5804b14e2 0x29cc01d8a770e5a))) (q (q (w 0x6dc004836d011a 0x19f4219850a8183 0xdb4539803b14ee 0x30e0db808d0012) (w 0x30c53a8c170c55 0x2694004836d14e6 0x18aa061c1b7011a 0x170c41040c5868a)) (q (w 0x6ec04782ed1b52 0xdb4539862b0b5e 0xb94590408f934a 0x2ac03381690122) (w 0x7944108e0b0a76 0x10d441c85bf0b5a 0x1c8428582830736 0x30c2e3808f14ea))))))) (q (q (q (q (q (q (w 0xdac0258195085e 0x26940d9805d0062 0x29cc01d8a770e5a 0x6dc004836d011a) (w 0x13c0a840098182 0x48453b40098012 0x17dc2fe82648063 0x163c09088e68077)) (q (w 0x13e2b08667149a 0x239c02880d109e1 0x3e2028c8a10b66 0x12c2046c5690b82) (w 0x1514032408f8e7e 0x2463d1829080cb 0x2afa060c5ff0955 0x143410640c3823a))) (q (q (w 0x3e62f7841881e3 0x2b5a02ec1b300b9 0x152c23541518e66 0x2de78b80b682d3) (w 0x55a0b5c7290ddd 0xc3c55c4157882e 0x3162c780c482e3 0x1b420c7c6b50d41)) (q (w 0x1c8c14d41b38e72 0x83623987548377 0x9a10ec72d06e5 0x1cb4423402788e6) (w 0x8a61d682288497 0x9da0dec7b50379 0x1ce41a9425f8e4e 0xa063a0803684ef)))) (q (q (q (w 0x21da146c72d0b35 0x1c9c2a042918d52 0xa9e39382dc8537 0x12a158c2e70095) (w 0xb7c02541fb83f6 0xb7e32c804a85bb 0x12a172c37b0095 0xdd402542e786de)) (q (w 0x93e127804a862b 0x12a03ec07d0095 0x7f4025407780ee 0xcae1b5804a83fb) (w 0x12a129c2530095 0x89c02542238446 0x1ee03d804a844f 0x12a126c24d0095))) (q (q (w 0xde40254225844a 0x12e12a804a868b 0x82a11ac2370469 0x8dc1c0420b846e) (w 0xd4e11b866e84ab 0xbfa11bc23706f9 0x1c9c13a42a38546 0xbfe3338a4c84eb)) (q (w 0x91c121898d052d 0x15842c682fe852f 0x293217fc04f11a2 0x171c5bd40eb81d6) (w 0x2a3476a81bc86af 0x2a044dd8e6d17c2 0x154028406b80d6 0x306425f80cd005e))))) (q (q (q (q (w 0x2aa40358b270906 0x148c33b405183da 0x6f62e08aa880d7 0x3b417f4359854a) (w 0x3ec1ab40ed81e6 0x100403082f881e7 0x2b24574867b0db6 0x1d0c4788adb11e6)) (q (w 0x161217cc74b0e5a 0x3ec2e387050c5a 0x10040a8828d0f02 0x2b6c5ae88fb17ae) (w 0x1cb4392874311e2 0x171c2c041518d52 0x155c7368a6b1856 0x30ac2e38afa851b))) (q (q (w 0xd5e31586d70036 0x20d42b4881115e1 0x1e0c2008a070fea 0x29ac251809f0b8e) (w 0x6c2ab828d06ae 0xa36315872d0dae 0x193c53486850439 0x87417c8a6a843b)) (q (w 0x1c942b5828d14ea 0x35da10ec62b146a 0xf741218e871bd6 0x120c27184bf00ce) (w 0x22dc5a58b791c0a 0x23ec47988310fc2 0x29ac3918a6d146a 0xddc3a18a6903da)))) (q (q (q (w 0x47c17f801d0ca6 0x29a4391872d1886 0x2b144788588851b 0x29ac29b837686af) (w 0x3ec1468a070ca6 0xfbc1ad436b94d2 0xdac622436f803e 0x3e42a1882086e7)) (q (w 0x25e41b9853f0a66 0x29ac3968357144a 0x29a439186d706de 0x1b5c1b78a6b0946) (w 0x29d21abca690e46 0x2c9406d88bf070a 0x23ec47987e1116e 0x1c8c1ab8a710e86))) (q (q (w 0xd5e3968a6903da 0x25e46bb87090439 0x29d41c28c1701b6 0x1f8450389a5117e) (w 0x2b6c47988b711f6 0x1c8c538874311e2 0xdac1b7c62b0e5a 0x253c2bf8a770a1a)) (q (w 0x16ac57889c31c62 0x29a44d285bd0aae 0x2a44aa43738c56 0xde61d583ad06eb) (w 0x34ac10e80f912f1 0x1aa44788a6b15b6 0x1cb43a582730e86 0x1c94264894f14ee)))))) (q (q (q (q (q (w 0x2b542ab8a6d146a 0x163452b86d70d0a 0x544535421d8b1e 0x29dc3278a0712f2) (w 0xbfc4a78e030182 0x87453480cf15aa 0x163452b81d90dae 0x2d9441040cf8b1e)) (q (w 0x155c6c1882082a3 0x163452b85571566 0x15417f41d98b1e 0x13ac25f8c4514a2) (w 0x155c2b485991042 0x224c473421d94ae 0xae44e1437b9116 0x239c6228627062e))) (q (q (w 0x122465287f50b02 0x155c6e489a5091e 0xdf639782988573 0xe064a785ad081d) (w 0x38921c2c58d14ae 0xe2639183ad0852 0x14dc1c6c66114d1 0x29c21e1c65514d6)) (q (w 0x40c5b443c58cce 0xaca1eac979012a 0x367434289791a1a 0x1cf410b85550ab2) (w 0x1984503830314d2 0x344172837112e6 0x16121ecc65514d6 0x26944e188210bfa)))) (q (q (q (w 0xb9468443dd8f82 0x103e2e082b285cb 0x156450f8921140d 0x1a1432a8a6b1c1a) (w 0x199c53881d7082f 0x10665398283071a 0x4e4241839b0a2d 0x4e634287271126)) (q (w 0x1e4458283e307a9 0x3ac4f886dd15a2 0x316c0f286a70272 0xdb450382170af2) (w 0x195453586250e8a 0xb5420b86850e4e 0x29cc3338a7103ae 0x3d42d180ea8273))) (q (q (w 0x4e450f40eb8e3a 0x29c40eb841712e6 0x3ac14d8a730cce 0x75c20b865514d6) (w 0x29c42df866114d2 0x912075ca730cce 0x1f8c2408829026a 0x22dc46e41398d0a)) (q (w 0x15a458d88530906 0xc0438e87d5069a 0xe6c1d0833d1076 0x7a435681390e4e) (w 0x286c09ccc5b03ca 0xb5408582170af2 0x25cc1b68a1f140e 0x189439d8a6d146a))))) (q (q (q (q (w 0x1a14393865514d6 0x85c09c85788537 0xb5450d873b0216 0x4e639386250d0a) (w 0xc3c447842313f1 0x342450f8139140e 0x105c07580410536 0x10643308a6903ae)) (q (w 0x28d43338a71081e 0x295c39d8a6d134a 0x29cc32a8a6b0702 0x262457840eb870a) (w 0xee41d58a750f3a 0x1c9414941398aae 0x1aac02388828527 0x4dc00e863f0c82))) (q (q (w 0x322c07d8835041e 0xc04386830706c2 0x20243f08b5d0646 0x1cbc3a188fb11e2) (w 0x25e40cb82df14d6 0x281c1738d910826 0x39409c87250c16 0x29cc2b58955146a)) (q (w 0x12fa14dc6d705ca 0x20842de84890a06 0x3a2183c94f16ca 0x3d46d084a30c4e) (w 0x2ce44fe814f15e2 0x26944f88307094a 0x287a183c94f0aae 0x29c214dc3070536)))) (q (q (q (w 0xa6e14d838186ee 0x253c24484b502a1 0x104c41a8b3e82a3 0x4e43058a0705ce) (w 0x1b5c0a8837b01ca 0x1ec03b82ff0702 0x25541728a730536 0x29d214dca1f01d6)) (q (w 0x2c3c2de8a6b06fa 0xb96392855707ba 0x388c5a38e6b14d1 0x20d409b802f1002) (w 0x25e40cb82e501f6 0x155c3058a071b22 0x1b5c09c80e500ce 0xdf61ec8d0885cb))) (q (q (w 0x1cbc0f68765063d 0x194c32e8a6b14d2 0x4e439282e514e2 0x287c1be8a7301ca) (w 0x8ce25282328273 0x54409c82e586f6 0xe0639282988273 0x29cc2518a6b0e5e)) (q (w 0x10e453a8a1f06fa 0x13ac6e54385934a 0xc1c1c28b651042 0xa6c4aa894f0272) (w 0x2dc40b6413981d6 0x39414c87030dfa 0x3ac4aa81390756 0x5b60eb8a730e4a))))))))) (q (q (q (q (q (q (q (q (w 0x253c0b68af114e9 0x1dc0a8837a82db 0x5b6075816d060e 0x546183815105c9) (w 0x1b2a14dc72f0711 0x49453a402f805e 0xb9632e8af114e2 0x29ac333829b14e5)) (q (w 0xa6e6288a710ca6 0x29d2183c94f15e1 0x2d1c43383070536 0xeac1728a691326) (w 0x253c0b6815101ca 0x3ac4aa81390352 0x281c08585368273 0x29a423d8a1f1242))) (q (q (w 0x29ac52b866103ae 0x5463338a710caa 0x2da41f1828515e1 0x42c50f81a905aa) (w 0x1e645038973068a 0x295c4d280891432 0x199c538865514d6 0x29d43a9838c8113)) (q (w 0x3ac4aa81510112 0x1634539866714e2 0x3422044c13914ae 0x2240eb416d92e6) (w 0x29cc0a8816d143e 0x255409c8a570b1a 0x181c4d6408981d6 0x4e6354873501d7)))) (q (q (q (w 0x29dc0eb86850df6 0xca20a8c38d0112 0x46c2e385830926 0x30fa08dc5571c92) (w 0x51e0a381d70b8e 0x34c489856f107d 0x1c9c3a587350cf6 0x231466f42858c4a)) (q (w 0xa142b685710e22 0x1c9c312814714ae 0x1d2c39a89a514d2 0x544330808914ee) (w 0x51c2608a74828f 0x287c0688a1f12e6 0x134c29988fe828f 0x354c3e281cf1d9a))) (q (q (w 0x119c17f8afb0466 0x9bc05b85bd156e 0x2244d285c10592 0x25e205bc88b0aae) (w 0x354c2e381518286 0x73e0448a771b8a 0x2adc07483950e3d 0x2240e788e701ea)) (q (w 0x73e53a888b0aae 0x189c2c68a57016e 0x19740ef8a070c72 0x3e40a840b794e2) (w 0x1ecc0e741518b8e 0x189c2c68a57016e 0x287c0ef8a070c72 0x51c5398a710cba))))) (q (q (q (q (w 0x161408a88e6816f 0x122410e4115962a 0x124c08a80f90bfe 0x2d743e68da512f2) (w 0x162447d88f117ae 0x295c0448a770e6a 0x197453486250b1a 0x9a46c641cf842e)) (q (w 0xbf443e87e5000e 0x5fc024813d0276 0x231440c8da50302 0x216445b86b517ea) (w 0x1f341e98c6510ae 0x25e42008103032e 0x29b451a85c701f2 0x85c391862514ae))) (q (q (w 0x2dc0e783148093 0x287c53881df140e 0x29cc2c68a571116 0x38f46a240b7828e) (w 0x23ec4788bd715b6 0x369c70741cf8802 0x40c0e787430dea 0x167c76c41cf8802)) (q (w 0x12744fe80f51906 0x2c5408a88e706f6 0x99a08ac88b134a 0x3e42de8a750e42) (w 0x73c4bc81150b8e 0x1aa42c68a570e6a 0xdea08ac08914ee 0x37240a5821d8572)))) (q (q (q (w 0x2dc36b8115140e 0x163452b85571116 0x287c4d2814714e6 0x77c36b8834816f) (w 0x1f1477982a2828f 0x2241bd839300aa 0x27c2518e6d0aae 0x2f5c56d82768297)) (q (w 0x25e42c488fb11e2 0x122424680f914d2 0x29cc39686d70296 0x3ec0448a770caa) (w 0x52e04f85c71cda 0x52e0a5865314e1 0x39b40a381df940e 0x29cc2c68a571116))) (q (q (w 0x287c05b8a6b0caa 0x14cc07c87c4816f 0x128c04f836b0a7e 0x19740448a771cda) (w 0x287c36b80d114e6 0x3a1c5764147816e 0x124c4aa864106ee 0x28d400e81d90ee6)) (q (w 0x22453b872d14da 0x19745348a6b0c4a 0x25e43a78b5083b3 0x45c6b686090b8e) (w 0x134c2c981d911ce 0x1f842ab8dc9146a 0x2d7431281bb11f6 0x2b2402b88f115b6)))))) (q (q (q (q (q (w 0x1d2c535858911e6 0x29dc396865d14d2 0xa3471840578112 0x269441089c30a66) (w 0x1442133c08914ee 0xc5c38584931402 0x7644738d6d1886 0x2d7402b82670992)) (q (w 0x23cc47887e10376 0xd453a858911f6 0x29dc39685571b92 0x1b5c0688a730112) (w 0x19745348a6b0c4a 0x29dc1ab8376806b 0x197401a8a070112 0x1b5c0688a73028e))) (q (q (w 0x255201ac0b7143e 0x23ec37f87e11af2 0xbe43a1815112f2 0x1cb4392856b146a) (w 0x3e43d6405794e2 0x15c535809f0b8e 0x29a4342824a80af 0x128c067864f12aa)) (q (w 0x51e538808914ee 0xbe44bc811d0c11 0x15c503814714d6 0x15ac0448a77146a) (w 0x15e39284cd14e2 0x15c0a3c5ab14e9 0x109c1d28a5e80af 0x1ca434281ed146e)))) (q (q (q (w 0x2554249804283b3 0x1fec2cc8ad51c8e 0x51c0eb81d914d2 0x21fc53587350d52) (w 0x15c53985910caa 0x29dc5368a3509a6 0x29c42b580b70112 0x7641c64147806a)) (q (w 0x16440eb86a910fe 0x29b432a874114d6 0x7660448a770ad6 0x33e067849d15a9) (w 0x1ca4067829912a9 0x22453b872d14e2 0x33c0ec8a72819f 0x14dc53441d994e2))) (q (q (w 0x38c43308a0701f6 0x195414481d714d6 0x12fa125ca75143e 0xdbc15c883500f6) (w 0x2f5c56d8277140e 0x29a43a188fb11e2 0x22453b872d0e4a 0xbc25f426f81f6)) (q (w 0x9bc72d848d0b82 0x15fc4bc85c70a1a 0xbe2ab86d31c62 0x20844e1824b14e6) (w 0x51c0ec8a750b7a 0x2dc4d28557006a 0x42c29b81d6806b 0x16343308a72828f))))) (q (q (q (q (w 0x22fc2b8876083b3 0x281c1448a75187e 0x75c0ec8a69028e 0x29cc32a80d114d6) (w 0x29dc01a8a570b1a 0xd605b8a1f0112 0x2d7456d80bd11c5 0x83c34b40b78e6a)) (q (w 0x2b6c26a8b630b8e 0x31a05ec6a916ba 0x31e56d8d4d1b32 0x5e405e83e30f41) (w 0xdb40048735023a 0x10fc7778864817b 0x36b43bb819281a3 0x295c06883e302f2))) (q (q (w 0xa4416a8979017a 0x199c3e38a6914e2 0x240ae866103ae 0x10bc0448a77146a) (w 0x2f632a8a6b006a 0x22453b84b30789 0xe3432a8a6b006a 0x3460eb80bd140e)) (q (w 0x163452b80490471 0x29dc01a872d0b12 0x197453483770112 0x16f44aa811514e2) (w 0x872024c0d114e6 0x51e2ab8dc9029e 0x281c024814b14d5 0x29cc2c68a57028e)))) (q (q (q (w 0x1c846eb404981a2 0x25540a9804914ea 0x295c0a38a0707de 0x29dc0688a730b1a) (w 0x77a024c0350112 0x29cc2c68a57028e 0x8e41bb414b81a2 0x4540a8858914e2)) (q (w 0x29d4534814b14d6 0xa0c2df85c11cb6 0x295c0a38a070092 0x344539858d0e5a) (w 0x12601a808914ee 0x2b6c5bd86a51781 0x350c43280fb0256 0x29dc1f787390876))) (q (q (w 0x12418180350112 0xea4446859081a3 0x3443338a710482 0x22453b856b14da) (w 0x29ac0248303006a 0x75a068ca730caa 0x29cc068812f0786 0xf0405440d18092)) (q (w 0x22453b812f02a6 0x2a60688049006a 0x3ec08ac43d1d4d 0x1ce44d284390b0a) (w 0xd40448a7707de 0x452097c0a90092 0x4bc07c89790206 0x29dc1f787390b7a))))))) (q (q (q (q (q (q (w 0x2a402480350112 0x29d41d68b3c81f3 0x34439280a901f2 0x22453b873907de) (w 0xdda054c0350092 0x33c32e8a690712 0x1240448a770e5a 0x22fc53440d1806a)) (q (w 0x95c330886703ae 0x1644446866714e2 0x15ac0448a7714da 0x3445398049006a) (w 0x16ac13340f994ea 0x29cc2ab85bd0cba 0x2a450380490cce 0x2084351857e822b))) (q (q (w 0x16f415c85ab1386 0x337a097c9a50aae 0x75c2498d770492 0x4bc503414b897e) (w 0x4be33080f90152 0x16f44e1802f1041 0x4540978a7300ae 0xbe02489a501f2)) (q (w 0x281c06880c514e9 0xd401780950152 0x2d1c75d80c680af 0x8641238829104e) (w 0x1aa439a82fb03da 0x29c40eb838d05aa 0x22453b8a6d146a 0x2ec09981350092)))) (q (q (q (w 0x2a45038035005e 0x15c539865514d6 0xbe02b8a730cce 0x295c2c6866714e5) (w 0x11ec1ba4057805e 0x29c401a80491c1a 0x163453981d700ae 0x29cc1c6802f14ae)) (q (w 0xbe0178a570b1a 0x3c4408e830d140d 0x1f1c3a5874704a6 0xbc01a842f14ea) (w 0x22453b86a90dae 0x1b5c0d7865514d6 0xcc05c40498aae 0x12602483c48067))) (q (q (w 0x306422580cd1a9d 0x12d462240578aae 0x10f474983748153 0xfd432a8a6b0e6a) (w 0x25407d8a7712f2 0x2a408b8a07006a 0x2694044804900ae 0xbc019823311ce)) (q (w 0x171c48d8bb2812b 0x189c7238bd70e3e 0x75c0a784b51c8a 0x45c06b8a07012a) (w 0x25e41fa80570152 0xcc11988e70092 0x269432a8a6b0e6a 0xbc01a808914ee))))) (q (q (q (q (w 0x12ec1bd40498aae 0x4ac6a14095805e 0x2a618183ef12da 0x2a205cc3790069) (w 0x25439280b903fe 0x29dc0248a730e5a 0x29d204ac0350112 0xd4534838906e6)) (q (w 0x51c0448a770e5a 0x38c447240a9940e 0x33c0198a75106a 0x51c2ab802f0cba) (w 0xd8412683668177 0x45c18b8b3d07c6 0x1ec03e88e700ba 0x1c9405d80a90172))) (q (q (w 0xd404a8a07028e 0x124539872d005e 0xa7a024c08914ee 0x1d410b893100ba) (w 0x380c50383ef00ee 0x154257805914d6 0x22453b85570092 0x1260178067006a)) (q (w 0x16741b082af0469 0x91202cc317022e 0xe3202ec2d504b2 0x29cc01a895508f6) (w 0x17040248a570b1a 0x29cc53a866714e2 0x1f60248a570b1a 0x398409b8499073d)))) (q (q (q (w 0x25540a98da50d6a 0x29a42e086250662 0x231440388650cba 0x215c42c8ac514e2) (w 0x42c10b834700ba 0x1f405e8a0707de 0x29dc5368a3514ea 0xd401780670112)) (q (w 0x1634539865514d6 0x332203ec04914ae 0x197471c8a690ae2 0x2f5c53888c51236) (w 0x85c1a3805d10ae 0xbc03383ef0216 0xd40448a770e6e 0x1634539865514d6))) (q (q (w 0x17603e804914ae 0x28cc76d81530875 0x1d403c88e7062e 0x3c141218931041e) (w 0x7b421488671052 0x2ebc4bc802f00ce 0x17450380bd075a 0x12452b858d14e6)) (q (w 0x22453b803500fa 0x295c2c68a73071a 0x75c539402f8092 0xbc0248a570b1a) (w 0x19e41508bb4805f 0x85c280405d8586 0x1a440f8862e80fb 0x1a4461e80898e52)))))) (q (q (q (q (q (w 0x5c204ac729076e 0x2a61e482e30446 0xc7a05cc1e50095 0x23043f089510262) (w 0x2d205dc1ed1192 0xd5413240b58396 0x3c17f40bd8eb2 0x17cc007c019002a)) (q (w 0x169403240158b4a 0x179c00740198c42 0x3162d880190be2 0x3a063cbd71c89) (w 0x5243ca85e70b62 0x33e0fd86de819b 0xcac112811f0691 0xcac1eb80ce81a3))) (q (q (w 0x3e617381f8819f 0x4561ae82a90095 0x47e39787331415 0x72423682dd1dfd) (w 0x4be04488a68257 0xd2c1fb83fd106d 0x29ec37389288263 0x16f401d8afa8267)) (q (w 0x16ac007401b8036 0x3400982fe8077 0x1e7c277400d802e 0x161c06b83188027) (w 0x189c20685150e3e 0x183c3cf8d251722 0x5e00685570eae 0x484024c58f0091)))) (q (q (q (w 0x4d627b800e81af 0x303a009c0170025 0x1644524017875a 0x53e08186c4828f) (w 0xf941678025099d 0x110443d8ba10d36 0x21bc5eb87e10666 0x961818729075a)) (q (w 0x5460f68b1d164d 0x29a20a9c5f9001d 0x4402c415d8242 0x1aa40c640598caa) (w 0x3a343c841718e6a 0x6361b083650e2e 0xfaa07cc00d01f1 0x17f400941d98ba6))) (q (q (w 0x15740d181b08027 0x2d7456d88db1cbe 0x189435488451096 0x1cf472f86148347) (w 0x235447a8ad68363 0x6c44648b5d17ae 0x68c19183b50746 0x1aa439e830301ca)) (q (w 0x184a0d1c6250e56 0x68c2e48751180e 0x123c07d84bf0a42 0x3744540858500f6) (w 0x260c2ff807f1386 0x4c55586a9112e 0x292c54b856b0682 0x13dc5518a8d0356))))) (q (q (q (q (w 0x1ec3764013801a 0x38c42bf8c1f01e2 0x16f40098a131386 0x25842ab85ab11ca) (w 0x4e16f8a73001a 0x260c035813f0ff9 0x13942438d9110e6 0x57c0ad8d0b1426)) (q (w 0x204c45c88af1caa 0x2434483890b0fc2 0xc9c555832f03ea 0x1fc54089b10d0a) (w 0x292c54b856b151a 0x68e1dc80e50356 0x4c0efcaa905be 0x4e5518a7312c2))) (q (q (w 0x26c454041f18b82 0x292c54b856b00fe 0x2aa416f8a8d1546 0x4a0f8ca7303e2) (w 0xddc0f88aab10ba 0x7c639482028027 0x7e62df85ad001d 0x7fe1d283b7106d)) (q (w 0x2aac101c94f03f1 0x1c2c3b98dc2843b 0x2a32119c5570992 0x2434012823985be) (w 0x170455486851996 0x292c54b807f1502 0x4c5158aa3036e 0x68c554402594e6)))) (q (q (q (w 0x349a0d1c2df1a5e 0xeb44c842418ee2 0x260c0d18a12848b 0x1cac0db8e7312da) (w 0x3941d5807f1502 0x2aac00d81de8347 0x9c20d1caa30346 0x192416f8a8d079e)) (q (w 0x945548a131b92 0x2a8c0d189610b82 0x2a042ab80131456 0x4e1bb8a7300fe) (w 0x260c5468d2d013d 0x2b145ae8a250fe6 0x2a041818d77108a 0x74c60f402580fe))) (q (q (w 0x23944e18e310afe 0x2aac0128a130b56 0x3c64554801b0b7a 0x2584072807f1502) (w 0x342ab8aa30026 0x260c0d08612804b 0x16fc2e38d2d1ae2 0x22e4073809f1a76)) (q (w 0x26c4483884f151a 0x292c54b856b135a 0x87403f8a810d0a 0x235c02e81ff10e2) (w 0x22fc51b88291156 0x2a040f685c11552 0x29cc54b802500fe 0x2a32012caa30026)))))))) (q (q (q (q (w 0x34b4509809f003e 0x1fc540872b1a5e 0x1274028405d8b7a 0x100c6938051927a) (w 0x2fe429085250efe 0x184c3818709060a 0x2b6c4598a951aee 0x1ffc4048b47116e)) (q (w 0x2a0439586d71002 0x2aac2e9876300fe 0x38c4693409f8482 0x1420d1c55701f6) (w 0x1dfc2018d2709fa 0x1c0c384830517f2 0x2a546bb86130a92 0x22dc56d88b31276))) (q (q (w 0x1ffc404809f168e 0x2a0439586d71002 0x2aac2e9876300fe 0x318460f40518482) (w 0x16ac69389c31c62 0x194c54685371426 0x4dc038893b0a92 0x1744c181a300a2)) (q (w 0x155c36b80131456 0x2a040728a730356 0x2aac4b085bd00fe 0x14600680250482) (w 0x25b44c18d2f1425 0x2aac02883ab1ce6 0x29cc0d580250482 0x1fc540872b01ca)))) (q (q (q (w 0x1494309405192c2 0x4dc07e81771112 0x1760d580710106 0xbd405f8067052d) (w 0x2c402e893b0a92 0x1ea40ab8b071306 0x1b5c5258a971456 0x5d40a2405d8102)) (q (w 0x203410a800100de 0x2ac460d8cd70fda 0x1d243a6805d04f2 0x3554197876b09ce) (w 0x22ec486815b02be 0x1f843ee894f1b9a 0x20a44558aab1096 0x1fdc60088671002))) (q (q (w 0x2aa41dc81e70d7a 0x2a0439581ed00a2 0x25840d580e500fe 0x940098a73152e) (w 0x1b4c3b982fe8003 0x1462ab8a331b92 0x39b436987731659 0x144509801f151a)) (w 0x1fc540872b0aae 0x3f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150593985084438544437),(1,138555109974136),(2,77077913200372031916605492),(3,1769950938648330244),(4,100609676443681),(5,100066162565253),(6,163),(7,14631420108),(9,9150593985082022076456),(10,123710025072799),(11,864776898751209525),(12,140752589668512),(13,140204713050327),(15,41210428981109564686343457395203022889),(16,14093884498194371043399),(18,9150666047630238220341),(19,3911115110478942609429),(21,130868728892618215167950853),(22,1121513967912951894),(23,1835104),(24,139652406165600),(25,14429528197),(26,15033172032),(27,1148549861475516536),(28,1026874047126208553),(29,16980230348),(30,138555177050236),(31,136354810757172),(33,1416267480898560151306392312903079032682422292),(34,10846928735012546469897),(36,15034146937),(37,6789194543930004275240),(38,9298127369541327487006),(39,118207298977924),(40,118209782210717),(43,628941247735854345175656718468),(44,9187446923794593243177),(48,7181353014),(49,114362363994247),(50,15101280465),(53,12987016787981033013279),(59,9195020328),(61,9195003944),(62,38387564200831634094071849),(63,16644874360),(68,13134644785966536368173),(69,1116978477548445729),(70,9334998364980719419445),(71,14362271799),(72,1148554810285105371),(73,38388006981236198748946464),(74,4612235513113841410093),(76,51510160994871042077953842285075808293),(78,389300641935207681905832873525591345864708),(81,846777896961876020),(83,309520072839564478126647050257),(84,7121294493397645951016),(87,1013416031312355440),(90,633902377437019262421562433588),(91,8377167518912928899406568927019058),(92,6789194543928124440613),(93,13245708056374570033193),(94,77380661375804778315612350),(96,118211392823431),(97,824246153117728854),(98,140754602959008),(99,15975344272682642645023),(100,38388006981236198614687776),(101,129660504112334830194294803),(102,9445881516151394803902),(103,1139511322648936488),(104,968374534258720808),(105,38387896287281850947977286),(106,67102393472023290514137230),(107,1761401),(108,1148542163887808564),(112,314474553079777614144354091049),(116,124259512238227),(117,21104030026474908230729115608531378217),(118,10537312390),(119,10000425012),(120,136354408833144),(121,14429184023),(122,12013690932),(123,10000310324),(124,77077876451004021784944680),(127,572025875709968413),(128,14352044306644888551455),(134,1396163717401862163),(135,1148524020670759074),(136,2089303610390289922561633939619871),(138,3874408231249658874001166062125096),(141,4361111770523534340076616561385513),(143,126456051998839),(144,1843415),(146,309519164374096156698660306964),(147,72846082535910471099473972),(148,10920657160113913782293),(149,633893309312767021186458820648),(150,139104932773974),(151,2182505631152066516569783289724476438887261301468525903876),(152,65803073630516355561479434714822656004),(153,792354167776072618705485635600),(154,14631403599),(156,314474553190503138225136902185),(160,14094540948),(161,4686036011202409586719),(163,5152301556732147592946906626506793),(164,1148550411231813822),(165,338955801356834157816193835365467410546708),(166,623979815212817127169307402387),(167,35665710025607360463241247),(168,31133566403657354145243156),(169,1004420928229703839),(170,77380587633869427754631340),(174,125358754791520),(176,14093884494344469569567),(177,4686035992508765700127),(178,255041944258722998246069927944),(179,886461786547796974848522444832),(180,8892344059556766269576),(181,1387177408666705956),(182,140204444229684),(183,314474553079768619039928582175),(184,38387896287284599861149758),(188,1121500773102043188),(189,1607853790005067805),(198,5192928280498898779468340951179414),(199,4686022490508392587311),(201,1121499673590276148),(204,113812608000135),(205,572025880273494045),(206,10330316304961767612424),(210,7261652348471514111895649844576359),(214,5030473384961714991453310915715153),(215,1139542661550194847),(216,487303127007551872439725255637095915380780),(217,13245334262553636167702),(218,69218124440399974285623348),(220,11806353092076122742801),(221,126035202730836294342819885),(222,136349978951800),(223,2576168112700127722386565512773654),(224,69520355904320177488322694),(227,1333127614860410897),(231,4686017995155706404895),(232,1148541614736023735),(234,11400619292548458135574),(235,2039848),(236,314470925933356861686712442911),(237,107599010140683813456879657),(238,38388006967746293205008432),(240,1261090910939283464),(241,1441214007528095761),(245,1876008),(247,136353804124257),(248,4612235490570967359508),(251,10773132750418941878276),(252,1687709),(253,95118829191208),(254,90718635196456),(255,14610384314609596538926),(256,95118829854772),(257,17114521757),(258,37783396506483493739683869),(259,1148524020133584948),(260,17047003262),(261,1026915284114505769),(262,3911115110478942609412),(264,2150098843603716459575852614696964),(265,8892312537111576248453),(266,1207024624592855044),(271,1416251145350903081435342660979653779625672743),(272,2150190453584585897409895756611588),(273,100617059360808),(274,100616522227752),(275,127005875298344),(276,15385147566805177770004),(277,15237582624166085640254),(278,1040455772629491847),(279,8523251547150365376647),(280,1769950940997263366),(281,5152346125294788758008420212383864),(282,1035923583015108649),(283,864792845494951977),(284,136347495743528),(285,11843345687452890603540),(290,4686035980413466746912),(292,2941237),(295,11879620648),(296,4612240020559544885277),(298,1116998273120780329),(301,1135012671898640540),(302,933442456733339537319280369696),(303,1032479775422553786822154231825),(304,9334921797192131969076),(305,9408924968811085684881),(306,131956026753228),(308,13134604253569890000941),(309,314474553079768606944965091376),(310,102266259734690),(313,314474553374970580062079631426),(314,69288544861295685473106181585528750109),(317,123159664599126),(318,130870204740245898366582796),(320,1148554810285105300),(321,10537312308),(323,139652406165625),(324,139104932602039),(328,314470925933374882133341184031),(329,4612231018857512738836),(334,136354877857879),(337,5152326318254455299283060167671944),(338,4686035998006323879967),(339,37783433354955435490443284),(341,1116979577060073505),(342,6490886104587260233808294204416029),(344,106114751766568),(345,138555176222816),(346,1148535560240545856),(347,2535593386949125638319018499899414),(348,8412724222138808459360),(352,9372080983420290474079),(356,139101174472756),(357,735367516901874501899172282409),(358,14020088509751603200051),(366,106114751782952),(367,1892392),(368,1153061707037728927),(369,869298643609600052),(371,106115288719400),(375,314474553079777626238512078879),(376,9297978754047796494389),(377,118211594215559),(379,292188005152288925255614193705),(380,21104030033902548466409865462323626015),(383,9798992004),(389,262463237633895815541051154436),(391,12282388532),(392,12550823988),(393,123707272642614),(394,106115287646248),(397,85771907293237),(400,37782916814576383022219300),(405,101717106917416),(406,1148549860804501616),(409,11806479210458210877493),(410,89464680079549716725309476),(411,846777896962129972),(412,846777896961998900),(413,828760198978109492),(414,846774597487591476),(415,846777896022474804),(419,1396149973036613654),(423,118210385674304),(425,1117024664420122665),(428,614065714509981970553259859999),(429,3800484176835083935785),(436,15385147566807593689129),(438,136901614297140),(443,1974312),(446,9408960997058818875488),(447,138555176222807),(448,563016481794072605),(449,15348254081409558028336),(451,11437512783995016241174),(452,37783396506503285150490665),(453,16711950460),(455,208915598770227),(459,981889732597473426),(460,93696104915636158239940630),(462,38387121307833780555612201),(471,8301967182756440096913),(478,123708884123712),(479,564558692109422070631152033820),(482,136904230961248),(483,1139514621251829812),(485,106115556941876),(486,8523265057949247488175),(487,14429618245),(488,38387564200849226951163935),(493,123709488029855),(495,16107044928),(496,136354542354552),(509,15100510328),(514,623986464415239727803475075113),(515,9408956492909435781240),(516,15385147569556372815908),(517,869299742987010207),(522,77078282130749906077515828),(523,5172631010775198170883399686201385),(526,1148522920622260386),(531,287236245327382478658266857508),(532,15385147562956551528489),(533,131956429471856),(536,108505778346419773397311553),(545,1031425481684066356),(546,38388006967746293205024816),(547,77077913330981370321977396),(555,89767428043307229095829545),(561,37783101291044110716018729),(568,628941546683469021197246144553),(570,1612358493171146819),(571,1491011),(572,38387896201690914952224790),(573,4169419059958408093725),(574,123709420126236),(575,14056927926662725967904),(579,178125984538628),(581,117659959279639),(584,4612194980714980286481),(587,382519920603645035289997698139170039119934),(589,1468220762757849094),(598,136903559790678),(609,15237582613718174720022),(610,131956495745110),(611,15053020595190753755202),(613,314468810017930061362114166815),(616,38388006967746293205024828),(619,4612194984563271082013),(623,131955824656480),(628,15495751454661412421644),(630,7261909813400660793041611460886606),(636,4685968447310448222246),(637,38387453520365542569320489),(641,1135030266031120540),(644,14093884496544365289527),(654,7261357684283166105865730734260265),(663,1896106156053831718),(667,3800484172986658922518),(670,136349978919008),(682,93997782959210404992401449),(687,15385147566807593812028),(688,131951194325124),(698,125732085710601214736392230),(699,13208364209366274596947),(708,206716307161189),(715,15827855906080488570906),(720,14430011413),(721,14094147717),(723,9445881515601102069975),(731,131949516423254),(741,38388006967746290117943327),(744,108203214796074095909134377),(753,136352327540800),(756,9150598493085333971064),(765,1265580218794811412),(770,1135037413527748797),(771,7727890247903576009709022910128169),(772,120410952949910),(773,544968543952085012),(787,15436906723),(788,96718677764131257546350633),(804,131951932645510),(805,139654150996065),(806,37783101291044111051563044),(811,31133566403653505653219348),(813,314471832996706020120186093616),(825,9408965514402341593247),(829,14093884498193834369118),(831,2576145824641596676777217221795872),(841,314474553079777614144353992736),(842,4612235486722341052457),(844,1878069771674361924),(859,4686035998005652791327),(860,13503584177088541343790),(862,572025875709853725),(865,1445724208050896956),(873,118211594543263),(877,13909408048608418078797),(879,846777897297674292),(884,1148554809277931665),(885,6789226065278165745716),(892,1387154319325175837),(895,1080985970789310621),(896,3456929961077072285345394696245677665022279702),(903,11437553347727475490847),(909,77380661380303427321823394),(937,4612194980714980384797),(950,208915598770236),(953,13825712261),(965,1153045214363517088),(966,77380144655275139454468148),(973,13208364209366676987945),(987,60819442221795472521890746632105213990),(988,139654150996088),(997,139652339056761),(998,1396185707164516383),(999,1022563257273840241868556894227),(1000,1787965337157812228),(1001,136355548889175),(1003,1842008532686258180),(1004,84672462872628),(1006,3514653),(1007,1751958533056086060),(1008,3547445),(1010,1769972931565568044),(1012,3252489),(1017,108203546837467422882455593),(1019,1387177408263913501),(1020,314470925933374897526839713823),(1025,3449113),(1027,3514649),(1028,3547417),(1031,106115288719412),(1033,3547421),(1034,3383583),(1036,3514655),(1037,3547423),(1041,136904298733752),(1042,3252519),(1048,3547433),(1049,963856087936049173),(1050,1080982120351064196),(1051,1783483730447679532),(1053,1819512527466643500),(1054,136355549814896),(1055,126035018231867610875183154),(1056,127243944051482240049889330),(1060,37783433354932895636430868),(1071,4612140917726900461600),(1072,1121496923536261172),(1073,126458199482487),(1079,3547457),(1080,3252549),(1088,1148524020133707828),(1090,572025880273887333),(1091,11806479219254303727645),(1093,14429495348),(1095,1121500773101920308),(1097,13154541620),(1098,2810177),(1099,4685968444011242233887),(1103,11474446833129337110566),(1105,1711436585461194781),(1110,1333127614860394513),(1115,3416421),(1116,3449189),(1117,3481957),(1122,3481959),(1123,1711436585126109275),(1129,7896071240446439505981),(1133,3481969),(1138,16980508878),(1140,178125984538633),(1142,38388006967746293204910118),(1143,38388006967746293205008422),(1147,279804976653788186214161260582),(1150,1878069771338817572),(1154,828760199582089268),(1160,15385071001762416369684),(1164,1711436586065731685),(1168,140204444229815),(1169,563009330606391325),(1174,36574359997397222918848544),(1179,14020088509751603200059),(1182,33854018585804027250196524),(1188,38388006967746293205286972),(1191,17114521807),(1208,7121262956101197283358),(1209,136902151184436),(1222,14021128846212858257453),(1223,123158187925568),(1225,93091014645392451370721300),(1226,37783433390982034291671069),(1227,1148522920622260288),(1228,34155954874775461760983071),(1233,36574359767707044047749149),(1235,36574285980734597969993757),(1238,1711437685778686053),(1240,2576175538829649066693219771400258),(1241,11363649248705133256724),(1243,7084378487251285475380),(1246,1116968032187777040),(1249,981902929958592674),(1266,999917328065093779),(1269,869298094457782324),(1271,869298094457651252),(1272,14093951028),(1273,58337607596433072041746484),(1276,6789203555527171481652),(1277,1121496923536334900),(1278,896305396288897076),(1281,1117012568181407864),(1292,140204713124024),(1298,1396185707164639263),(1305,100615985537171),(1307,4612194980714644938793),(1311,138555176222820),(1315,1612420616517640259),(1316,38388006967745192753815583),(1335,14610298723676822274079),(1341,1080969473349263401),(1342,1010270297401675909507230244912),(1356,9445881521098123124919),(1357,1148554809278128180),(1360,4686022490505305563183),(1367,11806208974138932191261),(1368,11806479192864413949969),(1371,103366442246196),(1378,3383607),(1379,14093884498192760234015),(1380,3416445),(1381,1148522920622260345),(1382,14093884498193834369086),(1384,1153061708313116883),(1385,136354543026296),(1386,16107815069),(1388,136903559774294),(1389,3383679),(1391,38388006981248293578178591),(1396,4686036011203685048382),(1398,1387177408264028189),(1399,1157562001754161216),(1403,9150310206077084893214),(1404,3121473),(1408,20771662180299868307491892001707434025),(1412,35062058781549237465686036),(1413,250083535267882063511752671273),(1414,160950945671151468505186172948),(1417,13208377720165559361615),(1418,122060220391559),(1419,140202162249863),(1423,11474167580812160262173),(1427,13134545706772720951337),(1430,9150553421901131186296),(1432,262470492037476332793191841836),(1436,968383332164452484),(1440,1823994134915096582),(1441,139654620700759),(1443,3416373),(1445,1333122117302255623),(1447,38388006850631808615448607),(1448,14093884498194169970782),(1452,72846562295392469364818062),(1454,3383655),(1455,1391629878520086536),(1461,5192774759006483017719016221106277),(1462,563017027187785757),(1465,37783433390961692521037844),(1467,1711437685778710588),(1469,14899929238),(1470,1396151622304055327),(1471,11437512783995016241190),(1472,8191322758107861598354),(1477,1391682112235405372),(1479,279807395833728110513388732462),(1492,11806488200064608370720),(1495,4686035992508765798431),(1501,8855464076159572877366),(1502,136353804632183),(1506,309521886338974364513270726688),(1513,14020088513050675093573),(1515,3547447),(1516,139654687866980),(1523,89464680070542517336350758),(1530,3481897),(1531,2576153250165031468994611160285204),(1532,1720444882952634419),(1536,1927609364018274324),(1537,137454121574547),(1538,1085473625552068770),(1540,138553766912117),(1542,14020088513050473570349),(1547,1139528915506970783),(1548,14430011540),(1549,1441220604597764125),(1551,9150553435095270719608),(1552,38388006981262589779812432),(1554,15237582629114894729310),(1557,14093884496544566927454),(1562,117658348609669),(1565,126456051982423),(1567,38388006967746293205286953),(1570,14430027926),(1572,13208332683068297371689),(1575,7010591510957521100935),(1576,11806425149670160670752),(1577,202326246514736),(1583,172884213875445638383925584918761343156265),(1584,114362498031749),(1586,2576138397605860767789380566040598),(1590,37783433323428588294578205),(1607,13134969053386245947428),(1611,38388006967746293205090369),(1612,9150454357554480742416),(1615,139104932864184),(1616,38388006981262590115184688),(1618,7932987261437885997188),(1619,15385147574504980783164),(1643,14905446628855839596585),(1646,7932969247590541836447),(1647,13208440776058035019846),(1651,114362363740231),(1652,9297978754048064987190),(1654,9298194926832661831741),(1655,93701196901639459355156502),(1657,14093884498192089202719),(1663,4612235513113841639501),(1667,122408425186410819356295234),(1668,140204444229816),(1669,13134644792563942072388),(1672,342311506240749574),(1673,108203214751036998244818985),(1676,936862535100989575),(1684,1148557009845149816),(1693,13134644792563807584292),(1699,14020097521898996146236),(1702,14093884491596093440062),(1703,76775054691294902970728598),(1704,208915598835819),(1705,118211594150023),(1706,1711436585662636061),(1708,139654956302364),(1710,1022632168554671294810721402902),(1718,122060220588179),(1721,13134604257418516668484),(1723,11363649242107862130708),(1725,8228216230858358964254),(1731,11806479192865621934111),(1734,1333121018260430853),(1735,13208413752811003355174),(1736,140202162446495),(1742,11437512780695877238815),(1744,9298167939327006572692),(1754,21104029996757999467943174895263260718),(1762,122060220809351),(1764,118211594346631),(1766,9408956502805039865976),(1770,1139548711078707320),(1776,136904298733751),(1778,9150409306713055330424),(1786,38388006981236198278955037),(1787,38387896287284599861264464),(1794,13134604257418516668452),(1798,4612194980714980483113),(1806,77380144848943670346776751),(1814,14094316844858177626215),(1816,118211594543254),(1824,68009752068149049088393352),(1826,11437445230550092947487),(1827,14899929286),(1829,2393557084698662332589892580884502),(1834,11363757332347545362452),(1837,15369691284),(1838,138003609215111),(1839,13208377720165357772847),(1841,1441220604597878813),(1844,1441187618913443871),(1846,15503909014),(1848,9408956494009484279928),(1849,4685909879623765975069),(1850,15385327715191205191781),(1854,7637744768021773295752),(1857,136901412290614),(1858,15089914069593136472110),(1861,1441205211435089968),(1870,206716575621238),(1871,1130507972356915350),(1872,51177428023221085793878941840464576518),(1873,136354542321692),(1874,139104864895072),(1877,139104864895063),(1879,140754200043703),(1886,507587455961990950708201242668),(1894,1144019320927789214),(1898,13135149197371475009572),(1899,62871780292670594393186440),(1905,124826276857168573564903465),(1909,14093884491596093415511),(1914,628943061603883831368224251945),(1920,963857191810539654),(1922,1441187618913329169),(1932,4612194980714175078429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743080 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121c718801d183d 0x164c4388b271406 0x2d4459881ff127a 0x1c0c34784030a4a) (w 0x35dc3b38bf90c26 0x22dc5648adb1166 0x20043ff8809168e 0x174c2ab8a4b152e)) (q (w 0x1d2c5b983b7074a 0x2dea00ec72b03da 0x4da02ec5571a9e 0x3184033893b003a) (w 0x123c24e8533097e 0x17407d8c1f0ee6 0x2aa435b8a130466 0x7c4c181a10b82))) (q (q (w 0x1fc1018a811556 0x9436b801314e6 0x9140de401d8002 0x260a040c0511426) (w 0x80c555808106b2 0x29cc00e8081836e 0x584110401d8002 0x1cd441489130486)) (q (w 0x209c40a817c813f 0x20fc121809b0b2a 0x1a3c11080271a22 0xda40b58b27063a) (w 0x27c5a388b70852 0x24ec39a8625012a 0x194c6308067151a 0x13dc24e85330426)))) (q (q (q (w 0x307c3b9848f09a6 0x1adc509805d01f6 0x1d2c4c181a10ba6 0x2aa439581ed003e) (w 0x80c2e08a811556 0x29cc5258a9700fe 0x20406f80e70dae 0x4c5398001003a)) (q (w 0x2d7c72a4001804a 0x43a009c3b901ca 0x34136401d801a 0x96006840a803f) (w 0x1e32013c00d05c5 0x3420e405d801a 0x25600683c68103 0x27e204dc00d088d))) (q (q (w 0x34602409f801a 0x1600680048163 0x27f206fc00d1385 0x3465240e7801a) (w 0x43e006871a81fb 0x49a0a2c00d182d 0x340da4127801a 0x56e0068b3882af)) (q (w 0x452095c00d0255 0x3402b4115801a 0x2d600680b480af 0x672006c00d0151) (w 0x48400040a980e2 0x5861248d768003 0x2be4314416b8fe6 0x5d61d683f516ee))))) (q (q (q (q (w 0x6dc1d6847f16ed 0x39cc4c041778e52 0x155c0d7417d92be 0x26b405b8900833b) (w 0x25ea05bc74b0c4a 0x1ca418180b70d6e 0x11dc4d88a08816f 0x17044ac41a380c2)) (q (w 0x6d60eb8000835f 0xe443a88b8f1221 0x1abc358885314f2 0x10043308e4b08f2) (w 0x68444b8a250206 0x2a444be87390ba6 0xd0423b83030caa 0x5860b0879a8343))) (q (q (w 0xc0c4c3816b12f5 0x40c29b8bd882d7 0x684330816b03b2 0x25640ec894082d7) (w 0x5ac07285c112ca 0x5ae1ef8655033a 0xe620b0c30302c1 0x1ce45628ee301e6)) (q (w 0x1aa40b08a3e81e7 0x258a0d0c655151e 0x68407281bd95aa 0x7644c285570da6) (w 0x5ac5568655151e 0x5ae0da800107be 0x115c29b812902c1 0x29a410b86a903da)))) (q (q (q (w 0x19842d98a6b14ee 0x432a816b0566 0x2b52094c1b507be 0x25644be81618da6) (w 0xc0c54880ff0d6e 0x341c44f40ff8aae 0xc9441d868b0132 0x21141fc8d510ece)) (q (w 0x13ec34a8aa11202 0xc0c354874b01e6 0x85c394834108ee 0x3fc2318bd90e7a) (w 0x41c24d40998caa 0x26604c83de820f 0x2a144ab8161016d 0x155c72d80ff08c6))) (q (q (w 0x26406d80e50caa 0x4a40da83df0002 0x2bb432489548133 0x25e44228e5b0236) (w 0x118c2e580f314d2 0x19540908a6b14ee 0x4a404c83df0606 0x34ea04cc1b50002)) (q (w 0xa9c45c80db079e 0x7b44d68685120e 0x2a3c330874b14f2 0x2a445118a0b0512) (w 0xa2451040b78caa 0x232079ca831412 0x22d202bc55700ae 0x195c5938709184a)))))) (q (q (q (q (q (w 0x38c400580570906 0x25bc2e985ab001e 0x2e2ab87350c1a 0xcc2478c610545) (w 0x38c472388350a1a 0x2c2d588e501be 0x1aa430685bd033a 0x391a005c55707be)) (q (w 0x15e28184b70b32 0x124c66e82c101a5 0x52c25f83010e12 0xcc2d1848f00ae) (w 0xdc46e48059009e 0xf7c0058a2d142a 0x198407985570c1a 0x13b42cc81348017))) (q (q (w 0x8c4249887d1c8e 0x2d745a58cdf148e 0x2c9c45e88b51062 0x36c60c81410906) (w 0x198407981ed0016 0x1cd41ef856b0aae 0x285a005c3df016e 0x2c5568a2f0512)) (q (w 0x28e402189568017 0x1a1415340438e6a 0x339c021408d83da 0xcc2d1848f00ae) (w 0x28841b88059009e 0x37243a58763011a 0x3a406f40338aae 0x3f42b08c45062e)))) (q (q (q (w 0x36c60c8141091e 0x189c0d18dc90066 0x15ac03086550cc2 0x155c1ef80b70c1a) (w 0x168c78c89648087 0x37243308147150a 0x10c5178a1706e2 0x2c1ef86550aae)) (q (w 0x10e0908a068017 0x2bbc0218eaf069d 0x48453540438016 0x2c04504404f8caa) (w 0x15e39486611776 0x48401982b90b41 0x1cd435480570cc2 0x15ac03083df009e))) (q (q (w 0x2c02180310e96 0x2e0da80010132 0x236c5c78a7d0c65 0x173c2e48e85116e) (w 0xe74585886710d6 0x7b439582f70cfe 0x2a1c53c81b71d16 0x11dc18182d500fa)) (q (w 0xce1f787390682 0x10e545835b14fd 0xb2a019c3ef0066 0x1a245f388f716fe) (w 0x3bd42aa82170e7a 0xc0c5488aa7150a 0xf2019c033009f 0x29e402bcc9f1c1a))))) (q (q (q (q (w 0x10c32a807d14d6 0x198402783ef0066 0x10bc32a8341046e 0xf440ce896e8067) (w 0x282c0bb82d5142a 0x692021c6551422 0x1cd45ae8adb1c5a 0x6bc547404f8d52)) (q (w 0x195453c817708f6 0x25ec0ce8a8280b3 0x6742e0894080fb 0x26140288962811b) (w 0x5dc03e847b011a 0x198402c82d507a2 0x5f202cc0330086 0x257a03ec1450b82))) (q (q (w 0xa9435e898100a2 0x29fc0f6807d154a 0xcc02180590cc2 0x10e0058001036a) (w 0x383423d8d591559 0x10c5538661150a 0x10e00081b50016 0x8dc50380571411)) (q (w 0xa444bc4057885e 0x5740ce8a6b146a 0x10c33086550242 0x16600081b50016) (w 0x25ec48083e3009d 0x5d453c8b7701c2 0x1ca470683ad0e96 0x198402b80590566)))) (q (q (q (w 0x40da80330caa 0x10c26f800b0086 0x132005c0430062 0x14dc2aa8d9d01f6) (w 0x2a0c18182170e7a 0xc632a8a15151e 0x3c6430086ff12b1 0x255a019ca7912fa)) (q (w 0x19cc37f874916da 0x28244bd83030c02 0x1bfc17840439442 0x118c51b896f1af6) (w 0xc432a80330086 0x255a019c3df0ef6 0x214c5a38aed0b7e 0x1cf42d38d9d001e))) (q (q (w 0x28243d28303042e 0x253c32a8a791442 0x13656a89588087 0x1342318ad505e1) (w 0xcc0218a371e32 0x1dec32a894f0062 0xce330801b07be 0x28dc4a78ad5002d)) (q (w 0xcc4908a21145a 0x5e1ef801b0cc2 0xce090837d143d 0x4940728ad512ad) (w 0x1472021c3ad1c1a 0x29fc1ad885f0176 0xeb40218a8b1422 0x19544a785570062))))))) (q (q (q (q (q (q (w 0x10bc11b8a190ef6 0xc63308017036e 0x2a94541847b0379 0xc840118214809b) (w 0x2dcc3ee870902be 0x6dc0728c0102a2 0x219c0dc81ed0e52 0x257a011c3ad0852)) (q (w 0x4043f58023065a 0x217c21488670666 0x10c5458a7f1302 0x6c6c8804d075a) (w 0x1840db8655129e 0x1984018856b0682 0x105c5344017802e 0x6c159812114e2))) (q (q (w 0x6d40058661002e 0xf6c4be400b8002 0x200bca6b1416 0x2aa2000c00b0cce) (w 0x2e0008a631d56 0x34a00dc00103dd 0x8e3a584950bb6 0x2a045518a3705bd)) (q (w 0xc600587630006 0x25842c585b50069 0x453180310772 0x832018c00b151a) (w 0x381467f80358052 0x1a143128c211a16 0x1d8c54b80031502 0x22e433d85db0e96)))) (q (q (q (w 0x298c480890715b6 0x2a02021c7290002 0x10c026c9ad0006 0x2aac00580310ec6) (w 0x2b2402640439546 0xc40218eeb1226 0x2c3b1800114c6 0x62021caa31556)) (q (w 0x70c026c5b10bd2 0x4531858b14e6 0x260c43781e31276 0x2ddc3e18adf121a) (w 0x1ca4021842f075a 0x298c555800b0ec6 0x4ba021caa30002 0xfdc56288bb0196))) (q (q (w 0x1b4422884b109a 0xee40098aed1612 0x36c4cc89611276 0x65457b81c90396) (w 0x29cc3d580c5006e 0xc54086250b16 0x28ac5518a971496 0x1ca43b1810b0606)) (q (w 0x453180310016 0xd4c17340038086 0xd82005c5f1031a 0x1c5c74f86cd0382) (w 0x16c454c87951406 0x2c0e887ab0826 0x7140e4831b1e02 0x29cc3d580c5006e))))) (q (q (q (q (w 0x18e4000807f0036 0x284c51584130062 0x3a8a001c0430006 0x36c342884904a2) (w 0xeb403f80371502 0x2a8c50985b31552 0x6c53980030086 0x4e00d8ea48017)) (q (w 0xc60e18ed715a5 0x19040fa849900e5 0x2a3414e86250c9a 0x1fa4412804505be) (w 0x4dc1f882cf106e 0x4146c3843b0882 0x151c01889830556 0x26f443388011182))) (q (q (w 0x1a1405382291276 0xdc54080db1c1a 0x2aa439483ad00fe 0x2a5c00583410026) (w 0xc0218aa314c6 0xe00d8a730002 0x29cc57b87bf0099 0x28ac00181730036)) (q (w 0x10e1bb80028017 0x72c00c851b15a5 0x2a4033893b02d2 0x1fdc4268807026e) (w 0x3940cb804303da 0x19742da8a8112c2 0x29cc2d987bf1552 0x2c4c181050036)))) (q (q (q (w 0xc0008a631456 0x10e0f68b728017 0x1d2c32e83771502 0x29cc2d98aa90e52) (w 0xc0008a630b9a 0x2584072800b0756 0x22ec76a86f0808b 0x2c34546884b057a)) (q (w 0x194c1bb81ed1326 0x524540804d87c6 0x1e9c569865d0d82 0x1ca42c58a730a8a) (w 0x11455580131552 0x258404583ab01ca 0x2c001800114c6 0x11400d853c808b))) (q (q (w 0x3941d585fa808b 0x1ca45c58aaa809f 0x2c1d580131552 0x225460d405792c2) (w 0x1a402382db0af6 0x1f7c0848843026e 0x1be44d989931d42 0xfcc1f4804f00ae)) (q (w 0x292c5558b4317ee 0x22c02286d7152e 0x2584072800b0756 0x2a040098aa90e52) (w 0xc0008a630cba 0x1b040268148808b 0x39400583ab0116 0x2aa4394854512c2)))))) (q (q (q (q (q (w 0x1e9c32e8a810026 0x6c5398003008a 0x16d400d8a7315a6 0x7a001c01b14e6) (w 0x1eac062400b8562 0x6e158801c8027 0x124c24f8c5f1519 0x2b62022ca971496)) (q (w 0x281418189230d0a 0xc000812d14ca 0x1364d88ad8808f 0x29745188a6114ce) (w 0x4b4532865514b6 0x75a027c0030002 0x40968a65024a 0x248450e40578006))) (q (q (w 0xee4023804f00ae 0x20cc0968a650356 0x11e001800114c2 0x11a027c1d70005) (w 0x162c4a940478b16 0x11e01780470002 0x15e2ee897116d5 0x166023838b0005)) (q (w 0x296c502846315b1 0x19e00186550002 0x19543308f1914f1 0x395408581d480d3) (w 0x76a039c303042e 0x3a0c03ec1ed02f6 0xee4072806900e6 0x13c03386551876)))) (q (q (q (w 0x2882033c3df0006 0x1954511866100fa 0x19c02780031bc2 0x19e02c804707be) (w 0xee407281a90249 0x1a6027805900ce 0x1d2c330804314fd 0x3941dc8729154e)) (q (w 0x4dc43888e88087 0x1ba44c0810514de 0x10bc78281330876 0x224317868f1526) (w 0x2d1c45d880710ce 0x264c0a8884b109a 0x198453f862503da 0x1ca407281a90086))) (q (q (w 0x298432a8a8b0772 0x164033804f00d2 0x10e02380030002 0x75c231866112ad) (w 0x19544ac8de11296 0x19e00185b312c6 0x11c0338661077d 0x10c4af804f00b2)) (q (w 0x4b453240438006 0xdfc2e08042808f 0x11e0008003008e 0xbfa02cc58b005d) (w 0xbfa033c07b00ee 0x13402340698232 0x195452d8a5d1462 0xc0168d0914ce))))) (q (q (q (q (w 0x101456c402d8002 0x1d8c0018001005a 0xbc027858b008e 0x10c2da80010856) (w 0xaca000c0030cce 0xe02001ca07193e 0xd7a016c0010e5a 0x16cc53240438446)) (q (w 0x2e16e800a808f 0x439282cd0645 0x13e15a8a66809b 0x296a039c0d71409) (w 0x35c532407b81ae 0x1fe06b897680fb 0x295a044c0d71439 0x35c52e408d81ae))) (q (q (w 0x29e06b8a308133 0x295a01dc5bd0075 0x35c52c40b7808e 0xbc09080b68177) (w 0x34e00080cb8b1e 0x299a070c12108f9 0x163c00040f3850e 0x42c680d281fb)) (q (w 0x3fe2c680b681a7 0x52080c1211461 0x256200ac0190b62 0x17fc0a9401985be) (w 0x46606b89528213 0x1eac08dc1c50029 0x49606b8a5714ce 0x7c2094c08900fe)))) (q (q (q (w 0x62096c74b0772 0x3f400cc02f0b6a 0x296a096c0d3025a 0x4a409682df002e) (w 0x6200bc0fd0002 0x5e07e801701ca 0xbc09081eb14b1 0x1aa423a82730d0a)) (q (w 0x1c943a188f116ba 0x409480010e5e 0x3961bb83de8033 0x16d441940198032) (w 0x34c07e8018825b 0x1a3c6b94017802e 0x163400b401997a6 0x48452e40178002))) (q (q (w 0x5c536858d025f 0x29aa00bc0fd0002 0xb7c52d413385be 0x4ce07e81330242) (w 0x303452384cb1855 0x1b6c5648b5d15b6 0x2ba43a188f311e2 0x439687250dae)) (q (w 0x34c09980e50e96 0xee43054017802e 0x4c0e489531066 0x404680d714ce) (w 0x4d607e80d30267 0x13434281eb0175 0x3e44a988330772 0x23406980d714ce)))))))) (q (q (q (q (q (q (q (w 0x1cc36b800101fa 0x23cc3f08ac9026a 0x1cbc392874311f6 0x35c027404d8002) (w 0x22416f807b009a 0x29b200bc001002e 0x163407e8017025e 0x163400040178002)) (q (w 0x3e6090812c809b 0x16d408c412d809a 0x3f4096802e825f 0xb7c4318292825b) (w 0x4b406983ad0242 0x407e804d011a 0xb423e4017802e 0xba016c12101a6))) (q (q (w 0x4016804d8b1e 0x3a016c0010b1a 0xb8421285b10292 0x98c49740fd8f4e) (w 0x4b62a2812114ce 0xe2409ac65310c5 0x35c15a865d0176 0x34c00085b701e6)) (q (w 0x268a0a0c02d002e 0x254c60d81a90476 0x35c2da83ad05aa 0x430687250252) (w 0x50401680d301f2 0x193c43140f9802e 0xb54706892d0176 0x439283ad033e)))) (q (q (q (w 0x254c1dc8292828f 0x3cc00981c91066 0x50407c81470112 0xb406b80d3002e) (w 0x16c405e414b8002 0x1cc209814b10c6 0x51c04481330f56 0x5c06980f301ae)) (q (w 0x1b5c3068001005a 0x402680f90282 0xb60e58012802f 0x6000858d002d) (w 0x17fc06089e505fd 0x16ac01d848f01be 0x3a00bc5570ad2 0x155c2df85ad0da6))) (q (q (w 0x5e2de8016817b 0xfc060c58d0195 0x260a069c6610002 0x3bc19d40df965a) (w 0x2c7c5be40f981ea 0x3e600080f88267 0x1ea0a0c65d0b6d 0xcfc0f283350c9e)) (q (w 0x24b408c839b0506 0x21bc60d88310e42 0xb543998e9d11f6 0x51e00080d30282) (w 0x6dc08c85b50119 0x23ec4378c1b028e 0x34c0a08e9d05aa 0xd0421782550e66))))) (q (q (q (q (w 0xf7a0a0c58d03d6 0xa0c4aa41478cba 0x52e0008e5b0242 0x1f941a6887d020d) (w 0x18fc34680210e1a 0xfe41ff82730c86 0x296c10b8ae90d52 0x2f5c1a0847714ba)) (q (w 0x23c456d8b5d11f6 0x51c06b87331d3a 0xb4046402181a6 0x35c533892f0b1e) (w 0x23ec4188217038e 0x1ec06987331d3a 0x193c0a380210112 0xfc2c681eb0282))) (q (q (w 0x1eac05a40218002 0x84039402d8002 0x16d402640218b1a 0x41e0a58952816b) (w 0x30c17f806302ad 0x25dc221889300ca 0xbe4407848d0b4a 0x221c0908a5b143a)) (q (w 0x1cb43a188fb10de 0xc3c32780d30e42 0x18e00084c50202 0x49444082070245) (w 0x23ec43788870112 0x123439788930e86 0x18c079807b01ae 0x13432e84c5020e)))) (q (q (q (w 0x193c06987210b1e 0x8405a800103d6 0x1984000803f0b1a 0x29dc0b68a1e8043) (w 0x2b146ae403f8002 0x1d403c82fe80c7 0x1ee000820080f3 0xcea05ac001066d)) (q (w 0x419c40d38002 0x41e00089728203 0xcf2091c001101d 0x419f41418002) (w 0x52e0008282828f 0x3da077c00101dd 0x407a40f78002 0x54600081f681eb))) (q (q (w 0xc420a9c001061d 0x416441578002 0x57e00086de82bb 0x1baa0b0c00102f1) (w 0x443041698002 0x5ce000819282d7 0x2202013c001004d 0x402e41758002)) (q (w 0x5de000890480bb 0x105204ac0010129 0x44f541798002 0x5f600089ee82f7) (w 0x27c204dc0010135 0x44f9418d8002 0xe600080388327 0x223a04fc001013d)))))) (q (q (q (q (q (w 0x4002419d8002 0x28e00080a2800b 0x222a0cfc0010fb1 0x44fd41a18002) (w 0x39e00080e68347 0x224a0d2c0010e01 0x455b41af8002 0x6e60008206836b)) (q (w 0x26da0dec0011535 0x41b641c18002 0x74600083ca838b 0x9d2093c001024d) (w 0x406c41d38002 0x756000831481b3 0x7f20ecc00104c1 0x400441db8002))) (q (q (w 0x77e000832a8013 0x5b20f1c00103f5 0x4067416d8002 0x34600080d0819f) (w 0x502000c0010019 0x1ce4387400d83ca 0x7ae1598aa883cf 0x29ca0f6c4ad14c5)) (q (w 0x6c23741f1811a 0x1eac0e881c90256 0x2260448a2a8037 0x284a095c25b0469) (w 0x2a8a0e4c72d0e72 0xe402481d186ee 0x163c53140498042 0xbfa024c02f0092)))) (q (q (q (w 0x3bc08481a1162a 0x265200bc0170b7a 0x2584554874b0e4e 0x8454080bd002e) (w 0x45c6a78d6c817b 0x1dec0d08dc905fe 0x28c17f41098aae 0x39c6d041f5836a)) (q (w 0x31140a280511aa6 0x1462ab811d0c12 0x39e07780f705fd 0x34a028c0510211) (w 0x298a084c0f703b6 0x45c0e0411d84f6 0x34408482ff01de 0x6c2077c15303be))) (q (q (w 0x206c1c381810a0a 0x1fe40d9891b17ae 0x2a3435486251a9a 0x841f78a81152e) (w 0xb3c01c81c905be 0x219473481b71752 0x284c08185d30986 0xfbc05e80211306)) (q (w 0x474024804d1426 0x178c50f4049805e 0x12608e80510092 0x5740da815b1889) (w 0x12a028c1a103aa 0x12e0ea82b103c6 0x5740da85571701 0x7a05ec01703aa))))) (q (q (q (q (w 0x51c0ab824f0576 0x146425f856703b2 0x56c01d80bd0a1a 0x14402f804b00b6) (w 0x6d403381a105fe 0x51a00fc1d502ba 0x40fa403b83b6 0x12e0ea815301a2)) (q (w 0x6d417f80f70075 0x39b456380de8077 0x26c44808a8d15b6 0x12c50981d11232) (w 0x1d2c5408a971496 0x29cc02481a11552 0xe4010804d14c6 0x17e010804d14e6))) (q (q (w 0x184c546822b1151 0x115422981ad05be 0x2a8c1f1815d02aa 0x14ac6fb40bd8042) (w 0x8b449d8b8f151a 0x4fc09e80bf052a 0x2c21684f70a1a 0x1d6c6ea8e5d037e)) (q (w 0x2a8c05e87130e92 0xf8c7668377012e 0x72402d807701f6 0x12c01d8051003e) (w 0x2a04525877b03aa 0x6ac2de81a102ba 0x260c2e985c112c2 0xe40108a73002e)))) (q (q (q (w 0x17c0268a6314e6 0x5e0eb80210092 0x5a41b1822501cd 0x7e0a981090186) (w 0x5e0108039002d 0xba024c27f0415 0x85c27c4017802e 0x14601080388097)) (q (w 0xd9202dc4a105fd 0x17e0ef82230842 0x25e0ef8225189d 0x88c11280950075) (w 0x16400b409583be 0x2f60bb820a802f 0x296405fc121002d 0x1a402f40c38042))) (q (q (w 0x54c084809f1466 0x30e2c680c280d3 0x29fc06186671501 0x1c8c00c40c38042) (w 0xc240dd893d1662 0x177c2ec82a10e1a 0x50c3e681e70cea 0x2f5c1a08477039e)) (q (w 0x23cc56488b711f6 0x1cb406187230e86 0x11c00b40198e96 0x6a40644047817e) (w 0x5c2da895311a6 0x287402380c30e46 0x9c01d40c9817e 0x46c00c897681a3))))))) (q (q (q (q (q (q (w 0x183406480b70f7e 0x5a00cc0bf002e 0x38400b40c98b66 0x16d400b40df8336) (w 0x287406f804681c3 0x6450280af017e 0x5a00cc017017e 0x6600c80af898a)) (q (w 0x37e051820b0169 0x2fc00c866714c5 0x2be2c68019815e 0x3de2b5860d01fd) (w 0x1c9c4b0808b1be9 0x2aa400b85b50186 0x7aa07fc0170b66 0xfec00b41178b66))) (q (q (w 0x4040a58960823b 0x67a0a1c39b0766 0x39c17f8177029a 0x46a0a2c1090076) (w 0x48c093414d8f7e 0x2bc07f8a12824f 0x2d0405480a081ff 0x4f43f2883b0fe2)) (q (w 0x344c0bf81810932 0x1ad446288071032 0x31b4632885710b2 0x13dc31282171c8a) (w 0x1e2c329800f151a 0x2a5c39b80c30b62 0x1d2c3df810b1496 0x642ee85b31552)))) (q (q (q (w 0x25840cb8a130802 0xddc07f8a2b0b6a 0x3e00b8545015e 0x35cc70280290139) (w 0x216445b825f1032 0x189410b8e450aea 0x1bc43298683151a 0x1c9c0858a4b152e)) (q (w 0x2a3406d8164813b 0x117c32981570202 0x27415e80b108b6 0x27603881971552) (w 0x1e2454680c71235 0x2b4c04e86a70d7e 0x1d2c3df87370186 0x642ee85b31552))) (q (q (w 0x16d44b08a130802 0x72c49d854506ee 0x28ac00b8983001e 0x28ac0a680af01fe) (w 0x3e00b80af01fe 0x16cc55483b3175d 0x260c00b80e112c2 0x2f4069409d9456)) (q (w 0x181470e40a18042 0x2c6010802708b6 0xbac14584970151 0x5f4051820b01b6) (w 0x16c456980b102f6 0x48c08285dd0e6e 0x24ec2d98aa90e96 0x2743df805d0396))))) (q (q (q (q (w 0x260c007837702a6 0x5c00c8545015e 0xbac10540bd8042 0x2c40bd80a308ce) (w 0x2f41f185b115a6 0x1742d981230a8a 0xddc0a9809d0f7e 0x2bc00c8017001e)) (q (w 0x1c9c049405d8042 0x2761d980938186 0xecc3a586c31561 0x379443782ac817b) (w 0x2ddc05583af121a 0x2f449d81c315a6 0x1c9c1d9809d07c6 0x16d44b085b31552))) (q (q (w 0x241bb80c30a8a 0x5c02e81271456 0x3e333800f015e 0x17630680f7022d) (w 0x27600787d30031 0x16d44328e6312bd 0x2a2c10b8347158a 0x5c064803d0caa)) (q (w 0x64007810b013a 0x6604e81d707de 0x24a057c1d70139 0x16d44af83b30012) (w 0xf400780191422 0x24e04e80170192 0x6741af812b03e9 0x2f60e281530caa)))) (q (q (q (w 0x16d405e83e30125 0x27400b80c9085e 0x2bc00780191422 0x12a007c00f07be) (w 0x29e400cc00f0d52 0x9aa025c0211412 0x3c16a801919da 0x2fc4428a588033)) (q (w 0x24e0108047001e 0x2763ef881d02a1 0x1a1439386a901d5 0x1cd40eb80af801e) (w 0x29640498a6303da 0x11e0108047017e 0x11a049c0290139 0x1240c9409d8b1a))) (q (q (w 0x48c0a980a3016a 0x292400740498042 0x195402540a3808e 0x75c010809d1502) (w 0x12e010809d1502 0x18bc4488029000d 0x22dc296810d1a16 0x244c16c8cff17ae)) (q (w 0x142422281711236 0x1d2c00b860d07de 0x1aa401186850e4e 0x3c64b84990c4a) (w 0xecc5e24007808e 0xfbc07089610116 0x1a14393874b1426 0x183404e80c903d6)))))) (q (q (q (q (q (w 0x8e025800f002e 0x256467681a9056d 0x1cdc1f7810b000e 0x2740f58685008e) (w 0x1e00780170c1a 0x77464b821f09a1 0x33a45068a0b11de 0x8c32a80e1000e)) (q (w 0x5c30680c903d6 0x11dc04e8047001e 0x16d400c40078096 0x1954306809d03d6) (w 0x2f4c6da4019802e 0x30fc0ee86070ba2 0x1aa431284310cb6 0x195400c8a0d1416))) (q (q (w 0x1c9c3a584770e6e 0x3240f5804b0d0a 0x3c16a860d013a 0x6600b8007008e) (w 0x284c13583b31d45 0xb5406481eb0032 0x5c306804b000e 0xf82003c09d001e)) (q (w 0x6604e801703ae 0x1aa432d8093084d 0x74c4894023801e 0xaf423283e3159a) (w 0xe9c1dd8af70046 0x5c306839b0146 0x1c9c51581d5152e 0x3c540818f0d0a)))) (q (q (q (w 0x284c00380190e96 0x2102011c021013a 0x241c1a18b5d0aee 0x13444a488ef1202) (w 0x1aa431280231a8e 0x1d2c0238737001e 0x27454087271426 0x258411c80210032)) (q (w 0x75c04e80170b6a 0x8e04e811c8033 0x151c05280751c81 0x2ac06a80788097) (w 0x17a41328e7d075e 0x3c36b85a50b62 0x3a03cc017013a 0x1a9c1c1408b9942))) (q (q (w 0x994056851f0d32 0x1b5c24184890bd2 0x1694007809d1502 0x642052c021002e) (w 0x12fc02980550c2e 0xb5c00b8015014a 0x2ae007809d1276 0x3c34287270115)) (q (w 0x2ae25380aa8117 0x20c40d2800d1159 0x1144d6890d17ae 0x2ac07385b104ca) (w 0xb5c04585210b4a 0x118422c80791276 0x1cdc36b8015089e 0x260c023810b001e))))) (q (q (q (q (w 0x2a0400b85b50146 0xbfa006c021013a 0x940a381b500f6 0x12c03c80e70892) (w 0xaf416b893b004b 0x5c00a809d001e 0x62c2d885e88097 0x29425f805300aa)) (q (w 0x4425380ab072e 0x4600b85a5013a 0x69445681e501a5 0x26b44868bd71062) (w 0x39c2d88265008a 0x22c29085a50022 0x3c39b86d71276 0x28c4c180470216))) (q (q (w 0x8400b809d1502 0x5c01280148023 0x11740ab80de804b 0x2cc01282e91932) (w 0x54006804b0022 0x16d40518af71306 0x2bc5468a2b0c1a 0x5c00c80470e6e)) (q (w 0x27400380231502 0x2bc511400d8042 0x1c02387371442 0x3432a80230032) (w 0xbbc4bd40118042 0x84023800f14f2 0x28c057897c802b 0x11c39b811b002a)))) (q (q (q (w 0x1ef432a80230032 0x3600b800d0022 0x282c0018057187d 0x282432a81070f7a) (w 0x640068a1313fe 0x3c00b860d000e 0xe010809d008e 0x1e04e83e1002d)) (q (w 0x2a3404b83e309a1 0x1a46f282df028a 0x10bc0a1816f1306 0x2745408047001e) (w 0x54c08480070ec6 0x36010800303be 0xe6c4898e7502bd 0x1d2c00189491856))) (q (q (w 0x3c00386850e4e 0x46010809d1502 0x342000c0010075 0x10446f2809700be) (w 0x2a3400885dd1306 0x11c0068a2b05be 0x77c0a98109013a 0x1c9c09c400d8006)) (q (w 0x27454080070d0a 0x46010800f001a 0x11c00782d502c5 0x244a00ac00d000e) (w 0x8bc1f18cf311fa 0x9c0bd81f503ca 0x545158123079a 0x3c540868502a6))))))))) (q (q (q (q (q (q (q (w 0x2a3402380070006 0x56010809d0022 0xecc4438af91a8d 0x3c003809d1502) (w 0x122003c021001a 0x2bdc09183cd004e 0x54c00b860d1456 0x44546800d0006)) (q (w 0x3604e80151306 0x27400680071d45 0x360eb8007802e 0x3b4434852f02d5) (w 0x5cc1cd825b18a2 0x23b44bd811305fe 0x6741af820f046a 0x54c34983e302c2))) (q (q (w 0x1d8c00381c50caa 0x3c16a8b4f085e 0x240118047001a 0x2f12008c0210006) (w 0x38405e8ced07c6 0x10bc006874b0ec6 0x1a1439380030012 0x1c32a801114f2)) (q (w 0x460108023001e 0xc0038de1002d 0x1c9c09c800c8007 0x440018a210d0a) (w 0x288c0108023001e 0x1c32a80110006 0x2a042c680ba8007 0x1edc6c740078042)))) (q (q (q (w 0x34a4554400d8006 0xc0608aab14c6 0x3045548ea50b16 0xddc0e985b6801f) (w 0x6a460d825d04d2 0x4842da811911a6 0x2643938625085e 0x23cc45b88fb10de)) (q (w 0x18e408f800f0b12 0x462c7808d000e 0xbfc6d080f501d1 0xfb415b401581ce) (w 0x31144c1868501f6 0x37342528b171546 0x7e44b083b3002a 0x155c4a781f1036e))) (q (q (w 0x298c3b181210342 0xada00bc0031556 0x10ea00cc6910762 0x5a011c3a107ca) (w 0x1c00786390c4e 0x840088a130e7a 0xada00bc58d0023 0xda012caa30d0a)) (q (w 0x92013c14b06ee 0x260c15583ed06ee 0x2aac01389610766 0x151c01840258006) (w 0x39c03b84911276 0x941bb8aa3006e 0x1c02c802712c2 0x2aac31c829d001e))))) (q (q (q (q (w 0x4400b8a130216 0x5e460140078006 0x2041af400f85fe 0x1f453380cf012a) (w 0x163400181df02a6 0x46003842f01de 0x77c0a984230085 0x3e073800e802f)) (q (w 0x8141f1835f044a 0x1fc00b809f0232 0x18e43138a67003e 0x42421780ef0e5e) (w 0x84001815303be 0x4600380110b1a 0x2040f1811502bd 0x8941b1835f00aa))) (q (q (w 0x54c084809f001e 0x2aac007c01703be 0x18e431380070022 0x1e0108003085e) (w 0x462c6800301e5 0xb1420480930abd 0x8c34283b3131a 0x2b2445b81a91836)) (q (w 0x23ec479886f0196 0x4641bb85b70e86 0x2ef42c7808d0b6a 0x1c8c04c80d7140a) (w 0x5e2c680210176 0x8e200fccef1231 0x2a4200bc017000e 0x840018627001e)))) (q (q (q (w 0x45402a80e68047 0x2b2c0f180b501a6 0x89c1b1835f0022 0x54c003842f0046) (w 0x452011c01703be 0x3e405a82ff00aa 0x30d4012c1df02a6 0x20421281e301de)) (q (w 0x2a34113836306be 0x54c0ef80231556 0xc2178007002e 0xd4702400783ae) (w 0x5e3428d0b1626 0x4600180111555 0x12fa011c00701c9 0x19c0ad8dc501e2))) (q (q (w 0x120c1cd81af0076 0x75456486990eda 0x6842ab80071456 0x446948aa90d0a) (w 0x2e2013c0211502 0x3814005807705e6 0x189c54680d9002a 0x155c0038a2b03aa)) (q (w 0x1a1439381a10406 0x2a040088d291552 0x1ac75e400b8042 0x397c4638d551146) (w 0x23044848983080e 0x22ec58b8dc51156 0x2c00a8625004e 0x6ac16f8627151a)))))) (q (q (q (q (q (w 0x2aa44b087270d0a 0x155c69482030342 0x2a0454b860d0022 0x163c50981ef0042) (w 0x74a005c4770046 0x287200acac91146 0x9e06b80070b1a 0x2da018c00b005d)) (q (w 0x397c00a403580ba 0x186400f403b8c4a 0x23ec4798bd71592 0x49424580130b12) (w 0x1eac06b80bb00e6 0x13a200fc0210006 0x10e34580870a52 0xe3c10d83fd06a1))) (q (q (w 0xec4648bd7002a 0x242a00acac90d0a 0x4fc2eb89190b2e 0x7a01dc5510e9a) (w 0x9c01880350b1a 0x35c5de80230016 0xe9c49b401f8022 0x187468c8ad2804f)) (q (w 0x56201ac4830063 0xeec04287d70276 0x10c0138b31098e 0x22ec45c88131212) (w 0x2a5c01a8d0b117a 0xec02086850e4e 0x48453188c11626 0x5a01ac0211502)))) (q (q (q (w 0x5e3938d0b090a 0xac02181f31661 0xb4413e402b8106 0x12140148b310776) (w 0x22e448480270056 0x1b400b88bd1176 0x2c4c72f80350106 0x11dc31280151182)) (q (w 0x69c3428727152e 0x42c5de802d1276 0x39c03b80db1426 0x298c01d86d7006e) (w 0x25840098af70242 0x4451581d50036 0x1c0058a7307c2 0x84011801f1502))) (q (q (w 0x2e00f82df151a 0x9200ac5530f9d 0xd7c1b1899703c6 0x54c0848007044e) (w 0x6e4000400783be 0x77c0038627001e 0x75c01080110016 0x1e3258aa68003)) (q (w 0x2e00083ed0221 0x3e35383e30199 0x1f2a003c003000d 0x2a9c3dc80030242) (w 0x1e001800714ee 0x164008c0510001 0x5c1e28a72802f 0x59c006401b809a))))) (q (q (q (q (w 0x7e02c8038801b 0x61c05081a11869 0x6e404d800501ce 0x199c515812302ea) (w 0x16000815307be 0x269c169812d12ed 0x1c8c03e83b3125a 0x298c2d98a5912a6)) (q (w 0xc0908bbd0626 0x1634011c0210002 0x16d43d380c5032a 0x38c09b40258cce) (w 0x21a4185880300de 0x2abc099814f0032 0x6600083b307da 0x5fc466813d0fc9))) (q (q (w 0x1e6c62485710d72 0x216446288191a26 0x194c5468e4510ae 0x2a0454b82c7057e) (w 0x400183ed0216 0x194c54640298042 0x10dc4328ac51c8a 0x6544c183ed0052)) (q (w 0x2aa41d987a7018a 0x433389610b66 0x67c0c6805a8053 0x6240c18ad116b2) (w 0x2b4c0a486c1030a 0x1e9c06286670bea 0x8c0128a130052 0x3145de85b5032a)))) (q (q (q (w 0x48400387a70cce 0x323c25f40238036 0x4dc21b8493047e 0x231440388651a26) (w 0x215c42c8ac5116e 0xfb45be80750aea 0x42c2178981039a 0x65410b8a7f0c4a)) (q (w 0x592012c0210002 0x29ec49c802980e2 0x1ba4012402b8002 0xf439383b30056) (w 0x1944af85b3032a 0x52c0738a8b018a 0x19543d1809101b6 0x23c2c68aa3006e))) (q (q (w 0x8c53f8a11098a 0x6c0908007085e 0xa2c0a340238042 0x7422684510de2) (w 0x2b4c0a486c10162 0x3142a286670b62 0x3c722401d8f4e 0x2a43ff8ac500c6)) (q (w 0x24ec10b801d01b6 0x1d8c32981cb151a 0x2bdc1f08a2b0216 0x3145de858d1426) (w 0xf7c02787a70cce 0x48430680070046 0x3e00180010036 0x8f41b38b4103c1))))))) (q (q (q (q (q (w 0x2334006820f0432 0x2d7432987e514b6 0xb1c66b886f1012 0x23c41f183f107ce) (w 0x1d0c102892d11f6 0x184053800902a6 0x840008a590682 0x234c4a98977026a)) (q (w 0x84604807d085e 0x16d42d981210b1a 0x1c00d800f01fa 0xa2c1478140801b) (w 0x2b4c17686c10de2 0x54c2d88e71021e 0x762a287a7037a 0x39c03a85670061))) (q (q (w 0x3f40e6800d003a 0x6f43d380c50b6a 0x10bc00d8007001e 0x1c00781bd107a) (w 0x1634027400d8036 0x484007800d000a 0x16001801b000e 0x6e461a80e70141)) (q (w 0x7c53b400782ea 0x3601080030002 0xfea007c017005d 0x4ba00bc00f0182) (w 0x23ec43788870b1a 0x6e00080051d3a 0x1a140a584d712c1 0x2aac00eca81006e)))) (q (q (q (w 0x5c36b8bbd0036 0x40078121000a 0x254a00dc0030042 0x296414087530296) (w 0x409086d714ce 0x2a1200fc0030042 0x84000800308e2 0x2504374891c8047)) (q (w 0x252c0b2800b00e2 0x96000865512b2 0x414005801914f1 0x1d4c504400b8042) (w 0x24ca00cc0210002 0x1d4c010897b0dd2 0x42c005813700e2 0x200c46d8c530032))) (q (q (w 0x94443886910d6 0x31406d814b032a 0x30ec01187a30502 0x11dc00d8655003e) (w 0x5c00782d50dae 0x2aaa005c001000a 0xc0908a670b1a 0x219c37e8ca68033)) (q (w 0x254c4698887125a 0x298c52c87210b6a 0x2409082d5085e 0x72004c0210002) (w 0x1b5c00c80090b1a 0x2c0028017001e 0x2592004c0210002 0x2a1410487530346))))) (q (q (q (q (w 0x3c0058009037a 0x40018005002e 0x2ec54040098042 0xe40f8400b8042) (w 0x3e02c80010042 0x36340f480dd0421 0xb5c45680a9038e 0x4c08181cb125e)) (q (w 0x1406b812914ce 0x46404c800b0c1a 0x3c00480890b6a 0x2b2401380030002) (w 0x23ec47988091062 0x1a1439981191d3a 0x1400580730b6a 0x3043908477001e))) (q (q (w 0x48c003400b8b1a 0x24044812514ce 0x183406b800b02a6 0x16340018001001e) (w 0x4c400a87d0800f 0x71c6c681e90616 0x20145628bf5115a 0x2a45098bbd0ffe)) (q (w 0x41402081b905ae 0x2bdc06d80e71276 0x183400980370396 0x25845258a81152e) (w 0x2aac0908a630b6a 0x1b5c00780091456 0xc0008007000a 0x4401940078042)))) (q (q (q (w 0x1c0048a2f143a 0xe401f400b8006 0x8400080070012 0x2c08388230006) (w 0x244c7400b800e 0xa4494400f8016 0x2c00286d714f6 0x2400386551446)) (q (w 0x6641de40018002 0x65406d800101ce 0x6f44ff87a3018a 0x2451780070502) (w 0xc00286d7001e 0x28bc00782810ace 0x1c00480050dae 0x1c0b680018006))) (q (w 0xc411800c8007 0x38001020e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h64 h76 h100 h106 h110 h116 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z4051,Z926,Z926⟩,Z1572,Z2427⟩,⟨⟨Z247,Z3649,Z247,Z247⟩,⟨(R u85 Z1104 85),Z4145,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u12 Z517 12),Z3873,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1235,(R u37 Z1969 37),(R u57 Z2921 57)⟩,⟨⟨Z749,Z3977,Z749,Z749⟩,(R Z1445 u76 76),(R (R Z2219 u108 108) u123 123),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z962,Z4071,Z962,Z962⟩,Z1596,(R Z2486 u108 108)⟩,⟨⟨(R Z323 u5 5),Z3739,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1142 21),Z4161,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u100 Z1798 100),Z2802⟩,⟨⟨(R Z559 u76 76),Z3898,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1310 u28 28),Z2011,(R u57 Z2947 57)⟩,⟨⟨(R u12 Z784 12),Z3998,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1504,(R u101 Z2316 101),Z3295⟩⟩,⟨⟨⟨Z88,Z3534,Z88,Z88⟩,⟨(R (R Z1011 u28 28) u52 52),Z4092,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,(R (R Z1632 u28 28) u64 64),(R Z2618 u52 52)⟩,⟨⟨Z403,Z3786,Z403,Z403⟩,Z1188,(R u37 Z1873 37),Z2840⟩,⟨⟨Z631,Z3940,Z631,Z631⟩,Z1341,(R u100 Z2050 100),Z3052⟩,⟨⟨Z811,Z4015,Z811,Z811⟩,Z1529,(R u110 (R u106 Z2374 106) 110),Z3311⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3610,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1064 85),Z4129,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1650,(R u116 (R u100 Z2687 100) 116)⟩,⟨⟨Z465,Z3832,Z465,Z465⟩,Z1216,(R u37 Z1908 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z698,Z3958,Z698,Z698⟩,(R Z1390 u123 123),(R u121 Z2109 121),Z3155⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4033,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1552,Z2404,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,Z4057,Z931,Z931⟩,Z1580,Z2432⟩,⟨⟨(R Z270 u5 5),Z3665,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u85 Z1108 85),Z4149,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u106 (R u100 Z1749 100) 106),Z2766⟩,⟨⟨(R u12 Z521 12),Z3877,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u57 Z1248 57),(R u37 Z1974 37),(R u57 Z2925 57)⟩,⟨⟨Z758,Z3981,Z758,Z758⟩,(R u21 Z1455 21),(R u44 Z2229 44),Z3237⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3509,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z979,Z4075,Z979,Z979⟩,Z1600,Z2541⟩,⟨⟨Z334,Z3758,Z334,Z334⟩,⟨(R u85 Z1157 85),Z4165,(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z1808,Z2811⟩,⟨⟨(R u12 Z567 12),Z3903,(R u12 Z567 12),(R u12 Z567 12)⟩,(R Z1314 u28 28),Z2027,(R u57 Z2953 57)⟩,⟨⟨(R u12 Z789 12),Z4002,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1511,(R u110 Z2359 110),Z3299⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1019 116),Z4096,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1636,(R u116 Z2626 116)⟩,⟨⟨(R u1 Z411 1),Z3792,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1194,(R u101 Z1889 101),Z2850⟩,⟨⟨Z647,Z3944,Z647,Z647⟩,(R Z1363 u28 28),(R u100 Z2056 100),Z3105⟩,⟨⟨Z819,Z4019,Z819,Z819⟩,Z1537,Z2385,Z3315⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3616,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u85 Z1069 85),Z4133,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1655,(R u116 Z2691 116)⟩,⟨⟨Z476,Z3839,Z476,Z476⟩,Z1222,(R Z1931 u46 46),(R u116 Z2886 116)⟩,⟨⟨(R u110 Z707 110),Z3962,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1421,(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3180 u64 64)⟩,⟨⟨Z896,Z4037,Z896,Z896⟩,Z1557,Z2412,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z4061,Z941,Z941⟩,Z1585,(R u44 Z2442 44)⟩,⟨⟨Z289,Z3690,Z289,Z289⟩,⟨(R u85 Z1112 85),Z4153,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u106 Z1758 106),Z2771⟩,⟨⟨Z531,Z3881,Z531,Z531⟩,(R u121 Z1268 121),(R u101 Z1988 101),(R u57 Z2929 57)⟩,⟨⟨Z775,Z3985,Z775,Z775⟩,(R u21 Z1467 21),(R u44 (R (R Z2244 u36 36) u42 42) 44),(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3515,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,Z4083,Z983,Z983⟩,Z1608,(R Z2565 u52 52)⟩,⟨⟨(R Z352 u69 69),Z3763,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1167 85),Z1817,Z2815⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z3909,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,Z1326,(R u100 Z2042 100),(R u57 Z3002 57)⟩,⟨⟨Z793,Z4007,Z793,Z793⟩,Z1515,(R u110 (R u106 Z2366 106) 110),Z3303⟩⟩,⟨⟨⟨Z113,Z3572,Z113,Z113⟩,⟨(R u116 Z1033 116),Z4100,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1640,(R u116 Z2678 116)⟩,⟨⟨(R u65 Z440 65),Z3823,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1198,(R u101 Z1894 101),Z2855⟩,⟨⟨(R Z669 u69 69),Z3948,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1367,(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨⟨(R Z826 u76 76),Z4025,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1541,Z2391,Z3321⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3620,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u21 Z1077 21),Z4137,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1659,Z2700⟩,⟨⟨Z502,Z3858,Z502,Z502⟩,Z1226,(R u110 (R u101 Z1939 101) 110),Z2909⟩,⟨⟨Z718,Z3966,Z718,Z718⟩,Z1427,(R u44 Z2175 44),(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z901,Z4043,Z901,Z901⟩,Z1561,Z2416,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z946,Z4065,Z946,Z946⟩,Z1589,(R u110 Z2465 110)⟩,⟨⟨Z300,Z3724,Z300,Z300⟩,⟨(R u21 Z1131 21),Z4157,(R u21 Z1131 21),(R u21 Z1131 21)⟩,Z1785,Z2794⟩,⟨⟨Z555,Z3885,Z555,Z555⟩,Z1282,(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨⟨Z779,Z3990,Z779,Z779⟩,(R u85 Z1488 85),(R u110 (R u101 Z2304 101) 110),Z3291⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3522,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z990,Z4087,Z990,Z990⟩,(R (R Z1628 u28 28) u64 64),Z2594⟩,⟨⟨Z379,Z3778,Z379,Z379⟩,(R u85 Z1171 85),(R u116 (R u100 Z1854 100) 116),Z2830⟩,⟨⟨Z618,Z3914,Z618,Z618⟩,(R Z1337 u122 122),Z2046,(R u57 Z3012 57)⟩,⟨⟨Z797,Z4011,Z797,Z797⟩,Z1519,(R u110 Z2370 110),Z3307⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4125,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1645,(R u116 (R u100 Z2683 100) 116)⟩,⟨⟨Z455,Z3828,Z455,Z455⟩,Z1202,(R u101 Z1901 101),Z2862⟩,⟨⟨Z692,Z3954,Z692,Z692⟩,Z1375,(R u121 (R u106 Z2096 106) 121),(R u121 Z3137 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4029,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1545,Z2398,Z3328⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3639,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u21 Z1085 21),Z4141,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z506 u76 76),Z3862,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1231,(R u37 Z1959 37),(R u57 Z2917 57)⟩,⟨⟨Z740,Z3972,Z740,Z740⟩,Z1435,Z2185,(R Z3206 u122 122)⟩,⟨⟨Z906,Z4047,Z906,Z906⟩,Z1566,Z2421,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z927,Z4052,Z927,Z927⟩,Z1573,Z2428⟩,⟨⟨Z258,Z3651,Z258,Z258⟩,⟨(R u85 Z1105 85),Z4146,(R u85 Z1105 85),(R u85 Z1105 85)⟩,Z1712,Z2753⟩,⟨⟨(R u12 Z518 12),Z3874,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u57 Z1239 57),(R u37 Z1970 37),(R u57 Z2922 57)⟩,⟨⟨Z753,Z3978,Z753,Z753⟩,(R Z1446 u76 76),(R (R Z2220 u108 108) u123 123),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z967,Z4072,Z967,Z967⟩,Z1597,Z2488⟩,⟨⟨(R Z326 u5 5),Z3752,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1144 21),Z4162,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u100 Z1799 100),Z2803⟩,⟨⟨(R Z560 u76 76),Z3899,(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1311 u28 28),Z2019,(R u57 Z2948 57)⟩,⟨⟨Z785,Z3999,Z785,Z785⟩,Z1506,(R u101 Z2317 101),Z3296⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1013 u28 28) u52 52),Z4093,(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,Z1633,(R Z2619 u52 52)⟩,⟨⟨Z404,Z3787,Z404,Z404⟩,Z1189,(R u37 Z1875 37),Z2841⟩,⟨⟨(R Z643 u5 5),Z3941,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1352,Z2051,(R (R (R Z3074 u28 28) u52 52) u64 64)⟩,⟨⟨Z812,Z4016,Z812,Z812⟩,Z1530,(R u110 Z2375 110),Z3312⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1065 85),Z4130,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1652,(R u116 Z2688 116)⟩,⟨⟨(R u12 Z470 12),Z3833,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1217,(R u37 Z1911 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z703,Z3959,Z703,Z703⟩,(R Z1391 u123 123),(R u110 (R u106 Z2148 106) 110),Z3158⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4034,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1553,Z2408,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z4058,Z932,Z932⟩,Z1582,Z2433⟩,⟨⟨Z284,Z3668,Z284,Z284⟩,⟨(R u85 Z1109 85),Z4150,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u100 Z1751 100),Z2767⟩,⟨⟨(R u12 Z522 12),Z3878,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u57 Z1251 57),(R u101 Z1985 101),(R u57 Z2926 57)⟩,⟨⟨Z772,Z3982,Z772,Z772⟩,(R u21 Z1456 21),(R u44 (R u12 Z2230 12) 44),Z3240⟩⟩,⟨⟨⟨Z61,Z3510,Z61,Z61⟩,⟨Z980,Z4076,Z980,Z980⟩,Z1603,Z2560⟩,⟨⟨Z335,Z3759,Z335,Z335⟩,⟨(R u85 Z1158 85),Z4166,(R u85 Z1158 85),(R u85 Z1158 85)⟩,Z1809,Z2812⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z3904,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1315,Z2031,(R u57 Z2955 57)⟩,⟨⟨(R u12 Z790 12),Z4003,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1512,(R u110 (R u106 Z2361 106) 110),Z3300⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3568,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u116 Z1022 116),Z4097,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z1637,(R Z2646 u123 123)⟩,⟨⟨Z429,Z3817,Z429,Z429⟩,Z1195,(R u101 Z1890 101),Z2851⟩,⟨⟨Z648,Z3945,Z648,Z648⟩,(R Z1364 u28 28),Z2057,(R u57 Z3106 57)⟩,⟨⟨Z823,Z4020,Z823,Z823⟩,Z1538,Z2386,Z3317⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3617,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u85 Z1073 85),Z4134,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1656,(R u116 (R u100 Z2692 100) 116)⟩,⟨⟨Z491,Z3840,Z491,Z491⟩,Z1223,(R u110 (R u101 Z1933 101) 110),(R u116 Z2896 116)⟩,⟨⟨Z709,Z3963,Z709,Z709⟩,Z1422,Z2170,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z897,Z4040,Z897,Z897⟩,Z1558,Z2413,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z4062,Z943,Z943⟩,Z1586,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z292,Z3694,Z292,Z292⟩,⟨Z1128,Z4154,Z1128,Z1128⟩,Z1765,Z2777⟩,⟨⟨Z550,Z3882,Z550,Z550⟩,(R u121 Z1271 121),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨⟨Z776,Z3986,Z776,Z776⟩,(R u85 Z1475 85),Z2276,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z984,Z4084,Z984,Z984⟩,Z1609,(R Z2567 u52 52)⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,(R u85 Z1168 85),(R u116 (R u100 Z1847 100) 116),Z2823⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z3910,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,Z1328,(R u100 Z2043 100),(R u57 Z3003 57)⟩,⟨⟨(R u12 Z794 12),Z4008,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1516,(R u110 (R u106 Z2367 106) 110),Z3304⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1035 116),Z4101,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1641,(R u116 (R u100 Z2679 100) 116)⟩,⟨⟨(R u65 Z441 65),Z3825,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1199,(R u101 Z1895 101),Z2856⟩,⟨⟨(R Z670 u69 69),Z3951,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1368,(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨⟨Z830,Z4026,Z830,Z830⟩,Z1542,Z2392,Z3322⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3632,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u21 Z1078 21),Z4138,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u106 Z503 106),Z3859,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1227,(R u110 (R u101 Z1940 101) 110),(R u57 Z2914 57)⟩,⟨⟨Z724,Z3967,Z724,Z724⟩,Z1429,(R u44 Z2177 44),(R u110 Z3187 110)⟩,⟨⟨Z902,Z4044,Z902,Z902⟩,Z1562,Z2417,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3467,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z954,Z4066,Z954,Z954⟩,Z1591,(R u110 Z2475 110)⟩,⟨⟨Z305,Z3727,Z305,Z305⟩,⟨(R u21 Z1132 21),Z4158,(R u21 Z1132 21),(R u21 Z1132 21)⟩,(R Z1787 u36 36),Z2795⟩,⟨⟨Z556,Z3886,Z556,Z556⟩,Z1288,(R u101 Z1999 101),(R u121 Z2943 121)⟩,⟨⟨Z780,Z3991,Z780,Z780⟩,Z1500,(R u110 (R u101 Z2307 101) 110),Z3292⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z992,Z4088,Z992,Z992⟩,(R (R Z1629 u28 28) u64 64),Z2610⟩,⟨⟨Z400,Z3780,Z400,Z400⟩,Z1180,(R u116 (R u100 Z1860 100) 116),Z2832⟩,⟨⟨Z619,Z3915,Z619,Z619⟩,(R Z1338 u122 122),Z2047,(R u57 Z3013 57)⟩,⟨⟨Z805,Z4012,Z805,Z805⟩,Z1520,(R u110 Z2371 110),Z3308⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1060 85),Z4126,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1646,(R u116 Z2684 116)⟩,⟨⟨Z459,Z3829,Z459,Z459⟩,Z1205,(R u101 (R Z1904 u69 69) 101),Z2863⟩,⟨⟨(R Z694 u46 46),Z3955,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1379,(R u121 (R u106 Z2100 106) 121),(R u121 Z3138 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4030,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1547,Z2399,Z3331⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3641,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u21 Z1086 21),Z4142,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,Z1232,(R u37 Z1960 37),(R u57 Z2918 57)⟩,⟨⟨Z745,Z3973,Z745,Z745⟩,Z1438,Z2196,Z3211⟩,⟨⟨Z920,Z4048,Z920,Z920⟩,Z1569,Z2424,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3436,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z929,Z4055,Z929,Z929⟩,Z1577,Z2430⟩,⟨⟨Z261,Z3661,Z261,Z261⟩,⟨(R u85 Z1106 85),Z4147,(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z1731,Z2764⟩,⟨⟨(R u12 Z519 12),Z3875,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u57 Z1242 57),(R u37 Z1971 37),(R u57 Z2923 57)⟩,⟨⟨Z756,Z3979,Z756,Z756⟩,(R u21 Z1449 21),(R (R Z2221 u108 108) u123 123),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,Z4073,Z970,Z970⟩,Z1598,(R u57 Z2490 57)⟩,⟨⟨Z331,Z3756,Z331,Z331⟩,⟨(R u21 Z1145 21),Z4163,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u100 Z1800 100),Z2804⟩,⟨⟨(R Z561 u76 76),Z3900,(R Z561 u76 76),(R Z561 u76 76)⟩,(R Z1312 u28 28),Z2020,(R u57 Z2950 57)⟩,⟨⟨Z787,Z4000,Z787,Z787⟩,Z1507,(R u110 (R u106 Z2356 106) 110),Z3297⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3563,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1014 u28 28) u52 52),Z4094,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,Z1634,Z2620⟩,⟨⟨Z405,Z3789,Z405,Z405⟩,Z1191,(R u37 Z1879 37),Z2842⟩,⟨⟨(R Z644 u5 5),Z3942,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1358,(R u100 Z2054 100),(R u116 Z3096 116)⟩,⟨⟨Z813,Z4017,Z813,Z813⟩,Z1532,(R u110 Z2379 110),Z3313⟩⟩,⟨⟨⟨Z139,Z3614,Z139,Z139⟩,⟨(R u85 Z1066 85),Z4131,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1653,(R u116 (R u100 Z2689 100) 116)⟩,⟨⟨(R u12 Z471 12),Z3835,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1218,(R u37 Z1912 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u110 Z704 110),Z3960,(R u110 Z704 110),(R u110 Z704 110)⟩,(R Z1392 u123 123),(R u110 (R u106 Z2150 106) 110),Z3167⟩,⟨⟨Z883,Z4035,Z883,Z883⟩,Z1554,Z2409,Z3347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,Z4059,Z933,Z933⟩,Z1583,Z2435⟩,⟨⟨Z285,Z3670,Z285,Z285⟩,⟨(R u85 Z1110 85),Z4151,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u106 (R u100 Z1752 100) 106),Z2768⟩,⟨⟨Z525,Z3879,Z525,Z525⟩,(R u57 Z1254 57),(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨⟨Z773,Z3983,Z773,Z773⟩,(R u21 Z1461 21),(R u44 (R u12 Z2233 12) 44),Z3241⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z981,Z4077,Z981,Z981⟩,Z1605,(R Z2562 u52 52)⟩,⟨⟨Z344,Z3761,Z344,Z344⟩,⟨(R u85 Z1159 85),Z4167,(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z1810,Z2813⟩,⟨⟨(R u12 Z570 12),Z3905,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1317,(R Z2033 u36 36),(R u57 Z3000 57)⟩,⟨⟨Z791,Z4004,Z791,Z791⟩,Z1513,(R u110 (R u106 Z2362 106) 110),Z3301⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3569,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1023,Z4098,Z1023,Z1023⟩,Z1638,(R u116 Z2675 116)⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1196,(R u101 Z1891 101),Z2852⟩,⟨⟨Z656,Z3946,Z656,Z656⟩,(R Z1365 u28 28),Z2061,(R u57 Z3111 57)⟩,⟨⟨(R Z824 u76 76),Z4021,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1539,Z2388,Z3318⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3618,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4135,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1657,(R u116 (R u100 Z2693 100) 116)⟩,⟨⟨(R u106 Z492 106),Z3841,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1224,(R u101 Z1935 101),(R u116 Z2903 116)⟩,⟨⟨(R u110 Z710 110),Z3964,(R u110 Z710 110),(R u110 Z710 110)⟩,Z1424,(R u44 Z2171 44),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z898,Z4041,Z898,Z898⟩,Z1559,Z2414,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z944,Z4063,Z944,Z944⟩,Z1587,(R u110 Z2463 110)⟩,⟨⟨(R Z295 u69 69),Z3716,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1129,Z4155,Z1129,Z1129⟩,Z1782,Z2790⟩,⟨⟨Z551,Z3883,Z551,Z551⟩,(R u121 Z1274 121),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨⟨Z777,Z3987,Z777,Z777⟩,(R u85 Z1482 85),(R u37 Z2294 37),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z985,Z4085,Z985,Z985⟩,Z1620,(R u116 Z2580 116)⟩,⟨⟨Z363,Z3775,Z363,Z363⟩,(R u85 Z1169 85),(R u100 Z1848 100),Z2824⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z3911,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,Z1331,(R u100 Z2044 100),(R u57 Z3010 57)⟩,⟨⟨(R u12 Z795 12),Z4009,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1517,(R u110 (R u106 Z2368 106) 110),Z3305⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1036,Z4102,Z1036,Z1036⟩,Z1642,(R u116 (R u100 Z2681 100) 116)⟩,⟨⟨(R u65 Z443 65),Z3826,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1200,(R u101 Z1896 101),Z2858⟩,⟨⟨Z671,Z3952,Z671,Z671⟩,Z1370,(R u57 Z2083 57),(R u57 Z3124 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4027,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1543,Z2394,Z3325⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3633,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u21 Z1080 21),Z4139,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u106 Z504 106),Z3860,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1228,(R u101 Z1941 101),(R u57 Z2915 57)⟩,⟨⟨Z736,Z3968,Z736,Z736⟩,Z1431,(R u44 Z2179 44),(R u110 Z3192 110)⟩,⟨⟨Z903,Z4045,Z903,Z903⟩,Z1563,Z2418,Z3388⟩⟩⟩,⟨⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z956,Z4069,Z956,Z956⟩,Z1592,(R u110 Z2476 110)⟩,⟨⟨Z308,Z3730,Z308,Z308⟩,⟨(R u21 Z1133 21),Z4159,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u100 Z1796 100),Z2797⟩,⟨⟨Z557,Z3896,Z557,Z557⟩,Z1294,(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨⟨(R u12 Z782 12),Z3992,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1501,(R u110 (R u101 Z2310 101) 110),Z3293⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z995,Z4089,Z995,Z995⟩,(R Z1630 u64 64),(R Z2615 u52 52)⟩,⟨⟨Z401,Z3783,Z401,Z401⟩,Z1182,(R u116 (R u100 Z1863 100) 116),Z2837⟩,⟨⟨Z621,Z3916,Z621,Z621⟩,(R Z1339 u122 122),(R u100 Z2048 100),(R u57 Z3014 57)⟩,⟨⟨Z806,Z4013,Z806,Z806⟩,Z1521,(R u110 (R u106 Z2372 106) 110),Z3309⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3598,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1061 85),Z4127,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1647,(R u116 (R u100 Z2685 100) 116)⟩,⟨⟨(R u12 Z460 12),Z3830,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1206,Z1905,Z2869⟩,⟨⟨(R Z695 u46 46),Z3956,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1384,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4031,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1549,Z2401,Z3337⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3644,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1102,Z4143,Z1102,Z1102⟩,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u12 Z513 12),Z3866,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1233,(R u37 Z1961 37),(R u57 Z2919 57)⟩,⟨⟨Z746,Z3974,Z746,Z746⟩,(R Z1441 u76 76),Z2214,Z3231⟩,⟨⟨Z923,Z4049,Z923,Z923⟩,Z1570,Z2425,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3437,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z930,Z4056,Z930,Z930⟩,Z1579,Z2431⟩,⟨⟨Z262,Z3663,Z262,Z262⟩,⟨(R u85 Z1107 85),Z4148,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R (R Z1734 u36 36) u42 42),Z2765⟩,⟨⟨(R u12 Z520 12),Z3876,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u57 Z1245 57),(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨⟨Z757,Z3980,Z757,Z757⟩,(R u21 Z1452 21),(R Z2222 u123 123),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3508,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,Z4074,Z971,Z971⟩,Z1599,Z2537⟩,⟨⟨Z333,Z3757,Z333,Z333⟩,⟨(R u85 Z1156 85),Z4164,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u100 Z1801 100),Z2806⟩,⟨⟨(R Z563 u76 76),Z3901,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1313,Z2025,(R u57 Z2951 57)⟩,⟨⟨(R u12 Z788 12),Z4001,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1510,(R u110 Z2358 110),Z3298⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1015 u28 28) u52 52),Z4095,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,Z1635,(R u116 Z2623 116)⟩,⟨⟨(R u1 Z408 1),Z3791,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1193,(R u37 (R Z1888 u5 5) 37),Z2849⟩,⟨⟨Z645,Z3943,Z645,Z645⟩,(R Z1362 u28 28),(R u100 Z2055 100),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z817,Z4018,Z817,Z817⟩,Z1533,Z2382,Z3314⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨(R u85 Z1068 85),Z4132,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1654,(R u116 (R u100 Z2690 100) 116)⟩,⟨⟨(R u12 Z473 12),Z3837,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1219,(R u37 Z1915 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u110 Z706 110),Z3961,(R u110 Z706 110),(R u110 Z706 110)⟩,(R Z1393 u123 123),(R u110 (R u106 Z2161 106) 110),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z894,Z4036,Z894,Z894⟩,Z1556,Z2411,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z4060,Z936,Z936⟩,Z1584,(R u44 Z2440 44)⟩,⟨⟨Z287,Z3674,Z287,Z287⟩,⟨(R u85 Z1111 85),Z4152,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u106 (R u100 Z1753 100) 106),Z2770⟩,⟨⟨Z528,Z3880,Z528,Z528⟩,(R u121 Z1265 121),(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨⟨Z774,Z3984,Z774,Z774⟩,(R u21 Z1462 21),(R u44 (R u12 Z2242 12) 44),(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3514,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,Z4078,Z982,Z982⟩,Z1606,(R Z2563 u52 52)⟩,⟨⟨Z345,Z3762,Z345,Z345⟩,(R u85 Z1166 85),Z1811,Z2814⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z3908,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,Z1325,(R Z2034 u36 36),(R u57 Z3001 57)⟩,⟨⟨Z792,Z4006,Z792,Z792⟩,Z1514,(R u110 Z2365 110),Z3302⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3570,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 Z1028 116),Z4099,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1639,(R u116 (R u100 Z2676 100) 116)⟩,⟨⟨(R u65 Z437 65),Z3821,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1197,(R u101 Z1892 101),Z2854⟩,⟨⟨(R Z668 u69 69),Z3947,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1366 u28 28),Z2064,(R u57 Z3112 57)⟩,⟨⟨(R Z825 u76 76),Z4024,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1540,Z2390,Z3319⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3619,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1076,Z4136,Z1076,Z1076⟩,Z1658,(R u116 Z2695 116)⟩,⟨⟨(R u106 Z495 106),Z3854,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1225,(R u110 (R u101 Z1936 101) 110),(R u116 Z2904 116)⟩,⟨⟨(R u110 Z715 110),Z3965,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1425,(R u44 Z2172 44),(R Z3183 u46 46)⟩,⟨⟨Z899,Z4042,Z899,Z899⟩,Z1560,Z2415,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z945,Z4064,Z945,Z945⟩,Z1588,(R u110 Z2464 110)⟩,⟨⟨(R Z298 u69 69),Z3721,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u21 Z1130 21),Z4156,(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z1784,Z2793⟩,⟨⟨Z554,Z3884,Z554,Z554⟩,(R u121 Z1277 121),(R u101 Z1997 101),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z778 12),Z3988,(R u12 Z778 12),(R u12 Z778 12)⟩,(R u85 Z1487 85),(R Z2299 u46 46),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,Z4086,Z989,Z989⟩,(R Z1627 u28 28),(R Z2592 u122 122)⟩,⟨⟨Z378,Z3776,Z378,Z378⟩,(R u85 Z1170 85),(R u116 (R u100 Z1850 100) 116),Z2829⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z3913,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R Z1336 u122 122),Z2045,(R u57 Z3011 57)⟩,⟨⟨(R u12 Z796 12),Z4010,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1518,(R u110 Z2369 110),Z3306⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1044 21),Z4124,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1643,(R u116 Z2682 116)⟩,⟨⟨(R u65 Z446 65),Z3827,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1201,(R u101 Z1898 101),Z2859⟩,⟨⟨Z677,Z3953,Z677,Z677⟩,Z1373,(R u121 (R u106 Z2093 106) 121),(R u121 Z3132 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4028,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1544,Z2395,Z3327⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3635,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u21 Z1081 21),Z4140,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u106 Z505 106),Z3861,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1230,Z1958,(R u57 Z2916 57)⟩,⟨⟨Z737,Z3971,Z737,Z737⟩,Z1433,Z2181,(R u110 Z3200 110)⟩,⟨⟨Z904,Z4046,Z904,Z904⟩,Z1565,Z2420,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z957,Z4070,Z957,Z957⟩,Z1595,(R u110 Z2477 110)⟩,⟨⟨Z318,Z3733,Z318,Z318⟩,⟨(R u21 Z1140 21),Z4160,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u100 Z1797 100),Z2800⟩,⟨⟨Z558,Z3897,Z558,Z558⟩,(R Z1309 u28 28),Z2009,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u12 Z783 12),Z3997,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1503,(R u110 (R u101 Z2311 101) 110),Z3294⟩⟩,⟨⟨⟨Z87,Z3528,Z87,Z87⟩,⟨Z1001,Z4090,Z1001,Z1001⟩,(R (R Z1631 u28 28) u64 64),(R Z2616 u52 52)⟩,⟨⟨Z402,Z3784,Z402,Z402⟩,Z1187,(R (R u100 Z1866 100) u108 108),Z2838⟩,⟨⟨Z622,Z3917,Z622,Z622⟩,(R Z1340 u122 122),(R u100 Z2049 100),(R u57 Z3015 57)⟩,⟨⟨Z807,Z4014,Z807,Z807⟩,Z1527,(R u110 (R u106 Z2373 106) 110),Z3310⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3608,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1062 85),Z4128,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1649,(R u116 Z2686 116)⟩,⟨⟨(R u12 Z462 12),Z3831,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1213,(R u37 Z1906 37),Z2875⟩,⟨⟨(R Z697 u46 46),Z3957,(R Z697 u46 46),(R Z697 u46 46)⟩,(R Z1389 u123 123),(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4032,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1550,Z2402,Z3338⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3645,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u85 Z1103 85),Z4144,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u12 Z515 12),Z3868,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1234,(R u37 Z1962 37),(R u57 Z2920 57)⟩,⟨⟨Z747,Z3976,Z747,Z747⟩,(R Z1444 u76 76),(R (R Z2217 u108 108) u123 123),(R Z3232 u64 64)⟩,⟨⟨Z924,Z4050,Z924,Z924⟩,Z1571,Z2426,Z3432⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
