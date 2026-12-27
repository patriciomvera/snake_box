import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2689107 : Store4 := (node (node (node (node (node (lf 1106053) (lf 15906513101) (lf 131955757547606) (lf 1106053)) (node (lf 1237015) (lf 16712016103) (lf 1237015) (lf 1237015)) (node (lf 30239724216359) (lf 25636356158) (lf 30239724216359) (lf 30239724216359)) (node (lf 1107986125593821334) (lf 100066161770526) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 13221666949) (lf 1712273) (lf 13221666949) (lf 13221666949)) (node (lf 1253401) (lf 139104127590605) (lf 1253401) (lf 1253401)) (node (lf 10994736881380318609442) (lf 3359031) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 139100905971885) (lf 1867939) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 10268844169) (lf 139103053766813) (lf 10268844169) (lf 10268844169)) (node (lf 990895282651824268) (lf 9445818463007429755056) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12819243183) (lf 3359103) (lf 12819243183) (lf 12819243183)) (node (lf 1441187619047702576) (lf 126455112319016) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 792713258540826760) (lf 17181671632) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35736342732825) (lf 16577650871) (lf 35736342732825) (lf 35736342732825)) (node (lf 12550840499) (lf 13087473688) (lf 12550840499) (lf 12550840499)) (node (lf 14430036103) (lf 117660629778496) (lf 14430036103) (lf 14430036103)))) (node (node (node (lf 1335431) (lf 14027448519) (lf 16107995248) (lf 1335431)) (node (lf 100615582834835) (lf 16712016101) (lf 100615582834835) (lf 100615582834835)) (node (lf 127005875364007) (lf 17249050873) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819325083) (lf 15302115358) (lf 12819325083) (lf 12819325083))) (node (node (lf 13355786375) (lf 1761367) (lf 13355786375) (lf 13355786375)) (node (lf 10268885128) (lf 1957999) (lf 10268885128) (lf 10268885128)) (node (lf 1532079) (lf 3473729) (lf 1532079) (lf 1532079)) (node (lf 1564735) (lf 16107044899) (lf 1564735) (lf 1564735))) (node (node (lf 86321394720901) (lf 6376087639) (lf 86321394720901) (lf 86321394720901)) (node (lf 122606218076311) (lf 2023603) (lf 122606218076311) (lf 122606218076311)) (node (lf 16040452263) (lf 83572547584016) (lf 16040452263) (lf 16040452263)) (node (lf 140750441906352) (lf 1597620) (lf 140750441906352) (lf 140750441906352))) (node (node (lf 10134659219) (lf 128108474179749) (lf 10134659219) (lf 10134659219)) (node (lf 1351843) (lf 17181909224) (lf 1351843) (lf 1351843)) (node (lf 103366241173652) (lf 131951596797976) (lf 103366241173652) (lf 103366241173652)) (node (lf 114362498449544) (lf 16644571200) (lf 114362498449544) (lf 114362498449544)))) (node (node (node (lf 873787397950718084) (lf 1712335) (lf 16644882534) (lf 873787397950718084)) (node (lf 100615582834823) (lf 136905372803241) (lf 100615582834823) (lf 100615582834823)) (node (lf 1384489) (lf 17249018097) (lf 1384489) (lf 1384489)) (node (lf 35738221912093) (lf 11275624488) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 13355901063) (lf 999917328870719638) (lf 13355901063) (lf 13355901063)) (node (lf 120407194837147) (lf 1080995317913600174) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685025453) (lf 3359063) (lf 12685025453) (lf 12685025453)) (node (lf 4228309023) (lf 2064419) (lf 4228309023) (lf 4228309023))) (node (node (lf 112710479093893) (lf 14967070879) (lf 112710479093893) (lf 112710479093893)) (node (lf 855771350710796430) (lf 1859763) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 62126769446929) (lf 13087408144) (lf 62126769446929) (lf 62126769446929)) (node (lf 1859779) (lf 105565330604086) (lf 1859779) (lf 1859779))) (node (node (lf 7748434236364146507923) (lf 1062975421309026468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1351717) (lf 141304224653533) (lf 1351717) (lf 1351717)) (node (lf 170428463505446) (lf 10940022812) (lf 170428463505446) (lf 170428463505446)) (node (lf 12175328519692063703106) (lf 15436636262) (lf 12175328519692063703106) (lf 12175328519692063703106)))) (node (node (node (lf 13221568645) (lf 14027448465) (lf 2064619) (lf 13221568645)) (node (lf 118209782145171) (lf 2056427) (lf 118209782145171) (lf 118209782145171)) (node (lf 1044931881915957412) (lf 3383707) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 139100906021021) (lf 12215148598) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 10268778631) (lf 14967070875) (lf 10268778631) (lf 10268778631)) (node (lf 86322065875085) (lf 141303419363565) (lf 86322065875085) (lf 86322065875085)) (node (lf 11611185293) (lf 3539303) (lf 11611185293) (lf 11611185293)) (node (lf 105015642808479) (lf 105564391079976) (lf 105015642808479) (lf 105015642808479))) (node (node (lf 113810124972175) (lf 122610245099679) (lf 113810124972175) (lf 113810124972175)) (node (lf 999903581552427150) (lf 16712130775) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 132503030833297) (lf 85772107743256) (lf 132503030833297) (lf 132503030833297)) (node (lf 1026932878448541828) (lf 131953610063926) (lf 1026932878448541828) (lf 1026932878448541828))) (node (node (lf 99516339658901) (lf 9076843046387410583718) (lf 99516339658901) (lf 99516339658901)) (node (lf 125906229502117) (lf 1153060609606779068) (lf 125906229502117) (lf 125906229502117)) (node (lf 135802505322663) (lf 117658213859356) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794255) (lf 2064579) (lf 1794255) (lf 1794255))))) (node (node (node (node (lf 1335429) (lf 15906480325) (lf 16644751446) (lf 1335429)) (node (lf 30238650343447) (lf 136905372803301) (lf 30238650343447) (lf 30238650343447)) (node (lf 56628540153895) (lf 210014103650366) (lf 56628540153895) (lf 56628540153895)) (node (lf 1107989974220062870) (lf 105563719991326) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 13221798021) (lf 16174948497) (lf 13221798021) (lf 13221798021)) (node (lf 84122774184073) (lf 139104127590573) (lf 84122774184073) (lf 84122774184073)) (node (lf 1433773) (lf 3424567) (lf 1433773) (lf 1433773)) (node (lf 139100905971869) (lf 15435874339) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 11342585993) (lf 16980353229) (lf 11342585993) (lf 11342585993)) (node (lf 1302559) (lf 2056439) (lf 1302559) (lf 1302559)) (node (lf 16040468655) (lf 3383707) (lf 16040468655) (lf 16040468655)) (node (lf 1441187619047702560) (lf 131952670539816) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 936828446616682632) (lf 15504023779) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35736342732817) (lf 140754200477928) (lf 35736342732817) (lf 35736342732817)) (node (lf 12148170899) (lf 117657945423896) (lf 12148170899) (lf 12148170899)) (node (lf 15503777927) (lf 126456722931776) (lf 15503777927) (lf 15503777927)))) (node (node (node (lf 1597575) (lf 16040730831) (lf 2031844) (lf 1597575)) (node (lf 118207768879251) (lf 136904835899561) (lf 118207768879251) (lf 118207768879251)) (node (lf 127005875298439) (lf 141304224751809) (lf 127005875298439) (lf 127005875298439)) (node (lf 16845889723) (lf 126454441230366) (lf 16845889723) (lf 16845889723))) (node (node (lf 10134610055) (lf 6376054807) (lf 10134610055) (lf 10134610055)) (node (lf 10268868744) (lf 7584211047) (lf 10268868744) (lf 10268868744)) (node (lf 1532067) (lf 3522881) (lf 1532067) (lf 1532067)) (node (lf 35738356211743) (lf 16107462768) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 95117487743109) (lf 6376054863) (lf 95117487743109) (lf 95117487743109)) (node (lf 105014031999119) (lf 2056419) (lf 105014031999119) (lf 105014031999119)) (node (lf 16040583343) (lf 85771570872336) (lf 16040583343) (lf 16040583343)) (node (lf 1614019) (lf 1867956) (lf 1614019) (lf 1614019))) (node (node (lf 14161191059) (lf 1062977070778040516) (lf 14161191059) (lf 14161191059)) (node (lf 1368227) (lf 16980599003) (lf 1368227) (lf 1368227)) (node (lf 99517749035156) (lf 16644243480) (lf 99517749035156) (lf 99517749035156)) (node (lf 127556637982856) (lf 16913006656) (lf 127556637982856) (lf 127556637982856)))) (node (node (node (lf 9463472261) (lf 16174948559) (lf 16913317990) (lf 9463472261)) (node (lf 118207768879239) (lf 16712016041) (lf 118207768879239) (lf 118207768879239)) (node (lf 57727112241161) (lf 17249018049) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115557187765) (lf 1474595) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 13356032135) (lf 1108007568553951382) (lf 13356032135) (lf 13356032135)) (node (lf 981886983818403986) (lf 1076488969238724782) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11879686285) (lf 3424599) (lf 11879686285) (lf 11879686285)) (node (lf 106115691405495) (lf 2064547) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 918828892453707908) (lf 14967038159) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 999886538786652302) (lf 1728691) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 132504104607919) (lf 117657408552976) (lf 132504104607919) (lf 132504104607919)) (node (lf 15369609413) (lf 13087719478) (lf 15369609413) (lf 15369609413))) (node (node (lf 99516071190675) (lf 1612349146718330918) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517145063557) (lf 141304224522429) (lf 99517145063557) (lf 99517145063557)) (node (lf 170428463505430) (lf 92369446043676) (lf 170428463505430) (lf 170428463505430)) (node (lf 1695949) (lf 16107724912) (lf 1695949) (lf 1695949)))) (node (node (node (lf 10000375941) (lf 1712333) (lf 16644964464) (lf 10000375941)) (node (lf 100615985488007) (lf 1941613) (lf 100615985488007) (lf 100615985488007)) (node (lf 8560081976655523119240) (lf 3457297) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115557138605) (lf 12885426211) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 84122371432581) (lf 9224371956933029675162) (lf 84122371432581) (lf 84122371432581)) (node (lf 121506572181645) (lf 141303419347121) (lf 121506572181645) (lf 121506572181645)) (node (lf 15906218149) (lf 3457393) (lf 15906218149) (lf 15906218149)) (node (lf 864796144299262110) (lf 13087604776) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 113810124955783) (lf 14899970256) (lf 113810124955783) (lf 113810124955783)) (node (lf 35736342749213) (lf 16712130743) (lf 35736342749213) (lf 35736342749213)) (node (lf 8855301943827497320616) (lf 86871619387416) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1630279) (lf 16644489270) (lf 1630279) (lf 1630279))) (node (node (lf 99516071190661) (lf 1908841) (lf 99516071190661) (lf 99516071190661)) (node (lf 125906229436549) (lf 1139548160517701820) (lf 125906229436549) (lf 125906229436549)) (node (lf 855784546461073558) (lf 16644276252) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794243) (lf 15302574166) (lf 1794243) (lf 1794243))))) (node (node (node (node (lf 1597573) (lf 15906611405) (lf 16913186902) (lf 1597573)) (node (lf 47832447049751) (lf 16175145189) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617059377319) (lf 210014103650366) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819341499) (lf 13087522846) (lf 12819341499) (lf 12819341499))) (node (node (lf 10134560903) (lf 14698602707) (lf 10134560903) (lf 10134560903)) (node (lf 84122707067016) (lf 8855504637150434525356) (lf 84122707067016) (lf 84122707067016)) (node (lf 1417379) (lf 3522871) (lf 1417379) (lf 1417379)) (node (lf 139100905906333) (lf 15436374118) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 11342651529) (lf 16980353181) (lf 11342651529) (lf 11342651529)) (node (lf 87421577519247) (lf 2023651) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226791) (lf 3441023) (lf 12819226791) (lf 12819226791)) (node (lf 1441187619047604256) (lf 16644374568) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 936845489248256140) (lf 130307766132933) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35736342700049) (lf 17181909238) (lf 35736342700049) (lf 35736342700049)) (node (lf 12282388627) (lf 15302066200) (lf 12282388627) (lf 12282388627)) (node (lf 8486466157489704943750) (lf 15772155968) (lf 8486466157489704943750) (lf 8486466157489704943750)))) (node (node (node (lf 1335443) (lf 14966972559) (lf 2064612) (lf 1335443)) (node (lf 87421443301511) (lf 15638241449) (lf 87421443301511) (lf 87421443301511)) (node (lf 8486285992611741450374) (lf 17249050865) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1548349) (lf 16644292638) (lf 1548349) (lf 1548349))) (node (node (lf 11208351879) (lf 1540282755446259734) (lf 11208351879) (lf 11208351879)) (node (lf 87421711769747) (lf 132507191861423) (lf 87421711769747) (lf 87421711769747)) (node (lf 1053944579064430754) (lf 3547567) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 4362592311) (lf 2031651) (lf 4362592311) (lf 4362592311))) (node (node (lf 95118293082253) (lf 6376054815) (lf 95118293082253) (lf 95118293082253)) (node (lf 122606218043535) (lf 2056371) (lf 122606218043535) (lf 122606218043535)) (node (lf 1450033) (lf 86871082516496) (lf 1450033) (lf 1450033)) (node (lf 1630403) (lf 2031796) (lf 1630403) (lf 1630403))) (node (node (lf 10403111059) (lf 1062977070778040484) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 16980598971) (lf 1466531) (lf 1466531)) (node (lf 846776247694688404) (lf 16912678936) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 127557309087880) (lf 14362894422) (lf 127557309087880) (lf 127557309087880)))) (node (node (node (lf 10000343173) (lf 14027448465) (lf 2031723) (lf 10000343173)) (node (lf 118209782161559) (lf 1941739) (lf 118209782161559) (lf 118209782161559)) (node (lf 10920940892388331929636) (lf 3449251) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 103916399665309) (lf 1474723) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 84122371432583) (lf 1108007568553853078) (lf 84122371432583) (lf 84122371432583)) (node (lf 981886983952621714) (lf 1974385) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15906250925) (lf 3318163) (lf 15906250925) (lf 15906250925)) (node (lf 106115691372719) (lf 12080971816) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 87420906365063) (lf 14967038111) (lf 87420906365063) (lf 87420906365063)) (node (lf 999903581552459926) (lf 1126035161941164210) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 132503030849681) (lf 15302000656) (lf 132503030849681) (lf 132503030849681)) (node (lf 15369543813) (lf 117659958689846) (lf 15369543813) (lf 15369543813))) (node (node (lf 99516339626131) (lf 9076870068535266394310) (lf 99516339626131) (lf 99516339626131)) (node (lf 125906229469349) (lf 1153060609606910172) (lf 125906229469349) (lf 125906229469349)) (node (lf 1396149973036613654) (lf 100066027552796) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1679555) (lf 2031683) (lf 1679555) (lf 1679555)))) (node (node (node (lf 11074117765) (lf 14027432081) (lf 16913399920) (lf 11074117765)) (node (lf 118209782210711) (lf 139104396091621) (lf 118209782210711) (lf 118209782210711)) (node (lf 1044928033423917192) (lf 3375401) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 139101174472885) (lf 12886237248) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 92919001325701) (lf 16980353243) (lf 92919001325701) (lf 92919001325701)) (node (lf 846763051944411276) (lf 9445818464107210014928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15906349229) (lf 3482023) (lf 15906349229) (lf 15906349229)) (node (lf 1581121) (lf 117659019165736) (lf 1581121) (lf 1581121))) (node (node (lf 927837191354310790) (lf 17181688028) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35736342749209) (lf 16577781975) (lf 35736342749209) (lf 35736342749209)) (node (lf 8855234388183685070992) (lf 10939990040) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430101703) (lf 16912924726) (lf 14430101703) (lf 14430101703))) (node (node (lf 99516339626117) (lf 62129454243881) (lf 99516339626117) (lf 99516339626117)) (node (lf 8412490009117514285188) (lf 1153060608667254972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1107989974220161190) (lf 10940039198) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1053962173398220994) (lf 126458199326806) (lf 1053962173398220994) (lf 1053962173398220994))))) (node (node (node (node (lf 1204359) (lf 14832738445) (lf 1925348) (lf 1204359)) (node (lf 87421443301523) (lf 132506789388457) (lf 87421443301523) (lf 87421443301523)) (node (lf 100616656707719) (lf 141304224751857) (lf 100616656707719) (lf 100616656707719)) (node (lf 16845873339) (lf 117658348077086) (lf 16845873339) (lf 16845873339))) (node (node (lf 11208302727) (lf 14430134419) (lf 11208302727) (lf 11208302727)) (node (lf 10268885140) (lf 9298240007368015970476) (lf 10268885140) (lf 10268885140)) (node (lf 1532077) (lf 3375425) (lf 1532077) (lf 1532077)) (node (lf 9298023808194401632412) (lf 1925155) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 42333143965709) (lf 1826911) (lf 42333143965709) (lf 42333143965709)) (node (lf 105014032031895) (lf 2023635) (lf 105014032031895) (lf 105014032031895)) (node (lf 11745419407) (lf 3539327) (lf 11745419407) (lf 11745419407)) (node (lf 140750441922748) (lf 16912810024) (lf 140750441922748) (lf 140750441922748))) (node (node (lf 936845489248256136) (lf 130307766132901) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 319523) (lf 16712122600) (lf 319523) (lf 319523)) (node (lf 103366241173668) (lf 126454038577176) (lf 103366241173668) (lf 103366241173668)) (node (lf 127557309087940) (lf 131954281152576) (lf 127557309087940) (lf 127557309087940)))) (node (node (node (lf 1597587) (lf 1712209) (lf 131956831289446) (lf 1597587)) (node (lf 100615985504407) (lf 16712081641) (lf 100615985504407) (lf 100615985504407)) (node (lf 8486322024707295297670) (lf 17249050817) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738222026781) (lf 16912728094) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 11208417415) (lf 1108007568553951430) (lf 11208417415) (lf 11208417415)) (node (lf 102815008792731) (lf 1080995317913796814) (lf 102815008792731) (lf 102815008792731)) (node (lf 11879686309) (lf 3293515) (lf 11879686309) (lf 11879686309)) (node (lf 4362592287) (lf 2031779) (lf 4362592287) (lf 4362592287))) (node (node (lf 112710479126669) (lf 14967070935) (lf 112710479126669) (lf 112710479126669)) (node (lf 122608365592727) (lf 1859795) (lf 122608365592727) (lf 122608365592727)) (node (lf 62126769446953) (lf 10939924496) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728707) (lf 2064564) (lf 1728707) (lf 1728707))) (node (node (lf 14161207443) (lf 1044961022799544484) (lf 14161207443) (lf 14161207443)) (node (lf 1859747) (lf 1135045110511911098) (lf 1859747) (lf 1859747)) (node (lf 103366241058964) (lf 86871887822876) (lf 103366241058964) (lf 103366241058964)) (node (lf 127557309071496) (lf 1867971) (lf 127557309071496) (lf 127557309071496)))) (node (node (node (lf 11074084997) (lf 16174948559) (lf 2031851) (lf 11074084997)) (node (lf 100615985488019) (lf 1958123) (lf 100615985488019) (lf 100615985488019)) (node (lf 792726454291169416) (lf 3547567) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 139100906021045) (lf 12214255651) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 92919001325703) (lf 712729) (lf 92919001325703) (lf 92919001325703)) (node (lf 1286173) (lf 13577312604388730732592) (lf 1286173) (lf 1286173)) (node (lf 12684992677) (lf 3424615) (lf 12684992677) (lf 12684992677)) (node (lf 105015911309471) (lf 100066832859176) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 96217938927759) (lf 14966972575) (lf 96217938927759) (lf 96217938927759)) (node (lf 999903581552459918) (lf 16712130791) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 132504104607917) (lf 16644177936) (lf 132504104607917) (lf 132504104607917)) (node (lf 125907840311429) (lf 126456051843126) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 86321931657349) (lf 9076870068535266394278) (lf 86321931657349) (lf 86321931657349)) (node (lf 99517413499013) (lf 1153060609606910140) (lf 99517413499013) (lf 99517413499013)) (node (lf 105015642742935) (lf 13087506460) (lf 105015642742935) (lf 105015642742935)) (node (lf 1695939) (lf 2031811) (lf 1695939) (lf 1695939)))) (node (node (node (lf 11074183301) (lf 1974481) (lf 2064632) (lf 11074183301)) (node (lf 118209782145159) (lf 139104396091565) (lf 118209782145159) (lf 118209782145159)) (node (lf 1044931881915941000) (lf 3309867) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 103915996946589) (lf 14362632278) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 10268778629) (lf 14832853149) (lf 10268778629) (lf 10268778629)) (node (lf 990895282651873428) (lf 9445818464107210014896) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11879702695) (lf 3449251) (lf 11879702695) (lf 11879702695)) (node (lf 11806208975238779502624) (lf 15302197288) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 82209907429036952849055752) (lf 17181688016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 35736342749201) (lf 16577781943) (lf 35736342749201) (lf 35736342749201)) (node (lf 12282405043) (lf 105563317338136) (lf 12282405043) (lf 12282405043)) (node (lf 15503909063) (lf 13087801408) (lf 15503909063) (lf 15503909063))) (node (node (lf 702645114753925252) (lf 15638257893) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1368103) (lf 25636487230) (lf 1368103) (lf 1368103)) (node (lf 1107989974220161174) (lf 92369580261406) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14027432133) (lf 15772336214) (lf 14027432133) (lf 14027432133))))))
set_option maxRecDepth 65536 in
private def p2689107 : Prog := (q (q (q (q (q (q (q (q (w 0x70e06d81ab0385 0x5ee0bd82c90305 0x1f407b819f02dd 0x60e0af817e81ef) (w 0xc82198c3430661 0xaac17f43218686 0xc541a283008843 0xd0c1a043158666)) (q (w 0x8c416382348667 0x8d612981dd0463 0x108e18c83410605 0xfae184831307d5) (w 0xba2212c2c305e9 0x10a618484278526 0xed61e683b5079e 0x6fe0df8423064d))) (q (q (w 0xc02211c1e10461 0xd0c1934301835a 0xc6419381c48687 0x10ae17f83198682) (w 0x5a2216c28f05d1 0x6b40e2442f8592 0x10ce16d82e68863 0xcd419744358526)) (q (w 0x48609081f1063e 0xb920f8c2d905c9 0x58c0b4431f85b6 0xcd614982e6865f) (w 0x4b221bc1e10021 0xaac181443985da 0x7ac0ff81ec8877 0x10f6097812c83ff)))) (q (q (q (w 0xfde1d783f70021 0x5ea21fc1a302d1 0xd0c1a04441820a 0xc0e18c83028683) (w 0x108a18cc1cd086d 0xa7415e4343849e 0xdf41c280108847 0x10de0af843e870b)) (q (w 0x5c221fc0410149 0x80c1534171835a 0xd1419f83228887 0x65c0d0812c8647) (w 0x2c4120823a888b 0x6640d2812c8483 0x4d415d84428333 0x3d4136811f04de))) (q (q (w 0x6dc09b812c834b 0x57c0c1816b02d2 0xcbe03a832e8577 0x59a057c0af01a9) (w 0xc5c19240d582be 0xc9607c80d4862f 0x4b20c9c1930259 0xcea0cac19f032a)) (q (w 0x7c0b4433b867a 0x111e09b81688887 0x5d2151c2a304d9 0x56403244498356) (w 0x1c6056807082b3 0x64a225c0450155 0x4dc0d341938336 0x113612a825a826f))))) (q (q (q (q (w 0x80e137820304d9 0xb2417b826702cd 0x99e17482e50586 0x59a227c2d104e1) (w 0x4d417b82cd025e 0x114e11081e888a3 0x6ea22ac31105c5 0x35222bc123024e)) (q (w 0xfda221c15f0886 0x3f40b344598132 0x602093c12702c2 0xb9a22dc0310066) (w 0x9c054445d8502 0x2ac00b816a88bf 0xd14182446180f6 0xaac1398337067e))) (q (q (w 0x93414783e7060b 0x2ca0d8c27b0362 0x9821f3c0d104a2 0xe3a231c2430436) (w 0x29a1c7c405049a 0x4da232c0a9002a 0x4de0b58169030a 0x119e00a801702dd)) (q (w 0x10f2234c29d05ed 0xa413c443d8282 0x5bc0b0843c8053 0x59a0b7c1c902d2) (w 0x80413042d185a2 0x98602b80d88403 0x69a0ddc1850375 0x3ec0b5443d8252)))) (q (q (q (w 0x11b60a4817c88d7 0x57c0c181450301 0x6fe15581be828b 0xb0c17681450259) (w 0x11c616f818288df 0x6ee0c181450375 0x5aa0f1c1e303d9 0x90c1524447888e)) (q (w 0xbdc17c82670276 0xb9416481670586 0x9340d781be88e7 0xcae196832a837f) (w 0x6ea196c12f02b5 0x57c0b481450576 0xc4e189831e8577 0x11d6003800100fd))) (q (q (w 0xcda23bc02f02f9 0x11c02f4337867e 0xb3414a82f6808f 0x6740e3816902de) (w 0xe2c04283d680bf 0x7409c80fc82df 0xa64177401d81d2 0xa6614b82b28273)) (q (w 0x792157c297055d 0x72c0ec41e5839a 0x43e075810e83b3 0xac2086c0eb0219) (w 0xa541524297852e 0xa5614a82a6854b 0x60a07ec0e901f9 0xb6c17142a785b6)))))) (q (q (q (q (q (w 0xace188842c8563 0x1142166c2d708b9 0x4ac09342ef8342 0xc6e19e831a824f) (w 0x420fbc1f70021 0x72c00841cf839e 0x7360e680108397 0x420e8c1d10021)) (q (w 0x7ec00841f583ea 0xcf61dd801083f7 0x4219fc3ef0021 0xfe4008438b87be) (w 0xf7e1f980108777 0x421f6c3ed0021 0xfc400843d387a6 0xd861b0801087df))) (q (q (w 0x421e4c3c90021 0xddc008435186a2 0x3e00781fc8023 0x7f2002c00503f9) (w 0x3bc0e8400b8016 0x7f61c8833c83a3 0xe2a19ec3a1067d 0xecc1dd433f873a)) (q (w 0xe2e1d583de86ef 0xf4a1c8c39f07d9 0xe941f743998732 0xd861ae8360873b) (w 0xd421cac3950791 0xdc4008434f869e 0x69614581a48023 0x5ac223801701f9)))) (q (q (q (w 0x2c00783f6802f 0x7ba1a8c417000a 0xdc6142821f03aa 0xe96048808907ed) (w 0xbe21d9c2df04f1 0x5aa1ddc2a5027a 0xbd21e4c15f01e6 0x7c0b343bb8776)) (q (w 0x4b4093816107a7 0x7240e382ef0282 0x4ec152412780be 0xbdc17c8167040a) (w 0x10e2102c2c30592 0x4d617e82f9026a 0x902093c19d024d 0x9061758259044a))) (q (q (w 0xcfa12cc12f01f9 0xa96002800b001e 0x5a217cc09f08b1 0x77c13a42fd82be) (w 0xf7e01181ca867f 0xcf214fc29f01f9 0xfb6002800f0016 0xa921efc0e907bd)) (q (w 0x2c1c842a587ca 0xf961ff800f000a 0x5ca1f7c2ed05f5 0xbb417b43f18642) (w 0x35422180fc85db 0x6ee15381bb08ae 0x4b21efc00b07bd 0x59a0a9c15702a6))))) (q (q (q (q (w 0x7aa0abc0ed01d2 0xfc20ffc1ff03b2 0x640f343f3835a 0xf4c0b4401983da) (w 0x78404f823083cf 0x55402b806487a7 0x79c14f816682ab 0xa7e16182c905ee)) (q (w 0x196033801300c9 0x4e2041c0830891 0x84412f41398316 0xb921ffc25707f3) (w 0xac02e44398612 0x2ec029405d841a 0x19c099801b040e 0x1ec055401b80c6))) (q (q (w 0xb6c21c4053807e 0xa601380288177 0xb92103c03b0155 0xa24173420d860e) (w 0xa7e14f82048893 0x8e011826901f9 0x3f605380250155 0xb8a134c1db04e9)) (q (w 0xa0c171445185ae 0x52e0a5846c88b3 0x57c16d8477054d 0x11b6183845888bb) (w 0x11b223bc02f0219 0x432212c29d084a 0x67c192446d827e 0x8c412a81ba833f)))) (q (q (q (w 0xb6c0af845b013e 0x6ae0d581c4864b 0x96a227c44f02d9 0x84412d44798442) (w 0x30400980a488f7 0xa04228401380ee 0xa0601c80a880ef 0xb9a228c2d90871)) (q (w 0xb6422a447d85b2 0x86c0e981e888ab 0x8d41a1800a88ff 0xbb614e82ec8687) (w 0xd0a01fc03f06e1 0xe404981e108fe 0xd0e09e829483c3 0x8ca1b8c0390149))) (q (q (w 0x50c14c4225844a 0xa06048828088ff 0x1122240c0450151 0x57c0b5448385b6) (w 0x3d40b08166890b 0x4b40cc83ee82c3 0x2ce0c480b28333 0x626108821b0015)) (q (w 0xec2059c0b301a5 0xa3c1d443ef8176 0x121e022811e8753 0xea21f7c3ef0759) (w 0x9ec07382730556 0x6740b8839a8753 0xce418b828f08e6 0xba416b83a30752))))))) (q (q (q (q (q (q (w 0xe9c07383090872 0x39e1d683ef072e 0xcfa0b8c0f90545 0x39c1d8433984c6) (w 0xb04105829881cf 0x39c1c94299857e 0x176066805c81cf 0xc92066c3070849)) (q (w 0xb6c0dd42bf8626 0x7ac01081fe8377 0xf1402183568627 0xc9600783de8087) (w 0x10b219fc23706bd 0xa44158435f860e 0xe2612683888523 0x81a1c9c40707d9))) (q (q (w 0x92c090420780f6 0x12073c0e70492 0x832090c21d0432 0x9fc19c420d85b2) (w 0x92e14984868493 0x89c17080990465 0xce603d846a8133 0x1122171c28905c5)) (q (w 0xa24174439785b2 0x5f423b817e8737 0xbe017845e8747 0x59c0b58079034d) (w 0xe9e18482e8834f 0x10621d4c2c902cd 0xa2420343ad874e 0x1c21d6c417075a)))) (q (q (q (w 0xe41bb407182ca 0xa7414282c082cb 0xf7e03c84368763 0x7260ce830f0391) (w 0x4b21f6c3ad08dd 0x6040d981b501d6 0xdda0bfc3ad02fe 0xeb409643ef8122)) (q (w 0x6961d681a4825b 0x64a0cac3ad0329 0xeb42224193875a 0xaee1d682ba880f) (w 0x49a002c3ad0009 0xeb409a4127875a 0x2e1d6800a826b 0x54a007c3ad001d))) (q (q (w 0xeb40f04153875a 0x6261d6818883c3 0x4820ccc3ad0331 0xeb41924121875a) (w 0xeb604d817a864b 0x49a15bc14f056d 0x3c1cc415782ae 0x6260c48399800a)) (q (w 0x14007800b0739 0x1400781fc873b 0x16c05980d883fb 0x3a40b5405b811a) (w 0x3d406a40b381da 0x6e40db812c882f 0x10660a18406836f 0xd6403a807d06c1))))) (q (q (q (q (w 0xfbe1f783dc884b 0xe620fec00b03f9 0x6cc09643998016 0xeb608383ac8367) (w 0x11020d9c1b50365 0x2bc09641b58372 0x23c05340af836e 0x26c04b83f6885b)) (q (w 0x22405d83768883 0x5fc15d44458122 0xa420bfc15f088e 0x24403f42918622) (w 0x4da03fc0690002 0xe9209bc169080e 0xdac02280a900a6 0x4441da8237086a))) (q (q (w 0x21c04683f68577 0x86410e8350874b 0x10d612b83508433 0x1cc03d805b07ed) (w 0xb44151812c80b7 0x47c09f840702c2 0x3d4022828d023a 0x107c205823706d6)) (q (w 0x7640f74161875e 0xc4c019810e83b3 0x92c08e816b027e 0xb5c16480450526) (w 0x8240ec4033866a 0xbd20ecc1ff03e6 0x2a20f9c3bb0402 0x7fc0ec81e50062)))) (q (q (q (w 0xb5c0d2803301e6 0xcd40228427058a 0xaec21482290526 0x74c1a1403382c2) (w 0xb141d4826f04da 0x3d414983350566 0x8dc2148365008b 0x4441da81610066)) (q (w 0x3ce03983f68067 0x7ac0f7820903c9 0x2b605683f68223 0x43a0b0c45b0399) (w 0x47c08e810f827e 0x76602c8066834b 0x79611e824306a1 0x9741ff823d06a1))) (q (q (w 0x9441a841eb88c6 0x6bc21d41ef87fe 0x7ac23181ee83ff 0x1de03b83d683d7) (w 0x6220f7c0690301 0x97412f83ff047a 0x7f611e81fc8313 0xa7a100c2510731)) (q (w 0x55a104c30b033a 0x42c1fb415784ce 0x75407d826e8453 0xc9410982c08497) (w 0x9ac175815303a6 0x11a417682cb04da 0x7ac1c64153853a 0x54e142815283a7)))))) (q (q (q (q (q (w 0xa92109c21f0761 0xaf2133c23d0486 0x118c0fe426f855a 0xc7c1ec41fd87fe) (w 0x118c0c48380853f 0x2d611c80b48313 0xce211cc2dd0491 0xc34109424982be)) (q (w 0x11621480448427 0x16a09bc0b3026d 0x10ba02dc07903f2 0x6fa0fcc1a300f2) (w 0x2ec1db42a381b6 0xb0c0fe81f2854b 0x7f61af839b05ca 0x6220ffc24d03fd))) (q (q (w 0x6261ff84630402 0x806175823d03e5 0x62215dc39b06c9 0xa241e540c38186) (w 0xc2415d4189874e 0x53c15142bb846e 0x30c1ba829f0702 0x1de05d830900ee)) (q (w 0x7040b783f3064d 0x103c1ce814f07fe 0xe2418240c3835a 0x40c204839307fe) (w 0x2ec03b81ad0186 0x804174827b05ae 0x10e416181f30486 0x70a03bc3090736)))) (q (q (q (w 0xdcc1bf81ff0682 0x7f415283c10786 0xe6c102818d00ee 0x7e416b830906be) (w 0x6c41c140778872 0xee41e883ff0206 0x7cc104826707c6 0xba405d835f0736)) (q (w 0x10e416b82c30612 0x10a40c482bb00ee 0x30e128843480ef 0x11a409682cb02e1) (w 0xaf40a1840705da 0x102c109829d050a 0x59c07c83ec82df 0x2ba0b8c15f08d2))) (q (q (w 0x3ca057c1b704c2 0x23c21684650502 0xdc405680be811f 0x1e412281a30026) (w 0x4a40a083e68027 0x18c099815b08f2 0xfdc02a80670036 0x10fc110807300f6)) (q (w 0x11ec00240ad8082 0xe9406480b100a2 0x68c00980c1017e 0x74a009c079048a) (w 0x1dc1e64051810a 0x5c420c82bc8193 0x102c142829d0426 0xc3410f805107b6))))) (q (q (q (q (w 0x3240408077075e 0xc9c199830080a3 0xd5c0d680e3038a 0x4c05683db06f6) (w 0x6f411b836b011e 0x53c064822b0102 0x1dc1e280510836 0x1cc03d822881e7)) (q (w 0x104416f817f0302 0xdec06d83030556 0x2141ed815f07be 0x53c079838d035e) (w 0x8ac06480510836 0x8dc1b583af0102 0x1182028c077078a 0x5bc064408182be))) (q (q (w 0x1dc1d7830d043e 0x5cc1918300810b 0xdac04783db035a 0x8b2079c077046e) (w 0xb7c131827f04d2 0xaac19384110662 0x36c18181c50552 0x4ce0d783df06f6)) (q (w 0x13413281290331 0x7a40f6806d016a 0x11e405f80c1014a 0x91403c80410442) (w 0x36c06f837b06ae 0x7040e281db031a 0xfcc18a8327045a 0xe340d7813307b6)))) (q (q (q (w 0x8dc1b583af01e6 0xfc4193404180ee 0xd5c07181c500db 0x106c0a781bd015a) (w 0x23c1ed81ad078a 0x2961bd824d071a 0xe940ea80fb089d 0xbc40f2805b014a)) (q (w 0xe3400981eb048e 0x1dc11b836b049a 0x11c073405b831a 0x5d415b81010226) (w 0xc8418d833b0536 0xbac193832905f6 0x8440718351038a 0x96c1ab820f0436))) (q (q (w 0x6440c7805b08f2 0x53c1fa8415031a 0xdec12383c50836 0x23c1ed81ad0026) (w 0x8dc1b5824d071a 0x1b40e0401380ee 0x23c1ed81ad0026 0x324020824d071a)) (q (w 0x21420d814f0816 0xf1411b836b00a2 0x17412f401380ee 0xe4110801b0152) (w 0x5041fb815d026a 0x49c0e3807302a6 0x67402f805305de 0xfa418783cd0392)))))))) (q (q (q (q (q (q (q (w 0x8dc1b583af0026 0x4b2009c03300ee 0x109421b401b855a 0x3ac0c0403386b2) (w 0x484031403981da 0x362020c0b1018a 0x4b2023c25700b2 0x12402040518282)) (q (w 0x16602a80628083 0x16e16382d302f9 0x76202ec19d02ad 0xc4420e405f842a) (w 0x1de11e825c80db 0x21607280dd0699 0x100a03bc24f00ed 0x4c1cf408f8026))) (q (q (w 0x94c0ee822e814b 0x2d612983f8815b 0x73a05fc46306a1 0x2b41e980990032) (w 0x94c170821103ba 0x31600983e48183 0x7c405a8077017d 0xc4418f4077861e)) (q (w 0x29622880a4816b 0x3a40768125034d 0xe5c19e40bf8256 0x3260048003001a) (w 0x3241cf8013017d 0x32615983ae817f 0xd741d780bf0729 0x2fe0048003001a)))) (q (q (q (w 0xa5407780e90405 0x3bc074812504da 0x2941d082b50512 0x34001800907ee) (w 0x26110844c8007 0x7dc0fd845106a1 0x2961bb800303ea 0x9e413a8149052d)) (q (w 0x294062837681b3 0xc0fa81f703f6 0x4bc09d829881cf 0x93c11240ed8246) (w 0x3ce166841281df 0xc12080c189079d 0x44e13e81ad0206 0xbfc1a2833704e5))) (q (q (w 0x49608083cc8243 0x9e2093c3330841 0x77c131827f0292 0x4a6157829705ba) (w 0x1460c2813100a1 0x3e4136813d02cd 0x4ae13f815f04c6 0x11c2097c18505f9)) (q (w 0x1ae035812f00de 0x62c17e806908e1 0xb7c03582d5030e 0x4b2035c15f04c6) (w 0x1ac00681090256 0x1bc0af81ee80df 0x4f40b6410985be 0x4b2095c0f904da))))) (q (q (q (q (w 0x9dc084812b0296 0xb7c006806b00de 0x732006c15f04c6 0x9d4075810b0496) (w 0x3413182df04ee 0x42c22d83b280d7 0x1be0af826305be 0x9ac15c82b107ed)) (q (w 0x7340fb81cb01b2 0x3413182df00de 0x36131824b00d6 0x9b415c82b1075d) (w 0x3407480030756 0xe2a006c26300d6 0xc1d5406b81ce 0x3ec0eb82708007))) (q (q (w 0x2c412880d280df 0x3e40d0816c81a7 0x39e06e836e81b3 0x3a603a807d00d5) (w 0xd8a006c27f0019 0x2cc0bf40eb8026 0x3e6002806a8167 0xcd207dc1230879)) (q (w 0x4c1fd410985b2 0x48e0d9817c8217 0x692095c28308a9 0x8400f8111012a) (w 0x1a4189803106ee 0x12041b6401f8146 0xdb2010c3c7046e 0x842024031846e)))) (q (q (q (w 0x11602283ce8043 0xa4c022801f0895 0x101401082cd0062 0x7e1e38109078e) (w 0x8607281510861 0x592022c39b0819 0x2a4053846500e6 0x44c07940698202)) (q (w 0x23404983ef071e 0xfac00f80070002 0x44a003c04500da 0x104c043808b071e) (w 0x7c02982cd06ee 0x1c022806d07d6 0xf740408444800f 0x1e0808069000e))) (q (q (w 0x40c155827d0241 0x1c018401f835a 0xe5c2064007880a 0x8fc11d4007800e) (w 0x1c20f40318162 0x1360268158808b 0x492029c30d0845 0x90c1f240698326)) (q (w 0x8dc200406d847a 0xc612880308103 0x21e013802502f5 0xde2045c1bb0249) (w 0x79c092408d8026 0x3c05280c48127 0x25612180050016 0x3e2014c02903c5)))))) (q (q (q (q (q (w 0x28e10d800f0016 0x492052c429000d 0xa9c092407980f2 0x3ce0b181248163) (w 0x18606b805100c1 0x49206bc4430249 0x3dc09240f982d6 0x4060c1812481ef)) (q (w 0x492081c1690249 0x1f409241098336 0x1d603a812480fb 0x492039c0730249) (w 0x57c092407b80f6 0x44e0cb81248223 0x49207ac0f50249 0x35409241218346))) (q (q (w 0x4be0ca812481ab 0x492098c4670249 0x101c092413385de 0x4ee0a28124826b) (w 0x49209ec4610249 0x5c092414588d6 0x52622e8124802f 0x4920a5c2bf0249)) (q (w 0x12140924151833e 0x55e103812482a7 0x4920acc2490249 0x11c409240b38166) (w 0x576212812482b7 0x49209bc1370249 0x105c092415f865e 0x596217812482c7)))) (q (q (q (w 0x49202ec05d0249 0x1bc09240338066 0x36606c812480df 0x492074c0e90249) (w 0xf24092400d801a 0x28e10880a2824b 0x4bc09f814700cd 0x59e0098044828f)) (q (w 0x10120b4c1290471 0x100c1fd839b0612 0xbcc137813482d7 0xb6418482e282db) (w 0xef41cb83c482df 0x2520b8c3bf02ce 0x29402e4095847a 0x1de03b830f011e))) (q (q (w 0x4bc0af809307ed 0xeb408883af036a 0x110403e812482e7 0x58c0b8412582e6) (w 0x9b416582f682c7 0x5ce14e8283060e 0x334036821702d9 0xe7c14e81730506)) (q (w 0x7c200410b8216 0x6a0b9c2cd07fa 0x5b4076805305da 0x334036810b042e) (w 0xc1c1cf83fb053a 0x17200dc2cd051e 0x5cc1ea405d8616 0x5c402e83e10176))))) (q (q (q (q (w 0x5c200dc0a50036 0x3d40b8405d823e 0x1cc07980f880db 0x3360ab83568177) (w 0x5c201bc03702e1 0x3ec1d140ed823a 0xd3207ac1110126 0xfda07cc0e301b6)) (q (w 0x36c1ad40cd819a 0x39c1ac410b81c2 0x36c1c240e78216 0x42e03d80730022) (w 0xe14071803b0699 0xec1a5411d86de 0x47406d80df0022 0x29c07e80ab0112))) (q (q (w 0xb6c07c837a8023 0xbc0548181006a 0x444008810b00fe 0x7ec05a83508023) (w 0x1cc0fa806b03ee 0x10b405080bf00f6 0x460de80110502 0xbe00880790859)) (q (w 0x460088079014d 0xd61c680df0199 0x44405a813d00d5 0x440488089006a) (w 0xb6c0594011805e 0x2e410e8058805f 0x9c02380d10016 0xb1c161803102f2)))) (q (q (q (w 0x10405e403580aa 0x16201dc0490262 0x8840324041804e 0xacc035406580ae) (w 0x26c09f80650882 0x5c0314079812e 0x49403e81450092 0xb6c01884410432)) (q (w 0x1e40be805b0586 0x5e08881b900ae 0xe8a01dc07d0075 0xa4416a80c50272) (w 0x7dc0e882cd05b6 0x7ec03581cf03ea 0x444097803b0882 0xee04b809b013a))) (q (q (w 0xec001c0c90005 0x3741be4017802e 0x8dc1c3403b86ba 0x1260af8385013e) (w 0x4401d812f01ba 0x294011845280af 0x940a4845705ce 0x40c0af816102ba)) (q (w 0x15c1b582db01aa 0x4bc08880b7037a 0x8e00880170076 0xee1c680dd06d5) (w 0x5c06e80d70091 0x12409080068093 0x12600880170076 0x2dc019c033000d))))))) (q (q (q (q (q (q (w 0x8840a0806680af 0xac01281490046 0x12401d80570002 0xca000c011002e) (w 0xd2406f835b0136 0x405b801106d6 0x1f40a28354802f 0x21404d8097069e)) (q (w 0x444000801701ca 0x52c11b83528003 0x1d40a8834f020e 0xe40c081b700fa) (w 0xd5c16d80b1005e 0x408880e5010a 0x6dc0a88364802f 0xd2405880df06b6))) (q (q (w 0x6f400b80bf06d6 0x96200bc0010022 0x88c188806708b2 0x49c18e81148047) (w 0x8c1b4827d029e 0x41c06a817101e2 0x3fc0978027005a 0x4ec0d4807d02ba)) (q (w 0x2c401783670302 0x2fc1b582cd05b6 0x2dc00881bd0222 0x19a011c0170002) (w 0xb4083832d0442 0x1f40de806b004e 0x9609780d500ea 0x434045801d0081)))) (q (q (q (w 0x88c188829108b2 0x4ec09780d5004a 0xb6c01780390302 0x40de8111059a) (w 0x13c02c401d802e 0x6dc05780870186 0x88c1d78055009a 0x5540278350804b)) (q (w 0xb0c163810d0062 0x56c0bd8047024a 0x9e01282230202 0x4bc07b815f07ed) (w 0x9c015c1b9036e 0xaa012c3af004a 0x1941fb4027875e 0xb1c086846d00e2))) (q (q (w 0x4040ad817b024a 0x9601280e9004e 0x21c01a814702c9 0x102a013c10102f6) (w 0x86401381b702a2 0xebc012805501a6 0x8c06e801d071a 0xdaa000c001002e)) (q (w 0xba00bc37b01c2 0x39c04d801708ea 0x1a00ec0110002 0x294086402388a2) (w 0xb6c08881810276 0x540304025859a 0x33c06380cb0096 0x3d407d81b7026e))))) (q (q (q (q (w 0xd8404980a501d6 0xd240118025012e 0x44405f835901c6 0xb3400e80e7037a) (w 0x44000801705b6 0x8c0468006803b 0x400b801d01c2 0xa1402940018022)) (q (w 0x8341fb4011843e 0xddc03581670722 0x9610f80a2803b 0x6aa013c1110245) (w 0xa2c0b8402b81ba 0xbe1438170805b 0x5c2018c28d02e1 0x4140b84033807a))) (q (q (w 0xe60838170806b 0x5c201dc11902e1 0x46c0b8403d822e 0x2c002801c8083) (w 0x6fc1c64005801e 0x5ec01e8441029a 0x72005c039010e 0x4a410580290032)) (q (w 0xb7411c827f04c6 0xb423e400f83be 0xa60a680408033 0xc9a020c02d0865) (w 0x43c0764047824e 0x1b40a9404980ba 0x5f4028803a8097 0x1a401a8026809b)))) (q (q (q (w 0x78400e40278212 0x3fc014403f807e 0x5dc028803c8053 0x904012825a809f) (w 0x3bc002402584aa 0xc0964005846a 0x156001813480a7 0x14202bc0030181)) (q (w 0xc18c40518006 0x13e001804e80b3 0x132013c003004d 0x8dc20140038006) (w 0x107c03b83e8809b 0x1c009801a80b7 0x2741708004800f 0x4e02b847e800b))) (q (q (w 0x5a400782270159 0x44c176400f85ba 0x3b402880868037 0x12201dc0390076) (w 0xc40f0801d0066 0x14a019c06d0176 0x50c079807301b2 0x84c008803f0036)) (q (w 0x1140b3816b061a 0x3ac095836a807f 0x106a01fc045007e 0x11401f840108a2) (w 0x50c029403f82ce 0x6c00882130266 0x6e095841f061a 0xfc00d82b30099)))))) (q (q (q (q (w 0x9612280248037 0x20400d83970835 0xdaa00dc03f0036 0xad40078033072e) (w 0x17c04a40338036 0x10c1ab814d0012 0x9400b80210862 0x26050807707d2)) (q (w 0x1dc1f481ad0841 0x10c0144017883e 0xc5c010802b0106 0xfa400b83470656) (w 0x2200bc41f00ee 0x6b400b838d008e 0x104420f807707d2 0x64036801b0062))) (q (q (w 0x6c15a800f0066 0x10440b784128013 0x26004801b003e 0x11403b816f07d1) (w 0x6c15a800f0012 0x114003808e8013 0xf6a004c009000f 0x260038009072e)) (q (w 0xbc02a80350005 0x1b4088841b083e 0xb84020800902c6 0x72001c0070012) (w 0x2403681590176 0xbe400a804e801f 0x15401a813b02fa 0x58c0368111083e)))) (q (q (q (w 0x6400482e10096 0x2c028803c802b 0x56400780370072 0xc0b1818d00da) (w 0x2400684110002 0x132001c0150806 0x104001836b002a 0x2e02d80038012)) (q (w 0xec1f0800f067d 0x2c16d802d004e 0x1b40b18003002a 0xa1400940038012) (w 0x2400680110426 0xb3c03780588017 0x8cc11880990542 0x2404e82e1000a))) (q (w 0x2c20f400584aa 0x6bc215400b8836 0xe32007c2ab029e 0x104420f800f000a) (w 0x2c0048001001a 0x16c00383970006 0x102c000c0090906 0x59c00083fb0046)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2689107 : (runProg 5 (evenMask 217) (s2689107,get4 s2689107 0) p2689107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h42 h44 h58 h59 h63 h64 h80 h92 h100 h106 h112
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u58 (R u57 (R u42 Z2949 42) 57) 58)
  have u62 := (R u58 (R u57 (R u42 Z2952 42) 57) 58)
  have u50 := (R u58 (R u57 (R u42 Z2954 42) 57) 58)
  have u26 := (R u58 (R u57 (R u42 Z2956 42) 57) 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2689107 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1934 101),Z4129,(R u65 Z19 65)⟩,⟨Z512,(R u100 Z2681 100),Z512,Z512⟩,⟨Z941,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z941,Z941⟩,⟨(R Z1391 u92 92),Z3965,(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u112 (R u100 Z2055 100) 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z565,Z2796,Z565,Z565⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3572,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1544,(R Z4002 u50 50),Z1544,Z1544⟩⟩,⟨⟨(R u100 Z185 100),Z2365,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z723 u80 80),Z2911,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u85 Z1157 85),Z3880,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R (R Z1628 u28 28) u64 64),Z4027,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R Z400 u80 80),(R u112 (R (R Z2487 u80 80) u108 108) 112),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z789,(R u121 Z3041 121),Z789,Z789⟩,⟨(R u121 Z1268 121),Z3927,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z1800 100),Z4069,(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 Z1985 101),(R Z4144 u50 50),(R u65 Z26 65)⟩,⟨Z541,(R u100 Z2687 100),Z541,Z541⟩,⟨Z980,(R u112 Z3302 112),Z980,Z980⟩,⟨(R u85 Z1487 85),(R Z3973 u50 50),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u65 Z118 65),Z2170,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z2806,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u85 Z1066 85),Z3617,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1553,Z4009,Z1553,Z1553⟩⟩,⟨⟨Z284,(R u63 Z2394 63),Z284,Z284⟩,⟨Z763,(R u121 Z2938 121),Z763,Z763⟩,⟨(R u85 Z1168 85),Z3895,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z4037 u26 26),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩⟩,⟨⟨(R u65 Z434 65),Z2583,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z3104 u92 92) u108 108) u122 122),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1337 u92 92) u122 122),Z3936,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z4076 u60 60),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u112 (R u100 Z2042 100) 112),(R Z4151 u60 60),(R (R u65 Z34 65) u69 69)⟩,⟨Z546,Z2691,Z546,Z546⟩,⟨Z989,(R u112 Z3307 112),Z989,Z989⟩,⟨Z1514,Z3982,Z1514,Z1514⟩⟩,⟨⟨(R u65 Z129 65),(R Z2218 u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z648,(R Z2856 u127 127),Z648,Z648⟩,⟨(R u85 Z1104 85),Z3716,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u63 Z1572 63),(R Z4013 u62 62),(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z291,(R u112 Z2412 112),Z291,Z291⟩,⟨(R Z771 u80 80),(R u121 Z2943 121),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1202,Z3905,Z1202,Z1202⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4050,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z455,(R Z2592 u122 122),Z455,Z455⟩,⟨Z883,Z3198,Z883,Z883⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z3942,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4090,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u112 Z2046 112),(R Z4159 u62 62),(R u65 Z65 65)⟩,⟨Z554,(R u101 (R u85 Z2746 85) 101),Z554,Z554⟩,⟨(R Z1037 u92 92),Z3341,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1536,Z3986,Z1536,Z1536⟩⟩,⟨⟨(R u100 Z176 100),(R u101 Z2317 101),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z702,Z2887,Z702,Z702⟩,⟨(R u85 Z1108 85),Z3792,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1596,Z4019,Z1596,Z1596⟩⟩,⟨⟨Z335,Z2421,Z335,Z335⟩,⟨(R Z775 u80 80),(R u121 Z3028 121),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1224,Z3918,Z1224,Z1224⟩,⟨(R Z1763 u106 106),Z4061,(R Z1763 u106 106),(R Z1763 u106 106)⟩⟩,⟨⟨Z497,Z2644,Z497,Z497⟩,⟨Z927,(R Z3207 u122 122),Z927,Z927⟩,⟨Z1385,Z3951,Z1385,Z1385⟩,⟨(R u101 Z1895 101),(R Z4100 u62 62),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 Z1937 101),(R Z4130 u60 60),(R u65 Z22 65)⟩,⟨Z518,Z2684,Z518,Z518⟩,⟨Z945,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z945,Z945⟩,⟨(R Z1392 u92 92),Z3966,(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R u112 Z2057 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z593,Z2797,Z593,Z593⟩,⟨(R u85 Z1060 85),Z3575,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1545,Z4003,Z1545,Z1545⟩⟩,⟨⟨(R u100 Z186 100),(R u112 Z2369 112),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z724,(R u121 Z2935 121),Z724,Z724⟩,⟨(R u85 Z1159 85),Z3881,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R (R Z1629 u28 28) u64 64),Z4030,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨(R Z401 u80 80),(R u121 Z2516 121),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z791,(R (R Z3100 u92 92) u122 122),Z791,Z791⟩,⟨(R u121 Z1271 121),Z3930,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z1801 100),Z4072,(R u100 Z1801 100),(R u100 Z1801 100)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 Z1987 101),(R (R Z4145 u50 50) u60 60),(R u65 Z27 65)⟩,⟨Z542,Z2688,Z542,Z542⟩,⟨Z982,Z3303,Z982,Z982⟩,⟨(R u85 Z1488 85),Z3974,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u44 Z2177 44),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R u63 Z2811 63),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u85 Z1069 85),Z3619,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1559,Z4010,Z1559,Z1559⟩⟩,⟨⟨Z285,(R u63 Z2399 63),Z285,Z285⟩,⟨Z767,(R u121 Z2939 121),Z767,Z767⟩,⟨(R u85 Z1170 85),Z3896,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4042 u26 26) u50 50),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u65 Z441 65),(R Z2588 u122 122),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z3137 121),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z3937 u60 60),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z4077 u62 62),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u100 Z2043 100),(R Z4152 u62 62),(R u65 Z62 65)⟩,⟨Z547,(R u100 Z2693 100),Z547,Z547⟩,⟨Z999,(R u112 Z3309 112),Z999,Z999⟩,⟨Z1527,(R Z3983 u26 26),Z1527,Z1527⟩⟩,⟨⟨(R u65 Z130 65),(R Z2219 u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z669 u69 69),(R Z2858 u127 127),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1105 85),Z3719,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1580,(R Z4014 u62 62),Z1580,Z1580⟩⟩,⟨⟨(R Z298 u69 69),(R u112 Z2413 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z772 u80 80),(R u121 Z2944 121),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1217,Z3908,Z1217,Z1217⟩,⟨(R u100 Z1750 100),Z4052,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨Z488,(R (R Z2616 u49 49) u59 59),Z488,Z488⟩,⟨Z923,Z3200,Z923,Z923⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z3943,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u101 Z1889 101),Z4096,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u112 (R u100 Z2048 100) 112),(R Z4162 u60 60),(R u65 Z66 65)⟩,⟨Z555,Z2753,Z555,Z555⟩,⟨Z1038,Z3395,Z1038,Z1038⟩,⟨Z1537,Z3987,Z1537,Z1537⟩⟩,⟨⟨Z178,Z2325,Z178,Z178⟩,⟨Z715,Z2900,Z715,Z715⟩,⟨(R u85 Z1109 85),Z3829,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z1603 u127 127),Z4021,(R Z1603 u127 127),(R Z1603 u127 127)⟩⟩,⟨⟨Z344,(R u112 (R (R Z2483 u80 80) u108 108) 112),Z344,Z344⟩,⟨Z780,(R u121 Z3029 121),Z780,Z780⟩,⟨Z1230,Z3919,Z1230,Z1230⟩,⟨Z1765,(R Z4062 u60 60),Z1765,Z1765⟩⟩,⟨⟨Z499,Z2647,Z499,Z499⟩,⟨Z929,(R Z3209 u122 122),Z929,Z929⟩,⟨(R Z1388 u92 92),(R Z3958 u60 60),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u101 Z1898 101),(R Z4125 u50 50),(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 Z1939 101),(R Z4131 u62 62),(R u65 Z23 65)⟩,⟨Z531,(R u100 Z2685 100),Z531,Z531⟩,⟨Z967,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z967,Z967⟩,⟨(R u85 Z1475 85),Z3968,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z2102 121),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z613 u80 80) u108 108),Z2802,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u85 Z1061 85),Z3579,(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨Z1546,Z4004,Z1546,Z1546⟩⟩,⟨⟨(R u100 Z187 100),(R u112 Z2371 112),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z761,(R u121 Z2936 121),Z761,Z761⟩,⟨(R u85 Z1166 85),Z3883,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z4031 u60 60),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),Z2579,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z794,(R (R (R Z3101 u92 92) u108 108) u122 122),Z794,Z794⟩,⟨(R u121 Z1277 121),(R Z3932 u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1817,Z4074,Z1817,Z1817⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z1999 101),(R (R Z4146 u50 50) u62 62),(R u65 Z31 65)⟩,⟨Z543,(R u100 Z2689 100),Z543,Z543⟩,⟨Z985,(R u112 Z3304 112),Z985,Z985⟩,⟨Z1500,(R Z3978 u60 60),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z2196 u41 41) u59 59),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z645,Z2842,Z645,Z645⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3620,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u63 Z1560 63),(R Z4011 u60 60),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z287,(R u63 Z2401 63),Z287,Z287⟩,⟨Z768,(R u121 Z2941 121),Z768,Z768⟩,⟨Z1182,Z3897,Z1182,Z1182⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4047 u26 26) u60 60),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2589 u122 122),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z3138 121),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R Z1339 u122 122),(R Z3938 u62 62),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R u100 Z1869 100) u108 108),Z4084,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u100 Z2044 100),(R Z4156 u60 60),(R u65 Z63 65)⟩,⟨Z548,(R u101 (R u85 Z2736 85) 101),Z548,Z548⟩,⟨(R Z1011 u28 28),Z3333,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1532,(R Z3984 u26 26),Z1532,Z1532⟩⟩,⟨⟨Z172,(R Z2221 u108 108),Z172,Z172⟩,⟨(R Z670 u69 69),Z2859,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1106 85),Z3756,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1584,(R Z4017 u26 26),Z1584,Z1584⟩⟩,⟨⟨Z331,(R u112 Z2415 112),Z331,Z331⟩,⟨(R Z773 u80 80),(R (R u121 Z2945 121) u122 122),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1218,(R Z3910 u50 50),Z1218,Z1218⟩,⟨(R u100 Z1754 100),Z4055,(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨Z491,Z2641,Z491,Z491⟩,⟨Z924,(R Z3205 u122 122),Z924,Z924⟩,⟨(R (R Z1366 u28 28) u59 59),Z3945,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R u101 Z1890 101),(R Z4097 u60 60),(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u112 Z2052 112),(R Z4163 u62 62),(R u65 Z67 65)⟩,⟨Z557,Z2790,Z557,Z557⟩,⟨(R Z1039 u92 92),Z3508,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1539,Z3988,Z1539,Z1539⟩⟩,⟨⟨Z181,(R u112 Z2358 112),Z181,Z181⟩,⟨(R Z718 u80 80),Z2906,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u85 Z1111 85),Z3830,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1606,Z4024,Z1606,Z1606⟩⟩,⟨⟨(R Z352 u69 69),(R u112 (R (R Z2484 u80 80) u108 108) 112),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z783,(R u121 Z3039 121),Z783,Z783⟩,⟨Z1231,Z3921,Z1231,Z1231⟩,⟨(R u100 Z1796 100),(R Z4063 u62 62),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨Z502,Z2654,Z502,Z502⟩,⟨Z932,(R Z3210 u122 122),Z932,Z932⟩,⟨(R Z1389 u92 92),Z3962,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z4126,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u101 Z1940 101),(R Z4143 u50 50),(R u65 Z25 65)⟩,⟨Z539,Z2686,Z539,Z539⟩,⟨Z970,Z3301,Z970,Z970⟩,⟨(R u85 Z1482 85),Z3971,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z2106 121),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z2803,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u85 Z1062 85),Z3614,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1550,Z4006,Z1550,Z1550⟩⟩,⟨⟨Z262,Z2382,Z262,Z262⟩,⟨Z762,(R u121 Z2937 121),Z762,Z762⟩,⟨(R u85 Z1167 85),Z3886,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z4032 u62 62),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩⟩,⟨⟨(R Z404 u80 80),Z2580,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z3102 u92 92) u108 108) u122 122),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1336 u92 92) u122 122),Z3933,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R u100 Z1865 100) u108 108),Z4075,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2011,Z4150,(R u65 Z32 65)⟩,⟨Z544,(R u100 Z2690 100),Z544,Z544⟩,⟨Z988,(R u112 Z3306 112),Z988,Z988⟩,⟨Z1503,(R Z3979 u62 62),Z1503,Z1503⟩⟩,⟨⟨(R u65 Z128 65),(R Z2217 u108 108),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z647,(R Z2853 u127 127),Z647,Z647⟩,⟨(R u85 Z1103 85),Z3668,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u63 Z1563 63),(R Z4012 u60 60),(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩,⟨⟨Z288,(R u112 Z2409 112),Z288,Z288⟩,⟨Z769,(R u121 Z2942 121),Z769,Z769⟩,⟨Z1200,Z3899,Z1200,Z1200⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4048 u26 26) u62 62),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u65 Z447 65),(R Z2591 u122 122),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z3155 u127 127),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1340 u92 92) u122 122),Z3940,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z4088 u50 50),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u112 Z2045 112),(R Z4157 u60 60),(R u65 Z64 65)⟩,⟨Z550,(R u101 (R u85 Z2742 85) 101),Z550,Z550⟩,⟨(R Z1036 u92 92),Z3339,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1533,Z3985,Z1533,Z1533⟩⟩,⟨⟨Z175,(R u44 (R u42 Z2227 42) 44),Z175,Z175⟩,⟨Z671,(R Z2885 u64 64),Z671,Z671⟩,⟨(R u85 Z1107 85),Z3787,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1591,Z4018,Z1591,Z1591⟩⟩,⟨⟨Z334,(R u112 Z2417 112),Z334,Z334⟩,⟨(R Z774 u80 80),(R u121 Z3027 121),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1223,(R Z3915 u60 60),Z1223,Z1223⟩,⟨Z1757,Z4058,Z1757,Z1757⟩⟩,⟨⟨Z496,Z2642,Z496,Z496⟩,⟨Z926,(R Z3206 u122 122),Z926,Z926⟩,⟨Z1384,Z3948,Z1384,Z1384⟩,⟨(R u101 Z1894 101),(R Z4098 u60 60),(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u112 (R u100 Z2054 100) 112),(R (R Z4165 u60 60) u62 62),(R u65 Z69 65)⟩,⟨Z558,Z2794,Z558,Z558⟩,⟨(R Z1041 u92 92),Z3524,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1543,Z3998,Z1543,Z1543⟩⟩,⟨⟨(R u100 Z182 100),(R u112 Z2359 112),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z720 u80 80),Z2907,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u85 Z1156 85),Z3861,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R Z1627 u28 28),(R Z4026 u50 50),(R Z1627 u28 28),(R Z1627 u28 28)⟩⟩,⟨⟨Z379,(R u112 (R (R Z2486 u80 80) u108 108) 112),Z379,Z379⟩,⟨Z785,(R u121 Z3040 121),Z785,Z785⟩,⟨(R u121 Z1265 121),Z3925,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 Z1799 100),Z4066,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R Z507 u106 106),(R u100 Z2676 100),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z936,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z936,Z936⟩,⟨(R Z1390 u92 92),Z3963,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u101 Z1932 101),Z4128,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2689107 ok2689107)
