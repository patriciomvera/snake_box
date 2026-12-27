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
private def s2689107 : Store4 := (node (node (node (node (node (lf 1106053) (lf 136904835915945) (lf 1106053) (lf 1106053)) (node (lf 12684861595) (lf 25636487230) (lf 12684861595) (lf 12684861595)) (node (lf 12282405043) (lf 105565330604086) (lf 12282405043) (lf 12282405043)) (lf 15638077639)) (node (node (lf 10134560903) (lf 139104396091621) (lf 10134560903) (lf 10134560903)) (node (lf 95119098552453) (lf 3547567) (lf 95119098552453) (lf 95119098552453)) (node (lf 1107989974220161190) (lf 15302574166) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 14027448519)) (node (node (lf 10403094675) (lf 141303419347121) (lf 10403094675) (lf 10403094675)) (node (lf 1044931881915957412) (lf 117657945423896) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 139100905971885) (lf 16913399920) (lf 139100905971885) (lf 139100905971885)) (lf 1108003719927611542)) (node (node (lf 118207768879239) (lf 16712130743) (lf 118207768879239) (lf 118207768879239)) (node (lf 11879702695) (lf 16107462768) (lf 11879702695) (lf 11879702695)) (lf 12953575601) (lf 8634112179769926238370))) (node (node (node (lf 1204359) (lf 132506789388457) (lf 1204359) (lf 1204359)) (node (lf 1302673) (lf 17249050873) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 16644489270) (lf 12282388627) (lf 12282388627)) (lf 114362498449544)) (node (node (lf 13355901063) (lf 139104127590573) (lf 13355901063) (lf 13355901063)) (node (lf 8412490009117514285188) (lf 3424615) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819341499) (lf 16644751446) (lf 12819341499) (lf 12819341499)) (lf 1712209)) (node (node (lf 7748434236364146507923) (lf 2023651) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1044931881915941000) (lf 92369580261406) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 4362592287) (lf 16980353243)) (node (node (lf 118208171532423) (lf 140754200477928) (lf 118208171532423) (lf 118208171532423)) (node (lf 16040452263) (lf 100066832859176) (lf 16040452263) (lf 16040452263)) (lf 1630403) (lf 1062977070778040484))) (node (node (node (lf 1597587) (lf 16712081641) (lf 1597587) (lf 1597587)) (node (lf 1581209) (lf 17249018097) (lf 1581209) (lf 1581209)) (node (lf 846776247694688404) (lf 131954281152576) (lf 846776247694688404) (lf 846776247694688404)) (lf 1794253)) (node (node (lf 92919001325701) (lf 1957999) (lf 92919001325701) (lf 92919001325701)) (node (lf 100617059377319) (lf 3383707) (lf 100617059377319) (lf 100617059377319)) (node (lf 9224227824150620029082) (lf 2031844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1712273)) (node (node (lf 810733705035423890) (lf 2056403) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1053944579064430754) (lf 126454441230366) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 105015911309471) (lf 14967070935)) (node (node (lf 1253401) (lf 16980599003) (lf 1253401) (lf 1253401)) (node (lf 35737416572945) (lf 126455112319016) (lf 35737416572945) (lf 35737416572945)) (lf 15369543813) (lf 128108608643271))) (node (node (node (lf 11074084997) (lf 1941739) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 3359031) (lf 1368227) (lf 1368227)) (node (lf 1396149973036613654) (lf 1867971) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 15906513101)) (node (node (lf 11342651529) (lf 1076488969238724782) (lf 11342651529) (lf 11342651529)) (node (lf 8486322024707295297670) (lf 117657408552976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 139100906021045) (lf 16913317990) (lf 139100906021045) (lf 139100906021045)) (lf 1540282755446259734)) (node (node (lf 47832447000599) (lf 1728691) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992677) (lf 1597603) (lf 12684992677) (lf 12684992677)) (lf 1441187619047702576) (lf 2105567)) (node (node (lf 837756402579759250) (lf 1153060609606910172) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 132504104607919) (lf 1597620) (lf 132504104607919) (lf 132504104607919)) (lf 14430101703) (lf 1908841)))) (node (node (node (node (lf 1204357) (lf 15638257833) (lf 1204357) (lf 1204357)) (node (lf 10671579287) (lf 210014103650366) (lf 10671579287) (lf 10671579287)) (node (lf 12550840499) (lf 117659958689846) (lf 12550840499) (lf 12550840499)) (lf 14027382921)) (node (node (lf 11208302727) (lf 139104396091597) (lf 11208302727) (lf 11208302727)) (node (lf 125906229469349) (lf 3359063) (lf 125906229469349) (lf 125906229469349)) (node (lf 1107989974220161174) (lf 126458199326806) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16040730831)) (node (node (lf 14161191059) (lf 9445818464107210014928) (lf 14161191059) (lf 14161191059)) (node (lf 8560081976655523119240) (lf 15302066200) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7084401006900703232156) (lf 2064632) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1108007568553853078)) (node (node (lf 100615985488019) (lf 16577781975) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819243183) (lf 2031779) (lf 12819243183) (lf 12819243183)) (lf 12953559217) (lf 130307766132933))) (node (node (node (lf 1335431) (lf 16712016101) (lf 1335431) (lf 1335431)) (node (lf 1581215) (lf 141304224751809) (lf 1581215) (lf 1581215)) (node (lf 103366241173668) (lf 16912924726) (lf 103366241173668) (lf 103366241173668)) (lf 127557309087880)) (node (node (lf 13356032135) (lf 139104127393965) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 3539313) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685107355) (lf 16913186902) (lf 12685107355) (lf 12685107355)) (lf 1712335)) (node (node (lf 99516071190675) (lf 2023635) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433773) (lf 100066161770526) (lf 1433773) (lf 1433773)) (lf 4228309023) (lf 16980353229)) (node (node (lf 118209782210711) (lf 17181909238) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040583343) (lf 105564391079976) (lf 16040583343) (lf 16040583343)) (lf 1728707) (lf 1044961022799544484))) (node (node (node (lf 873787397950718084) (lf 136905372803241) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1581201) (lf 17249018049) (lf 1581201) (lf 1581201)) (node (lf 1499191) (lf 16644571200) (lf 1499191) (lf 1499191)) (lf 1695939)) (node (node (lf 10268778629) (lf 7584211047) (lf 10268778629) (lf 10268778629)) (node (lf 100616656707719) (lf 3441023) (lf 100616656707719) (lf 100616656707719)) (node (lf 1548349) (lf 2064612) (lf 1548349) (lf 1548349)) (lf 14698602707)) (node (node (lf 810733705035423876) (lf 2056371) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11879686309) (lf 16644292638) (lf 11879686309) (lf 11879686309)) (lf 864796144299262110) (lf 14967038159)) (node (node (lf 84122707067016) (lf 16980598971) (lf 84122707067016) (lf 84122707067016)) (node (lf 62126769446953) (lf 131952670539816) (lf 62126769446953) (lf 62126769446953)) (lf 125907840311429) (lf 9076870068535266394310))) (node (node (node (lf 13221568645) (lf 1958123) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 3522871) (lf 1466531) (lf 1466531)) (node (lf 105015642841239) (lf 16107724912) (lf 105015642841239) (lf 105015642841239)) (lf 14832738501)) (node (node (lf 6198790635083801870468) (lf 1974385) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 16644177936) (lf 1384489) (lf 1384489)) (node (lf 106115557138605) (lf 2031851) (lf 106115557138605) (lf 106115557138605)) (lf 1108007568553951430)) (node (node (lf 47832447049751) (lf 1126035161941164210) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906218149) (lf 14362632278) (lf 15906218149) (lf 15906218149)) (lf 175926223028284) (lf 2105553)) (node (node (lf 981871590655615122) (lf 1153060609606910140) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106114751766697) (lf 1867956) (lf 106114751766697) (lf 106114751766697)) (lf 15503909063) (lf 62129454243881)))) (node (node (node (node (lf 1335429) (lf 136905372803301) (lf 1335429) (lf 1335429)) (node (lf 1302685) (lf 210014103650366) (lf 1302685) (lf 1302685)) (node (lf 12148170899) (lf 126456051843126) (lf 12148170899) (lf 12148170899)) (lf 15637995657)) (node (node (lf 13355786375) (lf 139104396091565) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 3490135) (lf 125906229502117) (lf 125906229502117)) (node (lf 1107986125593821334) (lf 15772336214) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16040714439)) (node (node (lf 10403111059) (lf 9445818463007429755056) (lf 10403111059) (lf 10403111059)) (node (lf 1044928033423917192) (lf 16644243480) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 35738356211743) (lf 712729)) (node (node (lf 118209782145171) (lf 16577781943) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040468655) (lf 2064547) (lf 16040468655) (lf 16040468655)) (lf 1153027620231151792) (lf 130307766132901))) (node (node (node (lf 1597575) (lf 136904835899561) (lf 1597575) (lf 1597575)) (node (lf 1581213) (lf 17249050865) (lf 1581213) (lf 1581213)) (node (lf 103366241173652) (lf 117660629778496) (lf 103366241173652) (lf 103366241173652)) (lf 127557309071496)) (node (node (lf 92919001325703) (lf 8855504637150434525356) (lf 92919001325703) (lf 92919001325703)) (node (lf 1368103) (lf 3449251) (lf 1368103) (lf 1368103)) (node (lf 16845873339) (lf 1925348) (lf 16845873339) (lf 16845873339)) (lf 1712333)) (node (node (lf 99516071190661) (lf 2023603) (lf 99516071190661) (lf 99516071190661)) (node (lf 1417379) (lf 105563719991326) (lf 1417379) (lf 1417379)) (lf 106115691405495) (lf 16980353181)) (node (node (lf 118209782145159) (lf 16712122600) (lf 118209782145159) (lf 118209782145159)) (node (lf 8781505959783715618958) (lf 117659019165736) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1859779) (lf 1062975421309026468))) (node (node (node (lf 9463472261) (lf 16175145129) (lf 9463472261) (lf 9463472261)) (node (lf 864778000343957648) (lf 3547567) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 170428463505446) (lf 16913006656) (lf 170428463505446) (lf 170428463505446)) (lf 1794243)) (node (node (lf 11342520453) (lf 1080995317913796814) (lf 11342520453) (lf 11342520453)) (node (lf 127005875364007) (lf 3506559) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115557187765) (lf 131956831289446) (lf 106115557187765) (lf 106115557187765)) (lf 14430134419)) (node (node (lf 1237015) (lf 1859795) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 16912728094) (lf 12685025453) (lf 12685025453)) (lf 860289795624386718) (lf 14967038111)) (node (node (lf 120407194820755) (lf 139105067180253) (lf 120407194820755) (lf 120407194820755)) (node (lf 62126769446929) (lf 16644374568) (lf 62126769446929) (lf 62126769446929)) (lf 1026932878448541828) (lf 9076870068535266394278))) (node (node (node (lf 11074117765) (lf 1925347) (lf 11074117765) (lf 11074117765)) (node (lf 1859747) (lf 3375425) (lf 1859747) (lf 1859747)) (node (lf 105015642742935) (lf 2031811) (lf 105015642742935) (lf 105015642742935)) (lf 15906480325)) (node (node (lf 927828394321764486) (lf 13577312605488510795824) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 128104984289417) (lf 16912613392) (lf 128104984289417) (lf 128104984289417)) (node (lf 139101174472885) (lf 2064619) (lf 139101174472885) (lf 139101174472885)) (lf 999917328870719638)) (node (node (lf 100615582834835) (lf 16712130791) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906349229) (lf 1867939) (lf 15906349229) (lf 15906349229)) (lf 175926223028272) (lf 140752388325584)) (node (node (lf 981886983952629915) (lf 1153060609606779068) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 132504104607917) (lf 2031796) (lf 132504104607917) (lf 132504104607917)) (lf 14430036103) (lf 15638257893)))) (node (node (node (node (lf 1597573) (lf 16175145189) (lf 1597573) (lf 1597573)) (node (lf 1302681) (lf 141304224751857) (lf 1302681) (lf 1302681)) (node (lf 12550856883) (lf 131953610063926) (lf 12550856883) (lf 12550856883)) (lf 127557309087940)) (node (node (lf 11208417415) (lf 139104127590605) (lf 11208417415) (lf 11208417415)) (node (lf 125906229436549) (lf 3514795) (lf 125906229436549) (lf 125906229436549)) (node (lf 1107989974220062870) (lf 131955757547606) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 13893165199)) (node (node (lf 14161207443) (lf 2056439) (lf 14161207443) (lf 14161207443)) (node (lf 1044931881915957384) (lf 16912678936) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 4362592311) (lf 9224371956933029675162)) (node (node (lf 100615985488007) (lf 16577650871) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819226791) (lf 12080971816) (lf 12819226791) (lf 12819226791)) (lf 1614019) (lf 1062977070778040516))) (node (node (node (lf 1335443) (lf 15638241449) (lf 1335443) (lf 1335443)) (node (lf 1253521) (lf 17249050817) (lf 1253521) (lf 1253521)) (node (lf 99517749035156) (lf 126456722931776) (lf 99517749035156) (lf 99517749035156)) (lf 1679555)) (node (node (lf 10268778631) (lf 9298240007368015970476) (lf 10268778631) (lf 10268778631)) (node (lf 56628540153895) (lf 3359103) (lf 56628540153895) (lf 56628540153895)) (node (lf 16845889723) (lf 16107995248) (lf 16845889723) (lf 16845889723)) (lf 1974481)) (node (node (lf 702645114753925252) (lf 2056419) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1532077) (lf 15302115358) (lf 1532077) (lf 1532077)) (lf 106115691372719) (lf 6376054815)) (node (node (lf 6715326495144419672198) (lf 17181909224) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1450033) (lf 15302197288) (lf 1450033) (lf 1450033)) (lf 15369609413) (lf 1612349146718330918))) (node (node (node (lf 10000343173) (lf 16712016041) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 3383707) (lf 1351843) (lf 1351843)) (node (lf 170428463505430) (lf 14362894422) (lf 170428463505430) (lf 170428463505430)) (lf 1053962173398220994)) (node (node (lf 11342585993) (lf 1080995317913600174) (lf 11342585993) (lf 11342585993)) (node (lf 127005875298439) (lf 3539327) (lf 127005875298439) (lf 127005875298439)) (node (lf 139101174472891) (lf 16644882534) (lf 139101174472891) (lf 139101174472891)) (lf 6376054807)) (node (node (lf 30238650343447) (lf 1859763) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906250925) (lf 1474723) (lf 15906250925) (lf 15906250925)) (lf 1441187619047702576) (lf 1827037)) (node (node (lf 120409073901723) (lf 139104127525053) (lf 120409073901723) (lf 120409073901723)) (node (lf 106114751783081) (lf 16912810024) (lf 106114751783081) (lf 106114751783081)) (lf 1630279) (lf 9076843046387410583718))) (node (node (node (lf 11074183301) (lf 1941613) (lf 11074183301) (lf 11074183301)) (node (lf 99517413531813) (lf 3522881) (lf 99517413531813) (lf 99517413531813)) (node (lf 855784546461073558) (lf 2064579) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906611405)) (node (node (lf 10134659219) (lf 141303419363565) (lf 10134659219) (lf 10134659219)) (node (lf 792726454291169416) (lf 105563317338136) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 139101174472877) (lf 16644964464) (lf 139101174472877) (lf 139101174472877)) (lf 1108007568553951382)) (node (node (lf 100615582834823) (lf 16712130775) (lf 100615582834823) (lf 100615582834823)) (node (lf 8707709976289488437388) (lf 1925283) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12953575613) (lf 15504023779)) (node (node (lf 10537361557) (lf 1153060608667254972) (lf 10537361557) (lf 10537361557)) (node (lf 8855234388183685070992) (lf 2064564) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15503777927) (lf 16712016103)))))
set_option maxRecDepth 65536 in
private def p2689107 : Prog := (q (q (q (q (q (q (q (q (w 0x49a0adc14502b5 0x48a08fc11f049a 0xac415141278202 0xa6615882988547) (w 0x1e21a2c2330501 0xaba020c07f0082 0x92c0e1407f8562 0x74c0bc81bd837a)) (q (w 0xa5c15782828387 0xa241498314868f 0xd2610b826e862b 0xb9c17f834b8512) (w 0xd1c14e42e785fa 0x5f40de415782ae 0xac6158829c868f 0xa5c1a6c29d02b9))) (q (q (w 0xd3e1408297855e 0x3421a8c21104dd 0x51c0ae40fb81f6 0xd56130826c86a7) (w 0x97c1354357842e 0xd6e059812486b3 0x9b21aec26104d5 0x5f4009435f842e)) (q (w 0xd8e09e827c86c3 0x4a1b2c2330505 0x47a18ec2e3063a 0xac415743678162) (w 0xa0e14b8282855f 0x9f214bc16906c1 0x7441a342b183b2 0xda6110824286c3)))) (q (q (q (w 0xdae12582590249 0x4520e3c271038d 0x6741174115828e 0x4e40a080d086db) (w 0xdc6080810e86df 0x7ac06b824106d9 0x90605181e90192 0x4340a880d901a1)) (q (w 0x5460808127021e 0x592152c2a70549 0x42a153c0e701c2 0xa5414d436d8202) (w 0x4d609a80d0852b 0x7a206cc0d90219 0x51408c429b8452 0x4d609d81348233))) (q (q (w 0xdce0f5819d03d1 0x93413d81e50215 0x796137826b048e 0x9ec12980d30215) (w 0xa4413440d381ae 0xdd6149835881af 0x4921bbc0650639 0x9b21bcc0290056)) (q (w 0xacc142437b83fe 0x8cc0f782a9055a 0x73c1088311050b 0xb520a5c1f90296) (w 0x13a108c32b039e 0x24147827d039a 0x88413d43118002 0xdfe01281f686fb))))) (q (q (q (q (w 0x54a1c0c2570215 0x29c08741538252 0xe1607481208707 0x40409380e70249) (w 0x55e119815681cf 0x91c13980e701a1 0xe261328126870f 0x49e09380e702a5)) (q (w 0x43a0a9c17f0315 0xa940dc40d981b2 0x5240ab417f856a 0xa8414f4157839e) (w 0x39c0a88126853f 0xaa2093c101021a 0x4dc0684151855a 0x16c1854137827e))) (q (q (w 0x16c182413f85aa 0x86c11c42a185a2 0x8d610d82348473 0x5d20b6c16d03c1) (w 0x26405c417582ce 0x78610d82368173 0x8ba10dc2190459 0x25c05442198432)) (q (w 0x2ae04b80aa8153 0xd42116c26104d1 0x9741bd422f8522 0x34e0a080d2846f) (w 0x4a0c9c1930025 0x59c009416b82d6 0x5a60b4801282cf 0x4a0c7c18f0025)))) (q (q (q (w 0xc640094195832a 0xaa618f8012854b 0x4a156c31b0025 0xbe400942b5862e) (w 0x4600881968027 0x65a168c2d9032d 0x340cb4007800e 0x65e16f82d0801b)) (q (w 0xa920b6c09d02d9 0xb9415442a585ba 0xab617082ac8553 0x4a15ac2db0569) (w 0x834120401385ae 0x34008831c8483 0x632168c33b000e 0x63610381af02e2))) (q (q (w 0x9f216bc26503ed 0x5aa16cc21b01ba 0x9e216fc36b0166 0x7c08542d985b2) (w 0x67c06d821a85f3 0x93413d827d0216 0x36c054419f848e 0x94c085810d003e)) (q (w 0x70218bc27f04fa 0x1a41a3431984a2 0xc6e036837680d3 0x4f418fc1010219) (w 0xdae09e836c868f 0x4f4088825304f9 0xdee0bd81f286ef 0x5a2054c2250151)))))) (q (q (q (q (q (w 0x3415a42258022 0xc961928011000e 0x9ea08bc299022d 0x3e4068438b84e6) (w 0x5f411240f981fa 0x51c08b40fd82f2 0x5b610e816c822f 0x6e0c5801b030d)) (q (w 0x6f2086c2f90219 0x42a10ec17d00da 0x93413d810d0152 0x2c409040a9848e) (w 0x15e02b8118821b 0xac208cc28904d5 0x98408c422583ae 0xbe6011837e8563))) (q (q (w 0x9b21bfc28704d5 0x2a40cf438d8416 0xe3e0bb81f28153 0xe121c8c25d04d1) (w 0x5140ae40eb81d6 0xe161458358828b 0x5721c8c1ff0721 0xa4413740f181e2)) (q (w 0x6ec01481be8727 0xe5612f81188053 0x35a1cbc25f04d9 0x94401440d784be) (w 0x7540344029848e 0x6b40b7818880d3 0x70c1b0800c8733 0xe2e110838a86c3)))) (q (q (q (w 0xd82019c0330319 0xbc030817d0732 0x1860e881c6805f 0x62a0c6c28f06c5) (w 0x37410c41c78072 0x806100826c86c3 0x8e2136c1b3037d 0x9841c6423981ca)) (q (w 0x6c0ce81748733 0x40c0854187830e 0x3dc07d41038146 0x7240d9806081ef) (w 0x6ac0d6800c80c3 0x7400a80be81f7 0x76036835a802b 0xdea0d9c0a50535))) (q (q (w 0x99c00e435b83be 0x1440018052803b 0xbd401b82ba80a3 0x14e04f836a806f) (w 0xafa04fc19d04fd 0xa1c1a8419d838a 0xafe0e782ce850f 0x9e013802b0379)) (q (w 0x9601080250379 0xae16c822904f1 0xd6a167c25f06fd 0x1940df435183fa) (w 0x27a1adc1b504ce 0x64060409f8336 0x94c13c4019818e 0x66e0268382818f))))) (q (q (q (q (w 0xe32134c20b04d1 0x82c137437b84be 0x80612e820086ff 0x42a1c1c28904dd) (w 0xe0c19e424d849a 0xcf4105832c867b 0x7c027432d8676 0xc5a19dc34706d6)) (q (w 0x91218bc13d051e 0xe1a122c221040e 0x264068433d865a 0x48c092814d029e) (w 0xcb40684387865a 0x906196824081a3 0x4da09ac32d0269 0xcb41b74137865a))) (q (q (w 0x49e196812686df 0x32003c32d000d 0xcb4008400d865a 0x3e619680f88023) (w 0xba07ec32d01f9 0xcb407b402f865a 0x3ee19680fa81ef 0x26e04d8097021d)) (q (w 0xdba196c0a306d9 0x534068436d81ca 0x25c1b582e4871b 0x53e0a7838c85cb) (w 0x18e03380630639 0x17c02e82b10551 0x3641c3812680bb 0x244189405f8202)))) (q (q (q (w 0x36604382c480cf 0x40c1c0829b01a1 0x31406480e106de 0xb140518039041e) (w 0xb8c1a18331038a 0x84e10983928207 0xcca14dc29f0555 0xe41a482490482)) (q (w 0xe6081834b06be 0x7ac0f4816f06c1 0xd7c1178249049a 0xd2c16180a3042e) (w 0xb9c0818039038a 0x71416240398176 0x40e051824c8177 0xb4205cc0e10171))) (q (q (w 0xd92070c1c90396 0xe44182416f8292 0x93601f81248483 0x2a6145813d0151) (w 0x7aa145c0b70639 0xb4a0b8c171014e 0x6bc12241eb81b2 0x3e61c580f8848b)) (q (w 0xb62155c35d060d 0xd4216cc2790332 0x4040cd42e784c6 0x91614682448337) (w 0xba204dc09b024d 0x73c0b741278562 0xb0e1bf82c282df 0xba61c1820b05f5))))))) (q (q (q (q (q (q (w 0xb0e0e282890585 0xaac16580f302ad 0xac41448241010e 0xa8408b829c8483) (w 0xcd4079808702b2 0xafc1424159828e 0x564057832f010e 0x9741588241028e)) (q (w 0xdfc08c826f03f2 0xabc0ad41598512 0xbc417982c902de 0x4cc0ac8087024e) (w 0xa24143837f033e 0xb32093c11904ba 0xc0404380af0296 0xdfc054830f05d6))) (q (q (w 0x974144826f0562 0xba416181270232 0x93c0d941198696 0xdbc1c5837d01a2) (w 0x884103824301ca 0xcf2093c331048a 0x4041be810b014a 0x16c02c81ea8297)) (q (w 0x56e08c82fc82b3 0x90a0cfc08705a5 0x884122814b06da 0x5641848331040e) (w 0x464171828d035e 0x3620a5c15b00aa 0xa2a06cc119038a 0x17c092804b009a)))) (q (q (q (w 0xa0c119833704ca 0x52402d83090202 0xcfc07980d905a6 0x1540db815b0296) (w 0xbd40e282c505c6 0x49c0ad40558232 0x464171828d035e 0x49e0e7819e80bf)) (q (w 0x6e20a5c1170699 0x9940ef81fd071e 0x8cc14e83370546 0x524141815d0462) (w 0x5640a5830882b3 0x46406c82d30292 0xcfc0798331024e 0x714162805500be))) (q (q (w 0xb14033811905ea 0xe601c8119038a 0x2aa02ac22b000d 0x66060801901b6) (w 0x55202fc0e301a1 0x2a2033c0cb019e 0x2a609e826b03ca 0x772055c13d0205)) (q (w 0x57c08640cb8356 0x33e12c824b026e 0x7da02dc05b022d 0xd0206cc17b0406) (w 0x20403c40e38522 0x9f404180450256 0xb640b8831c808b 0x50c0d780690302))))) (q (q (q (q (w 0x6f4124827d0056 0x11403a807704da 0x214138819100c2 0x7240ee81af0116) (w 0x8f2015c0390652 0x3d40a3815d0536 0xae419183030466 0x97c130830d064e)) (q (w 0xe440d782d904d2 0x72413c821f0352 0x774015803904e2 0xae0e480890116) (w 0x9f4095804100e5 0x18402281bd0306 0x7240ee802b04e2 0x6bc1bf82d88083))) (q (q (w 0x2541b182fc808b 0xca4030827d0102 0x77413881b1008a 0xae01c802b0392) (w 0x9c402280410651 0x724015803903ba 0x106147802b83a2 0xca2022c0cf04f9)) (q (w 0xac419440618072 0x10601c804100d3 0x592039c03905b5 0xc4415a407581ee) (w 0x47c1238267007e 0x3e407f82a70242 0xa3c052814f02ca 0xdac00f8101027a)))) (q (q (q (w 0x7e1728093068e 0x32a03bc1790375 0x1941c3407983a6 0x99c08080530676) (w 0x1240a6807c80a7 0x4240da80650246 0x15413f404984ce 0x6fc0e081d702d2)) (q (w 0xa3c13380410386 0x72c0e1800680ab 0x15412882df008a 0x74091838702be) (w 0x234045804904ce 0x4da00ec041051e 0x6fa022c15f06ce 0x94c12c8045044a))) (q (q (w 0x1d200ec267003a 0x3da022c1070236 0x5b202ac1650262 0x1960dd825b03e2) (w 0x2fc032803502d5 0x47411480db0182 0x89402a814f02c2 0x23403d826704f6)) (q (w 0x11403680410116 0x5406f4035851e 0x9d40dd81690142 0x6ea00ac25103ae) (w 0x2fc16881d3030a 0x8a411580db0032 0x53c08e801504fe 0x94413980f702ca)))))) (q (q (q (q (q (w 0xe541338041006a 0x234024806d051e 0x5600e80410116 0x1c0d381a501d9) (w 0x72c0eb81bb02d2 0x6840cc80068033 0x8d201ac1bb03ba 0x1c076822301b2)) (q (w 0xd601a81d3007a 0xd40c9818f05a1 0x640638019072a 0x33c058812104ae) (w 0x540af8163026e 0x144024801d00da 0x234045809300a6 0xb8c1338041051e))) (q (q (w 0x5601c8069072a 0x1da00cc03900d1 0xcec17e401d83a6 0x73407081d306b6) (w 0xc5a01ac019070a 0xe401a82fd003e 0x5600c8385002a 0x8741ad801b02d5)) (q (w 0x99c0d58179003a 0x24400a401983a6 0x7e01c8324802b 0x6ec0e081d500dd) (w 0x540c982d104be 0xa3c01580fd0122 0x9ec09e82fc806b 0x62c0ba81e3007b)))) (q (q (q (w 0xa4012825f0312 0x3ec00681d3003a 0xa3c01580fd006a 0x70c045806e8053) (w 0xf201ac00b032e 0x62c0ba81e30416 0x340e980250312 0xa4128816b01f6)) (q (w 0x24400a803501fa 0xbf2012c28f0056 0x62404f813d072a 0x5f414781ad0042) (w 0xa3c1ac82fc8053 0xf61238318806b 0x5f401e818d0069 0x4a014c0290396))) (q (q (w 0xa40c7809706ee 0x940e5808d009e 0x1c009c091051e 0x96147802b0022) (w 0x1ca000c00100dd 0xdec1524029872a 0x27404b83728057 0x25c06681e90432)) (q (w 0xb7411d820b013a 0x2c002831d0052 0xac18e4029801e 0x7cc07481e08057) (w 0x7c154403583ee 0x63c0c981950056 0x744136401f8052 0xf611b83388057))))) (q (q (q (q (w 0xbfa020c0af0229 0x5440f7404585d2 0xbf2024c2810566 0x3a40fb404f808a) (w 0x98c0bd81df03fa 0x17a028c23503c2 0x42a029c12901aa 0x77c05281e901ba)) (q (w 0xc7a02ac1fd0202 0x11c1c4405f8252 0xe22021c04300be 0x4b4097831f007e) (w 0x77c132804304b6 0x154068403f8202 0x10e01f800f016a 0x99402181010499))) (q (q (w 0x7a406e8110808f 0x3ac0684055814a 0x10c0fa804700aa 0x77c132800f007e) (w 0x5c40b4403f8202 0x7d40f98099016e 0x10e01f81df04ca 0x99405b837905ad)) (q (w 0xc72023c10103be 0xd40f3823f045a 0x11c0b4819302ce 0x10c01f81df04ca) (w 0xb8a01ac1df02e2 0xb840f4823f045a 0x10c01a80970052 0x7c156402983be)))) (q (q (q (w 0x29c0b981ec803f 0xfe05d8328806b 0x10e05281410221 0xa2023c1cf0505) (w 0xe4160402983fa 0x17e12f835e80ab 0x35a032c14f0241 0x5240234069840a)) (q (w 0x1b60e282c6808f 0xb1c02c83550615 0xbdc10b832b010e 0x1641ab813e80b3) (w 0x5fa02cc32b05ee 0x8440e3816f02ee 0x85c04381db05aa 0x16418a81c5058e))) (q (q (w 0x80419c82130682 0xbdc1a4832b05ee 0xd4a02cc2f700be 0xdfc199405f81ea) (w 0xa64020803c80df 0xc540a480f1053a 0xcca01ec05900de 0xf4185805d0336)) (q (w 0x21c04782d5057a 0x11c195403d808a 0xce416a80270466 0xaa405b808703b2) (w 0x26c092804b009a 0x3cc14982610202 0x164037831501c6 0xe5a013c045007a)))))))) (q (q (q (q (q (q (w 0x104195833903fe 0xb5414e829900b6 0x38c079808702ba 0x9c185814700b2) (w 0x122013c06f062a 0x51c057823303f6 0xcac013806c807b 0x9c1bd8332804f)) (q (w 0xda2020c343004f 0x4d40274045851a 0x12609e804e808f 0x47a026c1c5064d) (w 0x54a010c0230042 0xe0c013402385f2 0x4140274059842e 0x176087804e80b7))) (q (q (w 0x13a036c13b009d 0x404027404b8096 0x1ce09c804e80df 0x13a03ac0a3009d) (w 0xdbc027407781a6 0x1f6073804e80f7 0x13a040c371009d 0xc5c02740838336)) (q (w 0x21e196804e810b 0x13a046c0ab009d 0xd4027408f8152 0x10e021804e806b) (w 0x102014c029009d 0x144173404f8072 0xdfc144832a812b 0x9a204bc3290642)))) (q (q (q (w 0xbd204cc25f0512 0xbbc02782ed06f6 0xe601c80968137 0xe404883750589) (w 0x9440eb81ba813b 0x27e13d827f048e 0x21402c82270661 0x592042c1cb044e)) (q (w 0x85405e821b00ce 0x5d400481890076 0x9dc04580930026 0x5e40c3828f00f2) (w 0x2033c0250356 0x78c0c540018006 0x74046803b0312 0x4c0338009036a))) (q (q (w 0x70c049808b0002 0x21401281790356 0x604e80710226 0xa3c0bc8049013d) (w 0x12413f40038002 0x400180250396 0x1640474001851e 0x6000828f00c2)) (q (w 0x26a001c07f0689 0x32404d4009810e 0x9603a809a8027 0xee025805b00b9) (w 0x26a016c02d0135 0x81c0224049818a 0xb3c18e4045835e 0xaa400f804f056a))))) (q (q (q (q (w 0x192007c00f003f 0x83404d405980de 0x186104809a80bb 0x26a032c20f0135) (w 0x2c404d40318062 0x1c6059809a80cf 0x26a03ac0c10135 0x30c04d4079817e)) (q (w 0x34003801e80ff 0x55c16940078022 0x47c03c806301de 0x7a006c0710042) (w 0x1440d180230036 0x98c17381fd03be 0x1741cb401182f6 0x8e077807e8037))) (q (q (w 0x122028c05d06a9 0x202009c0130172 0x14c03a4063804a 0x19c02c407f8242) (w 0x3a023c06d008e 0x7a002c0050016 0x8a005c033005e 0x14c03c400f815a)) (q (w 0xe540134023823a 0xce04482ba804f 0x5600080150611 0x1e0e1802b000d) (w 0x1ea015c00501a1 0x1400c4059800a 0x14e00280528033 0x8a036c005052d)))) (q (q (q (w 0x140234023800a 0x16002807e808f 0xc4a03dc1c50651 0x1a00ac343002a) (w 0x8e2003c06b04ce 0x6d400e40198032 0x4613180950022 0x8200ec0730715)) (q (w 0x1c403a804900a6 0x7c01880128043 0x9401d8065005e 0x12c021802a8027) (w 0x2c00e80e500b6 0x25c1468245008a 0xb12005c041009e 0x104005805500d2))) (q (q (w 0xc9c1ca833e8017 0x2e02780410016 0x91403b80e50055 0xd0c146801d008a) (w 0x8bc03d401d80d2 0xcfa00ec00b003a 0x74026801d06f6 0xdec162400b8016)) (q (w 0x2c11d80110026 0xc4c02f80328027 0x51c1a2401d8002 0xae1a180010626) (w 0x51402b8037001d 0xadc14f829500be 0xd0c00083130056 0x74001829c801f)))))) (q (q (q (q (w 0xc4c0a3800f05a6 0x19419b83430002 0x4c00d80250016 0xe005823b0022) (w 0xf419b80990671 0xc4a001c0030016 0xc02080010132 0x6005823b0022)) (q (w 0x4001c0390081 0x41bd83088003 0x19c00240018006 0xcfc1a1806100b2) (w 0x4004802500de 0xc000826700a2 0x20c01d801e800b 0x8a005c001004a))) (q (q (w 0x1f4090831b002e 0x1bc1a1805900ce 0x99c0318009004a 0x1e2007c01b0002) (w 0xb4038800d00a6 0x4cc01280830016 0xa419b80050012 0x1600783290002)) (q (w 0x14162800f00f5 0xfa002c00100a2 0x3c00283130122 0xc34005819c801b) (w 0x98402e80470042 0x24002800f001a 0x62002c001004a 0xa40228245040e)))) (q (q (w 0xd403640098002 0x6f41ad822704aa 0x1ac1338007037e 0xd0a003c1d50002) (w 0xd3a004c33f0012 0x2e11980f30292 0xd0c005800705a5 0x240008029066e)) (w 0x54001837b000a 0x619880010732 0x13c0008027012d 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u85 := Z1043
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
  have u69 := Z3894
  have good : Claims4 f s2689107 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z700 80),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u121 Z1265 121),Z4050,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u100 Z1850 100)⟩,⟨⟨(R u65 Z116 65),Z2790,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z921,Z3620,Z921,Z921⟩,⟨(R Z1389 u92 92),(R Z4125 u50 50),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u101 Z1985 101)⟩,⟨⟨(R u65 Z437 65),Z2900,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1037 u92 92),Z3930,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1544,(R Z4163 u62 62),Z1544,Z1544⟩,(R Z2220 u108 108)⟩,⟨⟨Z547,(R u121 Z3029 121),Z547,Z547⟩,⟨(R u85 Z1156 85),Z4010,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u80 Z1640 80),Z2537⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2686,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 (R u80 Z812 80) 112),(R u112 Z3302 112),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨(R u121 Z1277 121),(R Z4062 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R u100 Z1866 100) u108 108)⟩,⟨⟨(R u65 Z129 65),Z2797,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z932,Z3787,Z932,Z932⟩,⟨(R u85 Z1475 85),(R Z4130 u60 60),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2011⟩,⟨⟨Z455,(R u121 Z2936 121),Z455,Z455⟩,⟨(R Z1041 u92 92),Z3963,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u63 Z1563 63),(R u112 Z2358 112)⟩,⟨⟨Z556,(R (R Z3100 u92 92) u122 122),Z556,Z556⟩,⟨(R u85 Z1168 85),Z4018,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u100 Z2690 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u112 (R u80 Z822 80) 112),(R u112 Z3307 112),(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨(R Z1339 u122 122),Z4075,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u101 Z1891 101)⟩,⟨⟨Z181,Z2806,Z181,Z181⟩,⟨Z967,Z3881,Z967,Z967⟩,⟨Z1496,(R (R Z4145 u50 50) u60 60),Z1496,Z1496⟩,(R u112 (R u100 Z2055 100) 112)⟩,⟨⟨(R Z508 u106 106),(R u121 Z2940 121),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3974,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1591,(R u112 Z2409 112)⟩,⟨⟨Z565,(R u121 Z3137 121),Z565,Z565⟩,⟨Z1199,Z4027,Z1199,Z1199⟩,(R u100 Z1754 100),Z2623⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 (R u85 Z2736 85) 101),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3572,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z4088 u50 50),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,(R u101 Z1934 101)⟩,⟨⟨(R u100 Z187 100),(R Z2858 u127 127),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z988,Z3908,Z988,Z988⟩,⟨Z1533,(R Z4152 u62 62),Z1533,Z1533⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨Z522,(R u121 Z2944 121),Z522,Z522⟩,⟨(R u85 Z1107 85),Z3992,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R (R Z1628 u28 28) u64 64),(R u112 (R u80 Z2471 80) 112)⟩,⟨⟨(R Z665 u69 69),(R Z3205 u122 122),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1217,(R Z4037 u26 26),Z1217,Z1217⟩,(R u100 Z1796 100),Z2647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u100 Z2683 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z751 80),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u121 Z1268 121),Z4055,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u100 Z1851 100)⟩,⟨⟨(R u65 Z117 65),Z2793,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z924,Z3716,Z924,Z924⟩,⟨(R Z1390 u92 92),Z4126,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u101 Z1987 101)⟩,⟨⟨(R u65 Z441 65),Z2906,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1038,(R Z3932 u50 50),Z1038,Z1038⟩,⟨Z1547,(R (R Z4165 u60 60) u62 62),Z1547,Z1547⟩,(R Z2221 u108 108)⟩,⟨⟨Z550,(R u121 Z3039 121),Z550,Z550⟩,⟨(R u85 Z1157 85),(R Z4012 u60 60),(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u80 Z1646 80),Z2579⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u100 Z2687 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u112 (R u80 Z813 80) 112),Z3303,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z4063 u62 62),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,(R (R u100 Z1869 100) u108 108)⟩,⟨⟨(R u65 Z130 65),Z2799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z934,Z3832,Z934,Z934⟩,⟨(R u85 Z1481 85),(R Z4131 u62 62),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u112 (R u100 Z2042 100) 112)⟩,⟨⟨Z488,(R u121 Z2937 121),Z488,Z488⟩,⟨(R u85 Z1060 85),Z3965,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u63 Z1572 63),(R u112 Z2369 112)⟩,⟨⟨Z557,(R (R (R Z3101 u92 92) u108 108) u122 122),Z557,Z557⟩,⟨(R u85 Z1170 85),Z4019,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2691,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u112 (R u80 Z823 80) 112),(R u112 Z3309 112),(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨Z1341,(R Z4076 u60 60),Z1341,Z1341⟩,(R u101 Z1894 101)⟩,⟨⟨(R u100 Z182 100),(R u63 Z2811 63),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z970,Z3883,Z970,Z970⟩,⟨Z1500,(R (R Z4146 u50 50) u62 62),Z1500,Z1500⟩,(R u121 Z2102 121)⟩,⟨⟨(R Z511 u106 106),(R u121 Z2941 121),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u85 Z1103 85),(R Z3978 u60 60),(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R Z1603 u127 127),(R u112 Z2413 112)⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R u121 Z3138 121),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1200,Z4030,Z1200,Z1200⟩,Z1757,Z2641⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 (R u85 Z2742 85) 101),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z3579,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1379,Z4096,Z1379,Z1379⟩,(R u101 Z1936 101)⟩,⟨⟨Z188,Z2859,Z188,Z188⟩,⟨Z989,(R Z3915 u60 60),Z989,Z989⟩,⟨Z1537,(R Z4157 u60 60),Z1537,Z1537⟩,(R Z2217 u108 108)⟩,⟨⟨Z531,(R (R u121 Z2945 121) u122 122),Z531,Z531⟩,⟨(R u85 Z1109 85),Z3998,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u112 (R u80 Z2481 80) 112)⟩,⟨⟨(R Z666 u69 69),(R Z3206 u122 122),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1219,(R (R Z4042 u26 26) u50 50),Z1219,Z1219⟩,(R u100 Z1799 100),Z2654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u112 (R u80 Z807 80) 112),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,⟨(R u121 Z1271 121),Z4058,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u100 Z1854 100)⟩,⟨⟨(R u65 Z118 65),Z2794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,Z3722,Z927,Z927⟩,⟨(R Z1391 u92 92),Z4128,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u101 Z1996 101)⟩,⟨⟨(R u65 Z443 65),Z2911,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1039 u92 92),(R Z3937 u60 60),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1559,(R u44 (R u42 Z2227 42) 44)⟩,⟨⟨Z554,(R u121 Z3040 121),Z554,Z554⟩,⟨(R u85 Z1159 85),(R Z4014 u62 62),(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R Z1654 u92 92),Z2580⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u112 (R u80 Z819 80) 112),(R u112 Z3304 112),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R (R Z1337 u92 92) u122 122),Z4069,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,(R (R u100 Z1870 100) u108 108)⟩,⟨⟨Z175,Z2802,Z175,Z175⟩,⟨Z936,Z3861,Z936,Z936⟩,⟨(R u85 Z1482 85),(R Z4143 u50 50),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u112 (R u100 Z2048 100) 112)⟩,⟨⟨Z499,(R u121 Z2938 121),Z499,Z499⟩,⟨(R u85 Z1061 85),Z3966,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1580,(R u112 Z2371 112)⟩,⟨⟨Z558,(R (R (R Z3102 u92 92) u108 108) u122 122),Z558,Z558⟩,⟨Z1180,Z4024,Z1180,Z1180⟩,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u100 Z2692 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u80 Z824 80),Z3339,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z4077 u62 62),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,(R u101 Z1898 101)⟩,⟨⟨(R u100 Z183 100),(R Z2853 u127 127),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z980,Z3885,Z980,Z980⟩,⟨Z1527,Z4150,Z1527,Z1527⟩,(R u121 Z2106 121)⟩,⟨⟨Z512,(R u121 Z2942 121),Z512,Z512⟩,⟨(R u85 Z1104 85),(R Z3979 u62 62),(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R Z1605 u127 127),(R u112 Z2415 112)⟩,⟨⟨Z657,Z3192,Z657,Z657⟩,⟨Z1202,(R Z4031 u60 60),Z1202,Z1202⟩,(R Z1763 u106 106),Z2642⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 (R u85 Z2745 85) 101),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z3614,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1384,(R Z4098 u60 60),Z1384,Z1384⟩,(R u101 Z1937 101)⟩,⟨⟨(R Z348 u69 69),(R Z2883 u64 64),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1034,(R Z3916 u62 62),Z1034,Z1034⟩,⟨Z1539,(R Z4159 u62 62),Z1539,Z1539⟩,(R Z2218 u108 108)⟩,⟨⟨Z541,(R u121 Z3027 121),Z541,Z541⟩,⟨(R u85 Z1111 85),(R Z4002 u50 50),(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R Z668 u69 69),(R Z3207 u122 122),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1223,(R (R Z4047 u26 26) u60 60),Z1223,Z1223⟩,(R u100 Z1800 100),(R u100 Z2676 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u100 Z2685 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u112 (R u80 Z810 80) 112),Z3301,(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨(R u121 Z1274 121),Z4061,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R u100 Z1865 100) u108 108)⟩,⟨⟨(R u65 Z128 65),Z2796,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z929,Z3763,Z929,Z929⟩,⟨(R Z1392 u92 92),Z4129,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u101 Z1997 101)⟩,⟨⟨(R u65 Z447 65),(R u121 Z2935 121),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1040 u92 92),(R Z3938 u62 62),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u63 Z1560 63),Z2325⟩,⟨⟨Z555,(R u121 Z3041 121),Z555,Z555⟩,⟨(R u85 Z1166 85),(R Z4017 u26 26),(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u100 Z2689 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u112 (R u80 Z821 80) 112),(R u112 Z3306 112),(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,⟨(R (R Z1338 u92 92) u122 122),Z4072,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u101 Z1890 101)⟩,⟨⟨(R u100 Z176 100),Z2803,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z945,Z3880,Z945,Z945⟩,⟨(R u85 Z1488 85),(R Z4144 u50 50),(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u112 (R u100 Z2054 100) 112)⟩,⟨⟨(R Z507 u106 106),(R u121 Z2939 121),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u85 Z1062 85),(R Z3973 u50 50),(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1584,(R u63 Z2401 63)⟩,⟨⟨Z559,(R (R (R Z3104 u92 92) u108 108) u122 122),Z559,Z559⟩,⟨Z1182,(R Z4026 u50 50),Z1182,Z1182⟩,(R u100 Z1750 100),(R (R Z2616 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u100 Z2693 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z3341,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z4084,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R u101 (R Z1904 u69 69) 101)⟩,⟨⟨(R u100 Z186 100),(R Z2856 u127 127),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z982,Z3886,Z982,Z982⟩,⟨Z1530,(R Z4151 u60 60),Z1530,Z1530⟩,(R u44 Z2177 44)⟩,⟨⟨Z518,(R u121 Z2943 121),Z518,Z518⟩,⟨(R u85 Z1106 85),(R Z3984 u26 26),(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R (R Z1627 u16 16) u28 28),(R u112 (R u80 Z2465 80) 112)⟩,⟨⟨Z660,Z3204,Z660,Z660⟩,⟨Z1213,(R Z4032 u62 62),Z1213,Z1213⟩,Z1765,Z2644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2753,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z920,Z3619,Z920,Z920⟩,⟨(R Z1388 u92 92),(R Z4100 u62 62),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u101 Z1939 101)⟩,⟨⟨(R u65 Z434 65),Z2887,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1036 u92 92),Z3925,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1541,(R Z4162 u60 60),Z1541,Z1541⟩,(R Z2219 u108 108)⟩,⟨⟨Z546,(R u121 Z3028 121),Z546,Z546⟩,⟨Z1128,Z4008,Z1128,Z1128⟩,(R u80 Z1635 80),(R u121 Z2516 121)⟩,⟨⟨(R u80 Z698 80),(R Z3210 u122 122),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1231,(R (R Z4048 u26 26) u62 62),Z1231,Z1231⟩,(R u100 Z1801 100),(R u100 Z2681 100)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2689107 ok2689107)
