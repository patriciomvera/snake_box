import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2695455 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105563585773596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331913224) (lf 7449731143) (lf 1080995317913796814)) (node (node (lf 9887797121270329483268) (lf 117659019165736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030833297) (lf 991319) (lf 8389615675)) (node (node (lf 118208171532423) (lf 16644595832) (lf 118208171532423) (lf 118208171532423)) (lf 68723839311901) (lf 1843297) (lf 3375401)) (node (lf 88521357631633) (lf 56629748359175) (lf 66528037642281) (lf 3391845))) (node (node (node (lf 4630683653) (lf 100066161770526) (lf 4630683653) (lf 4630683653)) (lf 3288703013) (lf 62127843385361) (lf 9445818464107209818288)) (node (node (lf 44532435656717) (lf 125356405981236) (lf 44532435656717) (lf 44532435656717)) (lf 6863008549520194945170) (lf 9224371956933029675162) (lf 141304224653501)) (node (node (lf 87421711769747) (lf 15772336214) (lf 87421711769747) (lf 87421711769747)) (lf 139100905906333) (lf 9445746397716005126304) (lf 3424565)) (node (lf 123708011454609) (lf 4899528773) (lf 128108474212521) (lf 3408241))) (node (node (node (lf 2617434119) (lf 12080021539) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 132506252353681) (lf 2023651)) (node (node (lf 14161240211) (lf 15772074038) (lf 14161240211) (lf 14161240211)) (lf 1499317) (lf 139103322218715) (lf 141303956119745)) (node (node (lf 88521223397525) (lf 15435915366) (lf 88521223397525) (lf 88521223397525)) (lf 1581121) (lf 8707908163813707907236) (lf 3522881)) (node (lf 55528894341157) (lf 1695949) (lf 1941613) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 15302156388) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446959) (lf 1531274456344330260) (lf 1135043461982748852)) (node (node (lf 47832447049751) (lf 13422362691) (lf 47832447049751) (lf 47832447049751)) (lf 499771) (lf 6376087583) (lf 3547567)) (node (lf 8191075032088930599054) (lf 1614019) (lf 1908841) (lf 3490133)) (node (lf 88858040197222780681601030) (lf 7315628109) (lf 139104127590605) (lf 98965710602256)))) (node (node (node (node (lf 1597573) (lf 117658213859356) (lf 1597573) (lf 1597573)) (lf 15637749927) (lf 14027448463) (lf 62129856946225)) (node (node (lf 112710479093893) (lf 11275165736) (lf 112710479093893) (lf 112710479093893)) (lf 8855234388183685070992) (lf 991329) (lf 16980598971)) (node (node (lf 10805764233) (lf 123158724870216) (lf 10805764233) (lf 10805764233)) (lf 68723570745373) (lf 12986944728738600452128) (lf 3522857)) (node (lf 12953329823) (lf 118211393167559) (lf 136904835916005) (lf 3539301))) (node (node (node (lf 13221568645) (lf 109961766567966) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 132505178595529) (lf 1007699)) (node (node (lf 7674566190327676371080) (lf 131953475846196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387141674136125476) (lf 8389369947) (lf 9445872513899808129212)) (node (node (lf 120407060603027) (lf 125359358771296) (lf 120407060603027) (lf 120407060603027)) (lf 4362526751) (lf 6913040483) (lf 3359031)) (node (lf 417827) (lf 128107132035271) (lf 9150666052579048063144) (lf 3539313))) (node (node (node (lf 10134560903) (lf 12885426211) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 712787) (lf 2056403)) (node (node (lf 3556941843) (lf 12885450816) (lf 3556941843) (lf 3556941843)) (lf 1499305) (lf 123709890863261) (lf 1157561459784024256)) (node (node (lf 121506572230805) (lf 138553901154406) (lf 121506572230805) (lf 121506572230805)) (lf 12953559217) (lf 1892455) (lf 3293511)) (node (lf 125906229502117) (lf 1695939) (lf 68727060930637) (lf 3441021))) (node (node (node (lf 13490004103) (lf 1335403) (lf 13490004103) (lf 13490004103)) (lf 62126769446957) (lf 5839052823) (lf 16577781975)) (node (node (lf 12282159251) (lf 15033172035) (lf 12282159251) (lf 12282159251)) (lf 16845856923) (lf 105784551419033653416149022) (lf 3293453)) (node (lf 1318945) (lf 1613893) (lf 66528037642343) (lf 3473751)) (node (lf 127005875364007) (lf 15906513101) (lf 9298226494919463764140) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 10469859356) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 16040845519) (lf 13577312605488242360368)) (node (node (lf 87420906365063) (lf 138549740404776) (lf 87420906365063) (lf 87420906365063)) (lf 3691421747) (lf 6376104027) (lf 1711436586065690716)) (node (node (lf 1319061) (lf 15772221512) (lf 1319061) (lf 1319061)) (lf 139101174472891) (lf 141302345490593) (lf 3260715)) (node (lf 123708011454623) (lf 127007083520135) (lf 132506789404873) (lf 3457383))) (node (node (node (lf 11074183301) (lf 126454441230366) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 132505178579145) (lf 679987)) (node (node (lf 7674638256168252833928) (lf 12214362166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136010772) (lf 8389402717) (lf 210014909087838)) (node (node (lf 981886983952629915) (lf 131956428636256) (lf 981886983952629915) (lf 981886983952629915)) (lf 3959873567) (lf 1876069) (lf 3178813)) (node (lf 1466531) (lf 936859236700815496) (lf 893035) (lf 3252619))) (node (node (node (lf 13355835527) (lf 1597603) (lf 13355835527) (lf 13355835527)) (lf 11879702695) (lf 14430134419) (lf 1728691)) (node (node (lf 12147925139) (lf 123158187999296) (lf 12147925139) (lf 12147925139)) (lf 1482921) (lf 1008927827197264028) (lf 3252619)) (node (node (lf 8117414157133615939732) (lf 16913358972) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 17248559281) (lf 13208364209916567142438) (lf 3162443)) (node (lf 8412526037914533249156) (lf 1925339) (lf 110016382146554406048989228) (lf 3359103))) (node (node (node (lf 13490004101) (lf 16644333688) (lf 13490004101) (lf 13490004101)) (lf 62126769446929) (lf 1108007568553951430) (lf 25233924200)) (node (node (lf 14429708439) (lf 15435874371) (lf 14429708439) (lf 14429708439)) (lf 68723839311931) (lf 123710025162911) (lf 3440925)) (node (lf 35736342749201) (lf 125907840344261) (lf 66527500754985) (lf 3375457)) (node (lf 8486322024707362447522) (lf 15906611405) (lf 62129856897071) (lf 136349106503696)))) (node (node (node (node (lf 1409359877) (lf 138548935098396) (lf 1409359877) (lf 1409359877)) (lf 1925295) (lf 62127843434569) (lf 141303419314353)) (node (node (lf 113810124955783) (lf 13087703092) (lf 113810124955783) (lf 113810124955783)) (lf 12148170899) (lf 14832853147) (lf 1711436585126035516)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 106115557073053) (lf 141302345375905) (lf 3178801)) (node (lf 123705863938193) (lf 7896134315035445444742) (lf 128108608430249) (lf 3309933))) (node (node (node (lf 1105927) (lf 136350046027806) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 132505178579089) (lf 2007267)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 8389369933) (lf 141304224686305)) (node (node (lf 51129505521685) (lf 15772450916) (lf 51129505521685) (lf 51129505521685)) (lf 450607) (lf 13134550210374361710628) (lf 3408193)) (node (lf 55528357437477) (lf 647245) (lf 1941739) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 14362632278) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 761925) (lf 16712114357)) (node (node (lf 12147925125) (lf 15772155968) (lf 12147925125) (lf 12147925125)) (lf 2040001) (lf 6510338135) (lf 3350935)) (node (lf 88521357615255) (lf 565315) (lf 8781695141208057757862) (lf 3342667)) (node (lf 30239321546759) (lf 7315529805) (lf 132507057823949) (lf 3473791))) (node (node (node (lf 13490266249) (lf 105564391079976) (lf 13490266249) (lf 13490266249)) (lf 132504104607919) (lf 1108007568553853078) (lf 1153058410315284712)) (node (node (lf 100615985488019) (lf 1925315) (lf 100615985488019) (lf 100615985488019)) (lf 35738221977645) (lf 1008928926708973726) (lf 3309861)) (node (lf 53330676293661) (lf 918844288368394372) (lf 66527500738633) (lf 3228003)) (node (lf 22542605918217) (lf 1695823) (lf 7449927727) (lf 10940022812))))) (node (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (lf 11879653543) (lf 14027448519) (lf 1080995317913600174)) (node (node (lf 86321394720901) (lf 123156577386536) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607889) (lf 8120967255) (lf 1007707)) (node (node (lf 118209782210711) (lf 16912449603) (lf 118209782210711) (lf 118209782210711)) (lf 33538661785629) (lf 53332690051153) (lf 3408169)) (node (lf 106113677910173) (lf 56630687948871) (lf 62129453998121) (lf 3424613))) (node (node (node (lf 9463472261) (lf 105563719991326) (lf 9463472261) (lf 9463472261)) (lf 4094042157) (lf 62128917192721) (lf 9445818464106941382832)) (node (node (lf 26940249612297) (lf 126455917625396) (lf 26940249612297) (lf 26940249612297)) (lf 1482805) (lf 1810525) (lf 9445872513900345131228)) (node (node (lf 102815008792731) (lf 131955757547606) (lf 102815008792731) (lf 102815008792731)) (lf 7084401006900703232156) (lf 1153045214564843680) (lf 3473717)) (node (lf 1335331) (lf 99135754491495030974873608) (lf 136905372803273) (lf 3441009))) (node (node (node (lf 4764917767) (lf 12080930868) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 8855378520966094717072) (lf 2023635)) (node (node (lf 7748434236364146507923) (lf 131953610063926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711606453) (lf 123709890977949) (lf 141303419248833)) (node (node (lf 103914654638235) (lf 15772467302) (lf 103914654638235) (lf 103914654638235)) (lf 4362575921) (lf 9003056068993060733092) (lf 3547567)) (node (lf 55528894275589) (lf 1679555) (lf 68727060930661) (lf 3375485))) (node (node (node (lf 9740205138888510980100) (lf 15435874339) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 35737416605737) (lf 1761367) (lf 16712130791)) (node (node (lf 47832446984199) (lf 13423370312) (lf 47832446984199) (lf 47832446984199)) (lf 483355) (lf 6376054863) (lf 3383707)) (node (lf 999887088878043286) (lf 1630403) (lf 62129454243941) (lf 3539285)) (node (lf 88859811120685952352403462) (lf 7315496973) (lf 139104127590573) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 14966972615) (lf 13577312605488510992464)) (node (node (lf 112711552966797) (lf 15771959336) (lf 112711552966797) (lf 112711552966797)) (lf 8855301943827497287824) (lf 991305) (lf 1135045110511911098)) (node (node (lf 1319063) (lf 125357748158536) (lf 1319063) (lf 1319063)) (lf 95507501207548606221221916) (lf 123710025212113) (lf 3162411)) (node (lf 15100813471) (lf 127007486189767) (lf 128108608659657) (lf 3359079))) (node (node (node (lf 10000375941) (lf 117658348077086) (lf 10000375941) (lf 10000375941)) (lf 7315365933) (lf 132506252353743) (lf 1007667)) (node (node (lf 7674638247921714299016) (lf 136351522422836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136125460) (lf 6241869853) (lf 9335178535360133824700)) (node (node (lf 120407194820755) (lf 126458870415456) (lf 120407194820755) (lf 120407194820755)) (lf 532535) (lf 106993846205060452603936802) (lf 3408183)) (node (lf 811043) (lf 114912455614601) (lf 8855486620552901755048) (lf 3359091))) (node (node (node (lf 11208302727) (lf 12886237248) (lf 11208302727) (lf 11208302727)) (lf 401455) (lf 745555) (lf 2056371)) (node (node (lf 3557007381) (lf 13087801408) (lf 3557007381) (lf 3557007381)) (lf 2039991) (lf 139103322218653) (lf 3162371)) (node (node (lf 103914386186381) (lf 16108052592) (lf 103914386186381) (lf 103914386186381)) (lf 17248559293) (lf 13208364209916567371846) (lf 3375433)) (node (lf 125905692565637) (lf 1794255) (lf 68727060930605) (lf 3473789))) (node (node (node (lf 9731907717) (lf 1925283) (lf 9731907717) (lf 9731907717)) (lf 35737416572945) (lf 12617996332616565440534) (lf 16577781943)) (node (node (lf 14429642899) (lf 15033983072) (lf 14429642899) (lf 14429642899)) (lf 1126003273486450842) (lf 123710025195735) (lf 3277079)) (node (lf 18144022470673) (lf 6778593349) (lf 62129454243913) (lf 3391835)) (node (lf 127005338427527) (lf 14832738501) (lf 1957999) (lf 123154966773776)))) (node (node (node (node (lf 1597587) (lf 15771861020) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 14966972559) (lf 13577312604388730732592)) (node (node (lf 96217938927759) (lf 100067638165556) (lf 96217938927759) (lf 96217938927759)) (lf 3959857203) (lf 104576584825608357357961242) (lf 1711436586065690684)) (node (node (lf 1220745) (lf 131954818023496) (lf 1220745) (lf 1220745)) (lf 139100906021045) (lf 141302345474257) (lf 3309867)) (node (lf 10805813393) (lf 127008023109831) (lf 132506789404841) (lf 3506535))) (node (node (node (lf 13221666949) (lf 10604077086) (lf 13221666949) (lf 13221666949)) (lf 12685025453) (lf 114912724066449) (lf 1666398938913718322)) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (lf 12685058213) (lf 6510321693) (lf 141304224751857)) (node (node (lf 981886983818403986) (lf 136354475212896) (lf 981886983818403986) (lf 981886983818403986)) (lf 483383) (lf 59930162520133) (lf 3277117)) (node (lf 1859747) (lf 1044945627757707400) (lf 909419) (lf 3375481))) (node (node (node (lf 11208417415) (lf 13422362659) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 14698569875) (lf 9224480056518695862450)) (node (node (lf 99516339626131) (lf 125357211287616) (lf 99516339626131) (lf 99516339626131)) (lf 2039989) (lf 1135028616763637916) (lf 3260675)) (node (node (lf 8117414157133615939724) (lf 136355548954736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 17248559265) (lf 131407143297191) (lf 3195211)) (node (lf 1368103) (lf 1053962173398220994) (lf 110016824881924623630434348) (lf 3383707))) (node (node (node (lf 110512261111941) (lf 16912769148) (lf 110512261111941) (lf 110512261111941)) (lf 91880723694654925561987088) (lf 999917328870719638) (lf 17249018103)) (node (node (lf 12282159239) (lf 15436636262) (lf 12282159239) (lf 12282159239)) (lf 33539064504349) (lf 123710025097375) (lf 3490077)) (node (lf 53330676293663) (lf 112713432342661) (lf 57731273269289) (lf 3408225)) (node (lf 8486285992611741450374) (lf 14832738445) (lf 7584211023) (lf 138548129792016)))) (node (node (node (node (lf 4630585349) (lf 10940039198) (lf 4630585349) (lf 4630585349)) (lf 1532067) (lf 62128917192783) (lf 9445818464107210014928)) (node (node (lf 783713206245908614) (lf 109963242962996) (lf 783713206245908614) (lf 783713206245908614)) (lf 12550856883) (lf 14967070931) (lf 141304224768221)) (node (node (lf 32437673631771) (lf 125358687682646) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472877) (lf 1153045214564942032) (lf 3211569)) (node (lf 12953329809) (lf 8486430125394151096454) (lf 136905372803301) (lf 3342701))) (node (node (node (lf 1543577607) (lf 138549069316126) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 132506252353737) (lf 2007251)) (node (node (lf 14161191059) (lf 125356540198966) (lf 14161191059) (lf 14161191059)) (lf 3691405351) (lf 6241755165) (lf 141304224686273)) (node (node (lf 85837127537679366701088780) (lf 131956697071716) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 450591) (lf 13134568226422339960868) (lf 3440961)) (node (lf 29139809902597) (lf 745549) (lf 1958123) (lf 3473785))) (node (node (node (lf 1122313) (lf 15033172003) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 761877) (lf 16980549861)) (node (node (lf 810733704834072708) (lf 131954281152576) (lf 810733704834072708) (lf 810733704834072708)) (lf 2039977) (lf 6510338127) (lf 3416479)) (node (lf 122606218076311) (lf 581699) (lf 9076843046387410583718) (lf 3293521)) (node (lf 56628540153895) (lf 6241755205) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 7379454313395251101828) (lf 11274838056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030849681) (lf 9076798001593970114710) (lf 2056315)) (node (node (lf 118208171532435) (lf 16107044931) (lf 118208171532435) (lf 118208171532435)) (lf 35738221977629) (lf 1008928926708908190) (lf 3211559)) (node (lf 53330676293649) (lf 1026930679425286276) (lf 66527500738601) (lf 3309923)) (node (lf 10920940892388331929636) (lf 6376005711) (lf 132507192058063) (lf 92369446043676))))) (node (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 128104984289447) (lf 14966989007) (lf 1076488969238724782)) (node (node (lf 95118293082253) (lf 125355600674856) (lf 95118293082253) (lf 95118293082253)) (lf 7084346957107568115856) (lf 8120885321) (lf 8255135803)) (node (node (lf 118209782145159) (lf 16913031292) (lf 118209782145159) (lf 118209782145159)) (lf 68723570810925) (lf 6510338081) (lf 3424553)) (node (lf 123705863954589) (lf 56630687883271) (lf 66527500509225) (lf 3457381))) (node (node (node (lf 10000343173) (lf 10603749406) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 101553310987325458780586000) (lf 9445818463007429755056)) (node (node (lf 44532435656713) (lf 12080472116) (lf 44532435656713) (lf 44532435656713)) (lf 33538661720085) (lf 6510321755) (lf 9445872513900345131196)) (node (node (lf 120407194837147) (lf 136353804124246) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401697964) (lf 1153045214430625952) (lf 3506485)) (node (lf 303139) (lf 114912455614661) (lf 132506789159081) (lf 3457393))) (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488437388) (lf 8855446076609906966672) (lf 2023603)) (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (lf 1581239) (lf 139103053766813) (lf 1157563659344281792)) (node (node (lf 86322065875085) (lf 131956831289446) (lf 86322065875085) (lf 86322065875085)) (lf 4362575905) (lf 9003074083391570215076) (lf 3211591)) (node (lf 88255274378863047984037892) (lf 1794253) (lf 62129722662989) (lf 3391869))) (node (node (node (lf 9731907719) (lf 15436374118) (lf 9731907719) (lf 9731907719)) (lf 26941055115281) (lf 6376054855) (lf 16712130775)) (node (node (lf 10256777031044682629126) (lf 14362001475) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12685107355) (lf 6376054815) (lf 3178761)) (node (lf 999887088878010510) (lf 1728707) (lf 66527500755045) (lf 3359063)) (node (lf 127004935774343) (lf 14027432133) (lf 8855504637150434525356) (lf 105562780467216)))) (node (node (node (node (lf 1335431) (lf 125354795368476) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 16040714439) (lf 13577312605488510992432)) (node (node (lf 918828891648401540) (lf 131952670539816) (lf 918828891648401540) (lf 918828891648401540)) (lf 8855301943827363070096) (lf 8120967241) (lf 2072701)) (node (node (lf 1237129) (lf 126457259802696) (lf 1237129) (lf 1237129)) (lf 95509714830349899919622172) (lf 141302345490653) (lf 3195179)) (node (lf 106113677910161) (lf 127008023060679) (lf 128108608659625) (lf 3408231))) (node (node (node (lf 11074117765) (lf 123155906297886) (lf 11074117765) (lf 11074117765)) (lf 7315234829) (lf 123709085573265) (lf 811091)) (node (node (lf 7674638256168252850316) (lf 138550545711156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387137825643986964) (lf 68725718605853) (lf 9445872510601273245884)) (node (node (lf 837756402579759250) (lf 15033262176) (lf 837756402579759250) (lf 837756402579759250)) (lf 532527) (lf 15504023779) (lf 3473719)) (node (lf 1351843) (lf 128106595147913) (lf 9150666052578913616040) (lf 3391859))) (node (node (node (lf 13355786375) (lf 1597475) (lf 13355786375) (lf 13355786375)) (lf 385063) (lf 679955) (lf 1859795)) (node (node (lf 3556941829) (lf 109964048269376) (lf 3556941829) (lf 3556941829)) (lf 1581237) (lf 139103053652125) (lf 3187075)) (node (node (lf 121506572181645) (lf 16643981419) (lf 121506572181645) (lf 121506572181645)) (lf 106115557105825) (lf 13208364209916567371814) (lf 3408201)) (node (lf 125906229436549) (lf 1925327) (lf 68726792429645) (lf 3506557))) (node (node (node (lf 110510650499205) (lf 16107462768) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446953) (lf 122609976631495) (lf 16577650871)) (node (node (lf 10671546503) (lf 15301640259) (lf 10671546503) (lf 10671546503)) (lf 1548349) (lf 123710025195679) (lf 3293467)) (node (lf 35736342749213) (lf 6778626117) (lf 62129454243881) (lf 3211615)) (node (lf 127005875298439) (lf 15906480325) (lf 7584211047) (lf 15771762704)))) (node (node (node (node (lf 873787397950718084) (lf 131951865233436) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 8781650092566125265038) (lf 141303419363565)) (node (node (lf 113810124972175) (lf 105565196386356) (lf 113810124972175) (lf 113810124972175)) (lf 3557187603) (lf 14967087323) (lf 1711436586065559612)) (node (node (lf 1319049) (lf 136352864600136) (lf 1319049) (lf 1319049)) (lf 139100906021021) (lf 123709890896033) (lf 3326251)) (node (lf 12953329821) (lf 118211393151111) (lf 136904835915977) (lf 3539303))) (node (node (node (lf 13221798021) (lf 15771877406) (lf 13221798021) (lf 13221798021)) (lf 11879686285) (lf 132506252353741) (lf 2023669)) (node (node (lf 1543675923) (lf 109963377180726) (lf 1543675923) (lf 1543675923)) (lf 12685058197) (lf 68725987057741) (lf 141304224751841)) (node (node (lf 981886983952621714) (lf 138553498501216) (lf 981886983952621714) (lf 981886983952621714)) (lf 483359) (lf 13134568226422340206660) (lf 3211583)) (node (lf 1351717) (lf 1044949476249747592) (lf 876643) (lf 3408249))) (node (node (node (lf 13355901063) (lf 13423108168) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 981902380672499858) (lf 16980582645)) (node (node (lf 10537312389) (lf 126456722931776) (lf 10537312389) (lf 10537312389)) (lf 1581225) (lf 1826911) (lf 3293443)) (node (node (lf 8117414157133615890572) (lf 138554572243056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1153027620096835744) (lf 9076870068535266394310) (lf 3244363)) (node (lf 30239724216359) (lf 1679437) (lf 110016824868412175078228012) (lf 3408255))) (node (node (node (lf 11342585993) (lf 98967321215016) (lf 11342585993) (lf 11342585993)) (lf 91882494649641645491191824) (lf 1108007568553951382) (lf 17249018101)) (node (node (lf 14429642887) (lf 1925187) (lf 14429642887) (lf 14429642887)) (lf 68723570860085) (lf 122610245099679) (lf 3522845)) (node (lf 35736342732817) (lf 125907571875973) (lf 66528037642341) (lf 3490145)) (node (lf 1384489) (lf 15906480269) (lf 7584210991) (lf 86871887822876)))) (node (node (node (node (lf 4630618117) (lf 92369580261406) (lf 4630618117) (lf 4630618117)) (lf 1925307) (lf 62128917192781) (lf 9445818464107210014896)) (node (node (lf 927837190414786694) (lf 117659824472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 12282388627) (lf 14967070875) (lf 141304224719085)) (node (node (lf 50029859676187) (lf 126458199326806) (lf 50029859676187) (lf 50029859676187)) (lf 139101174472861) (lf 1013431976714698912) (lf 3375413)) (node (lf 15100813457) (lf 8486466157489704943750) (lf 132506789388489) (lf 3285391))) (node (node (node (lf 2617319431) (lf 11274616867) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 123709085524113) (lf 2007219)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 1396146124410372118) (lf 8389369885) (lf 141304224555201)) (node (node (lf 85837127663781805736280084) (lf 136354743648356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 385055) (lf 9003074085041039229124) (lf 3473729)) (node (lf 55528894308389) (lf 745551) (lf 1925347) (lf 3539321))) (node (node (node (lf 40134925950983) (lf 15033720928) (lf 40134925950983) (lf 40134925950983)) (lf 26941189333009) (lf 565269) (lf 16980549813)) (node (node (lf 1237015) (lf 136352327729216) (lf 1237015) (lf 1237015)) (lf 1116998272919437480) (lf 6510338079) (lf 3449251)) (node (lf 122606218076303) (lf 680003) (lf 9076870068535266164902) (lf 3391829)) (node (lf 56627600613383) (lf 7315497029) (lf 139104396091565) (lf 86871082516496))) (node (node (node (lf 24740957921293) (lf 13087604776) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766673) (lf 794711) (lf 1024123)) (node (node (lf 118209782145171) (lf 16107724912) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311925) (lf 1008928926440472734) (lf 3227943)) (node (lf 10625756950164884652048) (lf 1026932878448541828) (lf 57731139051561) (lf 3342691)) (node (lf 10920940888539839889416) (lf 7449747535) (lf 132507192058031) (lf 98966515908636))))) (node (node (node (node (node (lf 1335429) (lf 109961632350236) (lf 1335429) (lf 1335429)) (lf 11342766217) (lf 16040730831) (lf 1974385)) (node (node (lf 112710479126669) (lf 126455112319016) (lf 112710479126669) (lf 112710479126669)) (lf 8855301943827497320616) (lf 794697) (lf 16980599003)) (node (node (lf 1237141) (lf 117661166649416) (lf 1237141) (lf 1237141)) (lf 68723570810909) (lf 53332689952801) (lf 3457321)) (node (lf 10805829777) (lf 98530627489893313900199942) (lf 132506789404901) (lf 3506533))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 123709085573321) (lf 1007715)) (node (node (lf 44533509398537) (lf 15772057652) (lf 44533509398537) (lf 44533509398537)) (lf 11363464594523139899412) (lf 68725987057755) (lf 9445872513900345000124)) (node (node (lf 102814874558611) (lf 138552827412566) (lf 102814874558611) (lf 102814874558611)) (lf 532539) (lf 1859683) (lf 3522869)) (node (lf 319523) (lf 110514274869385) (lf 136904835670185) (lf 3482023))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 1728595) (lf 2056419)) (node (node (lf 29139004465171) (lf 138550679928886) (lf 29139004465171) (lf 29139004465171)) (lf 16711688375) (lf 139103322218701) (lf 1157563658807279808)) (node (node (lf 103914386186389) (lf 136354877866086) (lf 103914386186389) (lf 103914386186389)) (lf 1441187618913386528) (lf 9003074085041038983332) (lf 3227975)) (node (lf 125905424130181) (lf 1925325) (lf 62129722662957) (lf 3416479))) (node (node (node (lf 110510650499207) (lf 1925155) (lf 110510650499207) (lf 110510650499207)) (lf 62125695672361) (lf 6376054807) (lf 16712130743)) (node (node (lf 10671546515) (lf 14362894422) (lf 10671546515) (lf 10671546515)) (lf 12550824091) (lf 6375989279) (lf 3293449)) (node (lf 999886538786652302) (lf 1859779) (lf 57731273498665) (lf 3408215)) (node (lf 100617059360903) (lf 14832771277) (lf 9298240007368015970476) (lf 9664225296)))) (node (node (node (node (lf 1597575) (lf 126454307012636) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 13893165199) (lf 111225344864161882050265136)) (node (node (lf 918828892453707908) (lf 136350717116456) (lf 918828892453707908) (lf 918828892453707908)) (lf 1466419) (lf 1794139) (lf 68726792364093)) (node (node (lf 10805747849) (lf 13422649416) (lf 10805747849) (lf 10805747849)) (lf 106115557187741) (lf 141302345490641) (lf 3244331)) (node (lf 123705863954577) (lf 118210990497927) (lf 136905372803303) (lf 3424615))) (node (node (node (lf 13221601413) (lf 125354929586206) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307602444) (lf 123709085556937) (lf 811059)) (node (node (lf 7674638256168252850312) (lf 105565330604086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363464594523139899412) (lf 6510321741) (lf 909407)) (node (node (lf 981871590655615122) (lf 15772418144) (lf 981871590655615122) (lf 981871590655615122)) (lf 532511) (lf 8634112179769926238370) (lf 3522871)) (node (lf 1368227) (lf 1044949476249747652) (lf 1925227) (lf 3539315))) (node (node (node (lf 11208351879) (lf 1335363) (lf 11208351879) (lf 11208351879)) (lf 909359) (lf 14698602707) (lf 1859763)) (node (node (lf 10537312403) (lf 117660629778496) (lf 10537312403) (lf 10537312403)) (lf 16711688373) (lf 1135030266232520908) (lf 3227907)) (node (node (lf 8117288054694580748428) (lf 16644923512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953460897) (lf 13208337187768711561254) (lf 3539273)) (node (lf 6641602578041397330052) (lf 1794243) (lf 68726792429613) (lf 3539325))) (node (node (node (lf 11342520453) (lf 16643981347) (lf 11342520453) (lf 11342520453)) (lf 62125695639569) (lf 122609976533143) (lf 2039929)) (node (node (lf 12282224791) (lf 15302418532) (lf 12282224791) (lf 12282224791)) (lf 35738222026805) (lf 123710025162959) (lf 3391773)) (node (lf 53328528793629) (lf 6778560517) (lf 66527500755017) (lf 3318163)) (node (lf 6715398561535624495238) (lf 13758931085) (lf 62129856897103) (lf 131951059927056)))) (node (node (node (node (lf 1089541) (lf 136349911810076) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 1712209) (lf 132507057856721)) (node (node (lf 96217938911367) (lf 12080144436) (lf 96217938911367) (lf 96217938911367)) (lf 12282405043) (lf 14832853203) (lf 14020088513050138345532)) (node (node (lf 87970997764232) (lf 138551887888456) (lf 87970997764232) (lf 87970997764232)) (lf 139101174472885) (lf 141302345474209) (lf 3457325)) (node (lf 15100813469) (lf 127008023044231) (lf 136904835915945) (lf 3178861))) (node (node (node (lf 7231862348606289805445) (lf 131951999451166) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 123709085556881) (lf 2056437)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (lf 9002857884217955877012) (lf 68725987057693) (lf 141304224751809)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (lf 3691372575) (lf 13134568226422340206628) (lf 3375425)) (node (lf 29140078370853) (lf 1044949476249731208) (lf 1007723) (lf 3424633))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 761939) (lf 16712114405)) (node (node (lf 12147990677) (lf 12885778496) (lf 12147990677) (lf 12147990677)) (lf 16711688361) (lf 6510338139) (lf 3326211)) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (lf 1597507) (lf 9076870068535266394278) (lf 3293515)) (node (lf 56628003282983) (lf 6241787981) (lf 139104396091621) (lf 3441023))) (node (node (node (lf 13490069641) (lf 100066832859176) (lf 13490069641) (lf 13490069641)) (lf 106114751783057) (lf 1108003719927611542) (lf 17249018089)) (node (node (lf 14429905047) (lf 1597547) (lf 14429905047) (lf 14429905047)) (lf 68723570860061) (lf 122609976598687) (lf 3293473)) (node (lf 53328528777233) (lf 125907840311429) (lf 62129454227497) (lf 3514795)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 7449927759) (lf 10469269532)))) (node (node (node (node (lf 2483200005) (lf 98966650126366) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430754) (lf 62127843418129) (lf 8892402629997261095088)) (node (node (lf 927837191354310790) (lf 123157382692916) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550824083) (lf 14698569883) (lf 141304224719069)) (node (node (lf 10404224882845128286226) (lf 14362173526) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100905971885) (lf 1153045214564941984) (lf 3391797)) (node (lf 15101075617) (lf 1646665) (lf 136904835899593) (lf 3375473))) (node (node (node (lf 4764803079) (lf 11275624488) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 132505178546321) (lf 2056439)) (node (node (lf 12013756563) (lf 12214689846) (lf 12013756563) (lf 12013756563)) (lf 1107986125593821334) (lf 68725718491165) (lf 141303956250849)) (node (node (lf 85837127663781805736230924) (lf 138553766936676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11732417493144888000542) (lf 9003074085041039229092) (lf 3506497)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 2056427) (lf 3187075))) (node (node (node (lf 22541129293829) (lf 15301640227) (lf 22541129293829) (lf 22541129293829)) (lf 62125695688745) (lf 6241689621) (lf 16443547829)) (node (node (lf 47832446984211) (lf 138551351017536) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 6376087639) (lf 3514795)) (node (lf 720663361889681550) (lf 811075) (lf 9076870067985174806694) (lf 3473749)) (node (lf 56628540137479) (lf 5167947789) (lf 132507057627309) (lf 92368640737296))) (node (node (node (lf 42333143965709) (lf 109962437656616) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607917) (lf 712777) (lf 8389615707)) (node (node (lf 100615985488007) (lf 16643981379) (lf 100615985488007) (lf 100615985488007)) (lf 68723839311917) (lf 1004422578034032798) (lf 3309863)) (node (lf 10805829789) (lf 1630279) (lf 66528037642313) (lf 3375461)) (node (lf 10920940892388331929608) (lf 6375989319) (lf 132507191861423) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x256645e85691185 0x256e24484811231 0x1e843c0c7c70f01 0x1ab431b86a892bb) (w 0x1ab63e987648d53 0x1d962a7862f0579 0x1f12394c7d30e51 0x18e42a3495f8f8e)) (q (w 0xce410645418a82 0x436786d10e1e 0x50405b812c8a8f 0x55417281348283) (w 0x13b41e94961829e 0x1f4c3e8496389e6 0x524b3c7c312cb 0x11e24b4c0e701da))) (q (q (w 0xe24239c4730c86 0x257c3d0447989de 0x25b6305869112d7 0x25be14e829b0265) (w 0x25c646e82db10f1 0x22a445685d71141 0x1adc35a88d092e7 0x24d436088de8d6f)) (q (w 0x18fc35149758d6e 0xb44166887892ef 0x25ee294854a92f3 0x25f645582db10e9) (w 0x1bc639087b90de1 0xa9e18182a7027e 0x1bbc4bfc7c70e71 0x260616c89708ddf)))) (q (q (q (w 0x223a3a9c7c10ea5 0x260e4b8898105aa 0x26160cf81891059 0x18ca4c3c43b0a35) (w 0x19e23d5c6e30f56 0xb4c44749898caa 0x1ee4390498b85a2 0x263e2b48610931b)) (q (w 0x156a3aec7c70eb9 0x1ddc3ba4991871a 0x264e4bf871e8eeb 0x11da4cac7750a11) (w 0x19f43584997871a 0x266e00c82ac9333 0x25f24cec4f108e9 0x1ce41a3498b9316))) (q (q (w 0x26861c78472933f 0x57a4d1c7d30f85 0x10ec29249a582fe 0x26a614882ac934f) (w 0x1e7a4d5c62b0d61 0x26be3c589ad8fa6 0x1bca4d8c5d70d51 0xb5443a46df8dbe)) (q (w 0x263a379c979112a 0x1dbc3ab49798bda 0x26ce10683bf0e26 0x1c524dac38f0029) (w 0x11da38ac20d0db2 0x1f1c3da49b78c76 0x18bc29c49b98e3e 0xecc1f283b49377))))) (q (q (q (q (w 0x26fe3e3871e937b 0x240643889010029 0x270644482c9117d 0x270e16482db1189) (w 0x13344e2c5db0d51 0x1d843bb8724938f 0x272e4c983469393 0xabe157863108c1)) (q (w 0x22523b0c7770ec1 0x26d23bbc89f033e 0x67c46749b586c6 0x194423b49cd9232) (w 0x65c0ca88d0939f 0x65c0bf882c93a3 0x27562e086a893a7 0x1cec4ebc7b90f6d))) (q (q (w 0x13ac4d0473b8ce2 0x276e278847293b3 0x1dfc4eec7d30f15 0x27862eb861a93bf) (w 0x146a4f1c6870941 0x1c4c10649e5898e 0x279e06781168e27 0x18123e8c9ad0fa1)) (q (w 0xfac1e949ad881a 0x148c292840b092a 0x114c09484a093d3 0x1b8c3c5854a93d7) (w 0x206c41380148dc7 0x3c407a80eb104f 0x239c4b4882a93db 0x241a4b4c9ed10b2)))) (q (q (q (w 0x1f224f6c3930716 0x1ee43e4498d931a 0x27c64c6869493df 0x272c15849f38562) (w 0x233a4e5c1bd04da 0x1a524fac8b70656 0x1dc08b44b7896e 0x27d616589f493ef)) (q (w 0x27ee1c689f985b2 0x1b7433e87c90d29 0x19f434a46dd8e42 0x5de0bb85088e43) (w 0x224a4fec67d0d25 0x22d24ffc2cb05a6 0xcac2438a018596 0x281624388b49407))) (q (q (w 0xb64503c4871199 0x27ee4fd8a099406 0x1c0a4bfc97f0f89 0x27ea505c71f0f8e) (w 0x1ec436749fb88fa 0x283e000870f141b 0x14f42a1823d0bcd 0x284e18f821e9423)) (q (w 0x1c163d187b90e09 0xc4c5094a1583f6 0x450687549427 0xa441544755877e) (w 0x49426284a0941b 0x28662f0853c942f 0xc5618a8321043d 0x1b5a50dc1bd0a71)))))) (q (q (q (q (q (w 0x1b41db46d78db2 0x28760de81fa8db3 0x19f43484a1f8aee 0x6f42be85389443) (w 0x28963e186949447 0x230a513c2ed06a9 0x186a514c8bb0b86 0x186c2f48623046e)) (q (w 0xd1c4bf8692846f 0x1b3c0004a2b85fa 0x195c29e46cf8da2 0x28b612883548da3) (w 0x22d2517c12302c5 0x1a42518c8bb06d6 0xa5c4534a3387ba 0x1c263708708946b))) (q (q (w 0x54a397c6e10e5d 0x1b843934a378246 0x283e507820c8dc3 0x14d2387c70f0419) (w 0x25fc34c4a398c4e 0x1e963d387a492ff 0x1c0a51dc26d143d 0x2fc1504a3d8f02)) (q (w 0x1b343658000817f 0x1b2e09081628543 0x1c1a366c6ad0e39 0x1f1439047078f4e) (w 0x150c4694a3f8db6 0xf4a520c1b5037a 0x12cc3ff4a43824a 0x291e14882bc948b)))) (q (q (q (w 0x7f2524c33b106d 0x2b2525c1bd0afa 0x18ac34a4a4d810a 0x1f14528c2ab149f) (w 0x30a36dc6db0e3e 0x18ac155471f8242 0x1f343928a508f8b 0x294e03580a88f9b)) (q (w 0x1a4252ac7d30e01 0xb9c3294a578b86 0xc143494a5985d2 0x1d4c3b64a5b8b96) (w 0xb941924753877e 0x297e12a809c94bb 0x1832530c26b068d 0x97c531c6b10fa2))) (q (q (w 0x103c5214a658bea 0xd8c4b1816502c6 0x290e278851c92c7 0x14da533c4030a39) (w 0x29ae1568a698c5e 0x1d0c3dc87270f06 0xab2393c7cf0f92 0x14dc29d862f08be)) (q (w 0x1f0c38e877f0d22 0x29b62e18577037a 0x26ca537c5ed0d61 0x184208dc11b023a) (w 0x10ec2d4411d8fa2 0x1ac23e8c3b10766 0x1ee43eb411d823a 0x1624296855a94e3))))) (q (q (q (q (w 0x13bc2384a738cc6 0x113c275847094eb 0x3f4228847694ef 0x189c3484a798cda) (w 0xc3c18c821e94f7 0x1a4c4d1878a861f 0xc6629485c30a9a 0x26ca4d1c40d0c05)) (q (w 0x1c8253ec5f70bf2 0x26bc2a54a7f897a 0x1e8a541c60d1503 0x1e8e3c7860d0f72) (w 0xccc19c84df1365 0x1ac41fd83d90b96 0x1e7c3eb86110c1a 0x1e2c3c787d30f72))) (q (q (w 0x17b433e81db0aa2 0x1e8e3d1854c87b3 0x17b418c47d38b86 0x17b43e94a858cfa) (w 0x257430647d38a52 0x2a262f6854a950f 0x32c18384bd055d 0x2a2e2f6860c855f)) (q (w 0x1492546c6270a95 0x1e0a547c4c7085e 0x29c43c747838f72 0x2a4626a852294e3) (w 0x1e4208ec67d0239 0x10ac29147918f4e 0x2a5627885229527 0x2a5e21584ef0a45)))) (q (q (q (w 0x147a54cc4c90a49 0x1e2a54dc4eb0986 0x170c349478b94aa 0x1d7c39182ae94ab) (w 0x1d7e4e48460855f 0x1eda3c2c7a70f09 0xdfc2a747b793de 0xbae09182ea9393)) (q (w 0x27be2c285711219 0x254254ec5d70d49 0x1342ad4a9f8d4a 0x2a8e1f485249543) (w 0x46a36bc6d70001 0x5ac09e813f00fa 0x46e275847280fb 0x14b42c386690ab5))) (q (q (w 0x2a9e2408920954b 0x2aa62c0857b1275 0x2ba555c09302c9 0x12f434a4aad8122) (w 0x2ac6294854c955f 0x1fba559c3910769 0x1d0255ac26d04d6 0x14a42a747418e86)) (q (w 0x10ec2c883b4956f 0x2ee05d86529573 0x87a3c7c7b90f1d 0x15523dcc31b0622) (w 0x9bc46d4abb8a5a 0xe4455c47e58fca 0x231c18087fe957b 0x16142c08912957f))))))) (q (q (q (q (q (q (w 0x2b0e32385449583 0x13c52f4ac58d46 0x7c60d781f094bf 0x1812345c5bf0d15) (w 0x16ec30046058b76 0xe761b1839c8c03 0x14ba1cdc3630735 0xd8c1cc452f86ce)) (q (w 0x11561b284548733 0xde21bec36106f9 0xd841bd437986c2 0x7be0d781ee86f7) (w 0x180a0f9c1af03e5 0x16e42f246038b76 0x179e2dc85e68bcb 0x73a2f4c5b90bd1))) (q (q (w 0x6b40e841cf835a 0x26b62dd89ac83a3 0x268a05fc2e7017d 0x16c42ea42e78b76) (w 0x174e2d885d28bab 0x7822e8c5b10ba1 0x69c0f141e1834e 0xe1e1ad838683c7)) (q (w 0x712295c5b50a55 0x19bc4c041c5834a 0x268e32d8ac49303 0x258a4f4c36113d1) (w 0x158c3e94963830a 0x2a162b18a848fa7 0xc6253ec5b314f9 0x15b41ec43198ac6)))) (q (q (q (w 0x151e0d2854687b3 0x236ac6d50001 0x1c2c10640018da6 0x1c2e386820c8da7) (w 0x8ba106c7110419 0x1d441df422f8e2e 0x1c463ab83be8e1b 0x124a1dfc759077d)) (q (w 0x1de429544938ed6 0x1d463be852a8e2f 0x18ca295c77b0a55 0x1ebc31947578f5a) (w 0x124e3e384928c67 0x8ba3abc7c70ead 0x1d0c37a422f8f4e 0x1b4e3df86d28deb))) (q (q (w 0x1c2a386c7bf0e19 0x1ec437e470b8f82 0x1d0e3d887468dfb 0x238bc7b10e2d) (w 0x1e7410640018f3a 0x1b9e3b786e6841b 0x1bb2374c76f0dd1 0x1dbc37b46ed8ede)) (q (w 0x1d1e3b787488def 0x1b523a4c76f0eb5 0x1dbc38846d58ede 0x1d6647c80148e23) (w 0x521e4c3c90029 0xd8400a436586ca 0x1d6e426801486c3 0x523b5c8f70029))))) (q (q (q (q (w 0xd8c00a435786ae 0xd9e1b3801486c7 0x521e1c3c30029 0x21f400a43cf879e) (w 0x1de647780148edf 0x523bdc8e30029 0x241400a477d9196 0x1e9e47e80148f3b)) (q (w 0x523d6c8e70029 0x23cc00a47af9166 0x1efe47580148f63 0x523e0c8990029) (w 0x4c1e94015900a 0x1f1e42883d28027 0xf4a004c00907a5 0x21ac3e3400f801e))) (q (q (w 0x1d66435875887a7 0x2fa297c1b30a5d 0x68c3ad40bf8362 0x1d6e434876a8347) (w 0xd9a1abc84f06ad 0x6ac3a843678366 0x14ae0d5852a8ea3 0x1dba0d5c1ab0e2d)) (q (w 0x21843bc4717907e 0x1dbe42a877a8ed7 0x1e723bcc84b0ef9 0x21b43d3477b90e6) (w 0x1e7642c87ac8efb 0x1ec23d3c8470f5d 0x21743df47ad90ca 0x1ec642187c08f5f)))) (q (q (q (w 0xab200ac7f90029 0x6f453547bf8c5e 0x1cee39d83468f83 0xaa23e3c1bd0a75) (w 0x2af23fcc1bd1376 0xbf440c480580d2 0x15ec485484d85f6 0xa4c50748518b0a)) (q (w 0xaac0dd8869852a 0x1e043fc487d8562 0x4c48047f9937e 0x22664a78009001e) (w 0x167421d8375076d 0x232e36d87389167 0x32c17d84bd068e 0x1e0c53482a891c7))) (q (q (w 0x1a4c3e787c90dc2 0x239e0de85770b86 0x23ae2f282410d4d 0xa4433889b90555) (w 0x23ce17d873a91df 0x23de21d85a50769 0x16c411283dd1365 0x228a47cc5370a72)) (q (w 0x242a47ec8a90bda 0x22d2482c5750afe 0x25124dcc8bb0af2 0x1ff24ddc5650aea) (w 0x1a8a534c2fd0602 0x10ac28d48eb91d6 0x20a419488b494d7 0x24fc2bc8916957b)))))) (q (q (q (q (q (w 0x1c8c3c28536958b 0x15dc47382a90c4e 0x239c31585c3037a 0x257c53d853691cf) (w 0x112c3aa4a7b8f02 0x1c241004755889a 0x75c0ee8a0e958f 0x9f413b821e9593)) (q (w 0x17b40ed854c84fb 0x10741df4acb8a52 0x192423b4acd8836 0x2b460ed8ab0959f) (w 0x285a569c26d068d 0x285e34384f5089e 0x2b5622880fb0185 0x34e06981210532))) (q (q (w 0x1e6638887990ba9 0x2b5e2c085771279 0x14a456cc1db0a9d 0x2b7619588c895b7) (w 0x2b7e27b84f51131 0x251c570c5291511 0x1de2571c37f071a 0x2b96004800f0026)) (q (w 0x2c2573c1d90579 0x2ab2574c08300da 0x4044d04aad80ce 0x2bb62e1853495d7) (w 0xd641af88ed1206 0x2bc633e8a5495df 0x11ca185c7310615 0x1a0434a473189ee)))) (q (q (q (w 0x2ba4556890095e7 0x2bd62e18a20955b 0x2bde07d81011201 0x16c438687970ba5) (w 0x2be60da81fc8e1b 0x9d613a86d30e31 0x1c66334838d08e1 0x14da57dc2250ba5)) (q (w 0x6940fe4afd8b6a 0xbc45794aff834e 0x2c06021854e95e7 0x2c02581c7850f75) (w 0x14a429a4b018082 0x2bec38a879a960b 0xe342aa4b078b62 0x2bf62d88afc9613))) (q (q (w 0x173c585c2230d25 0x2c3e01a8360961b 0x7f2588c1e9057d 0x3c3b54b13803e) (w 0x2c3a58ac0090026 0x40c15f4b0f835a 0x2c6626a8472962f 0x23645724b1b81ba)) (q (w 0x2c76328847495cb 0x37458cc37f1631 0x2c863c887ba963f 0x1e72591c01306c5) (w 0x24840098009001e 0x2ab60c08aac964b 0x19b41c7810508ed 0x13342628898964f))))) (q (q (q (q (w 0x2cae34486aa9653 0x2bde57b8adf08e5 0x7f2596c78b03fd 0x14a40ed8539147a) (w 0x2cbe3438898947b 0x159c56884010a9d 0xed2200c1db0a52 0x2cce2c88b31871a)) (q (w 0x2cd621484311131 0x2c3a59bc6890d49 0x135c3884b39801e 0x13dc5724b3b89b6) (w 0x9e410f4b3d89ea 0x12c44634b3f84fe 0xe241c78b229683 0x4c007877c9647))) (q (q (w 0xdcc1db4b439296 0x172c4bf8346968b 0xe34239497f85fe 0x26f41be83b2968f) (w 0x10fc03683b49693 0x155412b81ee9697 0x10fc1da4b4d8ab6 0x26f42224b4f80ce)) (q (w 0x10141da4b51876a 0x16f42974b5196a2 0xed401483ae8a5f 0x2d561be83ae96a7) (w 0xec25abc1db03f5 0x1b603683730866 0x14dc55881f70c19 0x4142394b598f4a)))) (q (q (q (w 0x11441b24b5b871e 0x2d7e1be83b096bb 0x5525b0c4170a11 0x24c0564b63810e) (w 0x101c3014b6584f6 0x2da604a889896cf 0xaf25b5c045070d 0xbf434941df83be)) (q (w 0x102c237839896db 0x2f409a4b6f80aa 0x2dce213852296e3 0x19f44b64b7589e6) (w 0x13b40b1496d8bda 0x17b433e8a6296ef 0xfcc0a6808e94c7 0x2a405782350056))) (q (q (w 0x2be205839c811f 0x1a8a0a6c0690e2d 0x175c35142358d72 0x2dee3d2861096f3) (w 0x1e1c5bec76108c1 0x2dfe026839a8f0f 0x2a824cec0f11339 0x17642a04aa18096)) (q (w 0x2e0e2ec86249703 0x22325c2c0f708e9 0x7ca5c3c8850aea 0x154e02b82570aa6) (w 0xd925c4c4230c25 0x15bc4434b8b80d2 0xe741d84b8d90fe 0x2e4604e8164971f)))))))) (q (q (q (q (q (q (q (w 0x1c5a5c9c57f1119 0x15525cac0cf01aa 0x14b429f49fb93f6 0x162429686d0972f) (w 0x162429689fa9733 0x14a45764b9b8cc6 0x2e7621d862495db 0x2e7e29485630a6d)) (q (w 0x240a5d0c43b0a45 0x2e8e28f86bd0cfa 0x20925d2c2fd11cd 0x11d40788ba78652) (w 0x22c4332849d093e 0x2eae360851e9753 0x2ea65d482d91191 0x2eaa5d6c52d0735))) (q (q (w 0x2eac56e4baf833e 0x23240c58ba69757 0x2ec65d78adc974f 0x12745d8847d11d1) (w 0x22c45d488e50932 0x2ec60c5851e9753 0x19c42b4871911e1 0x225c14887ab0f66)) (q (w 0x120447088e5059a 0x23ec1af835d0916 0x67c28f8ba30d86 0x127424f848911d2) (w 0x22c45d488ff0932 0x2c0e58185348e33 0x10ec5d1c48b11c1 0x15d458186709753)))) (q (q (q (w 0x552581c35f06b2 0x22c2041c08301aa 0x2ed64648bb38656 0x170c58147198e32) (w 0x2ee624488e8976f 0x14e25ddc38b0aa9 0x1eac5124bbd8af6 0xd7c1ae829105fa)) (q (w 0x299e2778a66944b 0x4ba5dfc08912c1 0x225e0c1970316 0x13c423c851d085e) (w 0x109c28e4bc381e2 0x19a45844bc589de 0x45c03c82dc978f 0x2f2e24088e49793))) (q (q (w 0x2f36009800906ad 0x1d7c1554bcf8856 0xa4406582fb0ebf 0x2d4a5e8c35906ba) (w 0x158447288e10712 0x1ed433884810916 0xdd41d84bd38f02 0x2edc213838911da)) (q (w 0x132c26489030012 0x1c408b80f1025e 0x120424588e511c2 0x1ed25dbcbc111ea) (w 0x59251fc671147e 0x41c29184098812 0x131c35e800909e6 0xa4415583071206))))) (q (q (q (q (w 0x1d8c06c86e1112e 0x11841ab812f1006 0x23d406280b70292 0x67c251835906ba) (w 0x2f5e216852297ab 0x196c35285d70512 0xb5443d81bd11da 0x1af4004835509e6)) (q (w 0xaac1838903098e 0x11843b186e11352 0xd7447a82910196 0x2f660cf84a306b2) (w 0x2f645edc2cd112d 0x84410b82e505d2 0x2f66401812f0266 0x148c3618bb711f5))) (q (q (w 0x239447084ef084e 0x240cf84810916 0x23d41ab8bd90992 0x11e44704bb797aa) (w 0x2f56240848b11ca 0x2f6605e88f50026 0xc1c5eec0cb0555 0x131c26489031006)) (q (w 0xa443b186e117b2 0x4c26488028ec7 0x1d8c2308bd50196 0x128c1ac835d11ea) (w 0x2ee45db8bdb017a 0x1d8e4588719176a 0x2ef25dbc66908ed 0x2ef61af8359037a)))) (q (q (q (w 0x19a41c6852d1699 0x15ec47088f111da 0x21ec2b085850ae2 0x2f6e3da867097b3) (w 0x23b45efcbbd0f02 0x2f8e18e86a897c3 0x20925f2c19f1771 0x2f2c0788be78676)) (q (w 0x265e334899697d3 0x2b661af835b15b1 0x11441b280711745 0x19f4481865b0ca6) (w 0x2b64478852d0cd2 0x45c24088e517b2 0x1d5c476867b17d2 0x2fc43d8291177a))) (q (q (w 0x213c16682d5112e 0x27743c0835f06ba 0x1ed44588be50f66 0x2f0c0974bbd976a) (w 0x35447488e511c2 0xd5c24484810916 0x23d45f28bbd016e 0x1c663b18bb50e32)) (q (w 0x2ed416a8bd90ce1 0x10d45e747198e32 0x1c6638c8bca8ec7 0x176c5aacb5316a9) (w 0x286a5decb9d0876 0x1eaa5e1c35f06b2 0x2f3e1af835d0cf6 0x3540aa8023022d)))))) (q (q (q (q (q (w 0x2f963a0834697b3 0x23fc5f4c2d91769 0x1b843c447198e32 0x11d4205847697d7) (w 0x2fbe0b4815497db 0xaaa5f8c18713ed 0x19e25f9c7ab0e3a 0x2fde2ca8bf58cc6)) (q (w 0x1d7a5fcc4a308c1 0x1d7e1ac835d0196 0x2b62512c67d1449 0xa443d54bfb8ae6) (w 0xe342ca89bc97fb 0x1d8e47a876297ff 0x1dfa600ca710a95 0x195c577889717fa))) (q (q (w 0x2ff61af835d0cb2 0x19e2601c47f11c1 0x2fd2602c6630b1e 0x2bbc4788c078b12) (w 0x1eac3c6877f15b2 0x21ec44b82910eae 0xd7416b86c1059e 0x240c33e8bfd06be)) (q (w 0x11c402a847485af 0xe561ca847297fb 0x113c0074c098202 0x26f423b8473080a) (w 0x12c0298665076a 0x199435f86789817 0x303e2eb853e981b 0x257629a895d0c15)))) (q (q (q (w 0x147a608c6c115b9 0x10d40074c13830a 0x147c292849d080a 0x305e19788c8982b) (w 0xaaa60cc47f11c9 0xbec1554c1b8522 0xd4e1a98116983b 0x23fa60fc38f1379)) (q (w 0xeca610cbe90912 0x196c5bc4c238722 0x309624088fe96f3 0x13c40974c2797d2) (w 0x2c0c476412f893a 0x2c842a54b038bc2 0x19245fe4c298ce2 0x1ae460a4c2b8c7e))) (q (q (w 0x2a8e55186a8982b 0x2e8a581c5c11605 0x18ec23b8c2d871e 0x3d458186ab0c6a) (w 0xb941748c1511f6 0x2f0409a800f0996 0x127427884ef025e 0x147a097c00b11ea)) (q (w 0x11ca09ac6bd033e 0x239407a812f185a 0x2fa447f8719184e 0x1d5a097cc2111d2) (w 0x13c457542e98522 0xed421d88fa9607 0x3a5e0c5610b02 0xe3c23c89bd0236))))) (q (q (q (q (w 0x19c4472856101ea 0x19f43ab87b50902 0x23d416688970522 0x2384034835f06ba) (w 0xb3406d4c158916 0x30544644c27822e 0x23a409789031766 0x2fa447f87191842)) (q (w 0x10bc28e412f9162 0x2ece1b883b08e33 0x67c5d34c15885e 0x1d8a610c8b1174f) (w 0x13ac5e54763801e 0x147c21a842b0ec6 0x2b72616c8f50a4a 0x22c46108c2d0d86))) (q (q (w 0x1a41c783b495bb 0x1ecc3384c2186ae 0x21ec56c8c2d93ba 0x305c4124c2f91e2) (w 0x30a60bc18b033e 0x3ac068829908a2 0x11e44ec800e9863 0x2f360078bcc93b3)) (q (w 0x1d8a59bc5d7166d 0xf9c3b1c42b11ea 0x2094070846a9867 0xd6c54b84f311ca) (w 0x2f32070c4d506ba 0x3842914bcd91ea 0x148a070cc33179a 0x186a5d4c4951752)))) (q (q (q (w 0x170447888e10b22 0x239429a8ad9090a 0x2a5c20887810f22 0x3845e687670ed2) (w 0x148c2bd835f06b2 0x2ae2070cba91866 0x2f544f688e1021a 0x130c5e6848b0902)) (q (w 0x2b6418088f11006 0x19f44af89dd0d2a 0x19c448187b50f66 0x128c60b80e10d72) (w 0x386476887b0af6 0x240c4018301147d 0x232407084c70992 0x22c443d857b059a))) (q (q (w 0xb444768add0946 0xe5607a839481c3 0x1c4459453589de 0x23946188c210ecf) (w 0x238421d859d0902 0x38609780e10916 0x27623b4c42f0761 0x1a407a838f182a)) (q (w 0x2ae647a8bcb13db 0x30ba56cc2430bcd 0x2b762b0858b0b42 0x2f2a5d4cad90a82) (w 0x305621383b10712 0x128260bcadd1161 0x150c5d486470982 0xd5c06c81cd006e))))))) (q (q (q (q (q (q (w 0x4bc618844f09d6 0x2ae460a8bcd0cbe 0x2f2c60b88b101c2 0x10bc56e83b69753) (w 0x2f2a56ec8b11752 0xdd45d4c3571862 0x2b7655c812f15ba 0x2b745d4c0711751)) (q (w 0x150a55cc12f1572 0x13cc28e4add8a5a 0x278e27589e2982b 0x16a260bcae111e1) (w 0x3d45a4899705a2 0x384337838f00d2 0xd5a610cab90066 0x30860198c2101a2))) (q (q (w 0x3d41c7876913b1 0x364068835700d2 0x2766610876991ea 0xfb41f582b50d55) (w 0x1da44ec837d0c92 0x36432e848111ca 0x12f43c340d99572 0x200c06c890315de)) (q (w 0xd641ae80c501ae 0x23ec55c88ed0aea 0x3c45e540d981c2 0xb344648329104a) (w 0x1a45d440e1822e 0x2e9c458812f01c2 0x3665d180d91162 0x2f32070c65b1539)))) (q (q (q (w 0x232215ac4eb09de 0x65c0cf880317a2 0x232451289028ed3 0x1d7a4ecc6c30d72) (w 0x240c4018a25860e 0x2a7625184c70992 0x15841d8837515dd 0x2f4c5a9807111f6)) (q (w 0x3ac291835713b2 0x2f54277838901ea 0x289440184c3179a 0x239424588e11206) (w 0x2a7425187690902 0x1af429149d98522 0x2f345e884ef1192 0x276426584c11006))) (q (q (w 0x12044728769153a 0x23824ecc4a30522 0x13045e6848b084e 0x130c5e64ab987ce) (w 0x28944708803084e 0x240c1f384a30916 0x276614889d91572 0x128431f899d17cd)) (q (w 0x225c4ec812f089e 0x120447288b101b2 0xbec2b088ee9573 0x116c4648803076a) (w 0x1da40cf81970212 0x2f542138389178a 0x225c4ec8ab9179a 0x122c47088b101b2))))) (q (q (q (q (w 0x239415a848111ca 0x1c41d841098902 0x166460b88fa8ed3 0x27745e1887b11ee) (w 0xd6c3da87b30f02 0x13c45f34ab98ac2 0x2ea6458848111ca 0x10bc5d48ba70a39)) (q (w 0x276424588e10212 0x36645880d9112e 0xb4c44b82911539 0x225c1488a248213) (w 0x2766481880305a6 0x1492512c18b09fd 0x22c40848c11174e 0x23c2084c0d911fe))) (q (q (w 0x158c5704a9d9512 0x36416d88fe95c3 0x9c42108610974f 0x2ea62768be68843) (w 0x2ea45e684f317cd 0x200c17d875e9787 0x23fc16c81971192 0x225c14884a301b2)) (q (w 0x146c29182d31162 0x36447f81091786 0x304445841099162 0x42606c88ff0212) (w 0x1d7e25184c313b1 0x36447f8baf1769 0x36447f88b10ebe 0x157c47849d98d1a)))) (q (q (q (w 0x27740ff8bfb03a6 0xe8c3a7874b0e12 0x1f9c2c1826f00c2 0x101c20188fb11c2) (w 0x2f343b18427085a 0x22c41ac835b13b2 0x2bba4ecc109082e 0x2fec0e988f114e6)) (q (w 0x1c243c089dd03fe 0xe8c3a7874d0e96 0x1f9c2c1826f00c2 0x10b420188fb11c2) (w 0xd6c5e68763084e 0x2ebe346841706b2 0x191c326875f0941 0x2ebc346812f13b2))) (q (q (w 0x22c406c88ff0212 0xcac16b88c88ebf 0x300c21d88fb0ada 0x199433188e511e2) (w 0x42406c88ff1162 0x306216bc75f0d1a 0x23c42af864d08e2 0x27740ff8bfb03a6)) (q (w 0xe8c3a7874b0e12 0x23843f3826f00c2 0x10b4203840311f6 0x13045e68763084e) (w 0x158420b835906b6 0x1d7e35a86550cf2 0x29cc2af864711d5 0x7fc5fd81d311e2)))))) (q (q (q (q (q (w 0x1d3c3a5870913ba 0x1f9c13780610746 0x101c20188fb11c2 0x2f343b18427085a) (w 0x195420b835906b6 0x67422149d98d6a 0x90430b85e50b3e 0xf2c34386a70d46)) (q (w 0x15843af851f13b2 0x195408488b10cf2 0x23fc16b89030d6a 0x26bc307461781b2) (w 0x160c13785ed17f6 0x10b447d88e10fce 0x17045e68763084e 0x4bc45886a30942))) (q (q (w 0x23fc35a8655082e 0x184596412f81b2 0x1f9c2c1826f17f6 0x109c21688fb11c2) (w 0x4bc2608bcd0ec6 0x190c33188f103b6 0xb5c48186170c7e 0x42406c88ff1162)) (q (w 0x10145d48bcc825f 0x4be08488b1025e 0x4be0978ba710f5 0x195435182bb179d) (w 0x2e6457783e907ce 0x27740ff8bfb11e2 0x1d343a587090f02 0x18413783a30e9e)))) (q (q (q (w 0xd6c5d3887b0b06 0x36447f88b106b2 0x23841f483e5082e 0x1f9c21a88fb085e) (w 0xaee084812f086e 0xaec28c850f1755 0x22c4084812f07ce 0x184206cc0d911fe)) (q (w 0x11444cb410984da 0x2d34605855a825f 0xaee2ca838d0cca 0x10141d842d78a5a) (w 0xe8e07a847300d2 0x45a28cc0690791 0xe6c238460f80d2 0x23fc06c8bb88c2f))) (q (q (w 0x14641d940d997d2 0x213c5918bcd14f2 0xeda28cc0d911ea 0x1d743b9811316c2) (w 0x200c259816f08c2 0xa7406180c5019e 0x13d41ab88e9104a 0x2c9c26a849d056a)) (q (w 0xd7428c844f08ea 0x36407b866d06b2 0x83c0f982be82df 0xa7416082c9039e) (w 0xe3c1c6854106ae 0x3dc1db83b307d2 0x5be0b780d90cda 0x23a44ce832f1049))))) (q (q (q (q (w 0x114416288c90912 0x23fc0b7806906ae 0x5be06c866d0596 0xad41acc44f08e9) (w 0x19b421782b5979a 0x100c5dc835d81b2 0x5bc03883b70766 0x36416588ff01ee)) (q (w 0xb2c24588fe82df 0x5be0b788e101b2 0x239406c82cb1849 0x10ec1db416f82de) (w 0x162c54e88fa893b 0x277424588e10b3a 0xd7c1ad86710f66 0x36416588ff0ac2))) (q (q (w 0x1ae44d8416f82de 0x1d2e33682be8a33 0x23fc43d857b17bd 0xb0416582c9112e) (w 0x5be0b788ed01b2 0x2f2a3a6cac70f11 0x3640b783a714f2 0x5bc01483571746)) (q (w 0x36433682b486af 0xad41b88be0856b 0x5bc06c80f708f2 0x225c164887b1796) (w 0x122c47080d90582 0x23c41c68bca82df 0x23840b785711782 0xb2443d83570916)))) (q (q (q (w 0x2ae4338416f81b2 0xd745e083b511da 0x23d423c838f13da 0x2f2c03480d901e6) (w 0xb0444b82c910f6 0x2ee45d1816f01b2 0xad61e284fa82df 0x3640b782cb11fd)) (q (w 0xd5e26a851c82df 0xd761af835b1511 0x73a3a7c6fd03c5 0x4a4061475f8476) (w 0xd7447d412988a6 0x2d4c1f6837c86bb 0xe5c5ae4453875e 0x1d8e334847308ea))) (q (q (w 0x155c2ac86690731 0xccc19c89b28ee7 0x200e01a81ce8fcf 0x209610f83151655) (w 0x213e260844f13c5 0x22c6213842f001d 0x23264a580091685 0x12da434c8690555)) (q (w 0x1a5225bc67d060e 0x3dc23948e1860a 0x83c10b832491db 0x23ee195884491e3) (w 0x240e16c88490596 0x11da4d7c78b0a99 0x1eec33849d981ee 0x2c842a649e38e0e))))))))) (q (q (q (q (q (q (q (q (w 0x12044374a898ce2 0x2ae621d861e953b 0x212242dc48910b5 0xb0442282cd0656) (w 0x2bbe17686aa958f 0xde2584c52d1611 0x13545374b2187da 0x19f426c86b09657)) (q (w 0x2cb6208800e89b3 0x21125a1c5810ce1 0xfa429e4b5d857a 0xcac16c884896c3) (w 0xb2c4374a9d953a 0x211654e88450902 0x17924eac2ed13a9 0x2e8e1fa8a9d8486))) (q (q (w 0x1e525d3c4cb0d4d 0x10142924ba98dc2 0x2ebe14d82ea9757 0x2d7247dc2c911f5) (w 0xeca5aec0dd01ee 0x4ba5dac37500e2 0x113c596412f81d6 0x2a844cb8473137a)) (q (w 0x2ed409781a301ea 0x19a4296838d0aaa 0x68e422885710ce 0x215c0d481a716b9) (w 0x68c42941a7908a 0x21bc2bd858510be 0x16c0fe41a39206 0x214e01a8378908b)))) (q (q (q (w 0x215e2ed84350c49 0x148a42fc4c71545 0x271a433c19d0882 0x15a433849c7863a) (w 0x49434586529547 0x29ba05fca59017e 0x23ec4244a5994e2 0x1cbc0d3484985aa)) (q (w 0x240c43786710f7a 0x15c40d18862834f 0x20f4481886f0ac2 0x65c3fb41a39092) (w 0x16c06280cb022e 0x1c243708aff055a 0x68c33881a70f7a 0x212441e81a50352))) (q (q (w 0x2b1c420890310de 0x68e481886f10b6 0x6aa0d2c35f0a55 0xd7c3a841a786be) (w 0x6ae1fa8ad88353 0x2ada1afc6bb138d 0x1594558452b8aca 0x1fde33189fa8ea3)) (q (w 0x2b2a41ec65b166d 0x16c43cc48418ada 0x21262b38a3c8f33 0x2ef242dc26912fd) (w 0x83c14648638d72 0xf2c27e428b8516 0x19042ae428d89f2 0x159c56844f98ab2))))) (q (q (q (q (w 0xecc0198b4889fb 0x15c42bd89368ab3 0x129425783be8abb 0x23ee2948a1a90df) (w 0x2e32481c0131671 0x2e8c0aa497f93de 0x283a4fdc6a9138f 0x92c17080b51602)) (q (w 0xaf40fd82ad0552 0xa4439787090dc2 0xaa2507c1a303b6 0x1b8450781fb0446) (w 0x283e0ed82910e12 0x1b5250dc24f09f9 0xaf40108b01016a 0x1e0439482ad0a72))) (q (q (w 0xa443818701137e 0x6f429482b901b2 0x860d181db0ace 0xa44370899b141d) (w 0x18ca05ac2b901b2 0x2bec36a867f089a 0x23e400d83dd0c12 0x2d43c485390a6e)) (q (w 0x840fe81fb007e 0x36438986d30f2e 0x159c2a784010572 0xa4450d852903b6) (w 0x68c27e85b3037a 0x1a043aa8632889b 0xf760d183dd0e1a 0xf74342844b0c65)))) (q (q (q (w 0x14dc3048225089a 0x36405a87890a72 0x13f42d984010572 0x153c0fe803f03f6) (w 0xf7629481db0ace 0x1aa2304c6b31311 0x10f4292463387da 0x1c361f588528d0b)) (q (w 0x1d561568beb0a71 0x36a429c9391629 0x4ca47cc00b0006 0x4ce0b2816702fe) (w 0x241449d85791225 0x266e5d5851e9313 0x1482507c4cb0d55 0x1f0251ec4350992))) (q (q (w 0x117c3e34ab78f02 0x1b843c08a7b0f82 0x170c5a187bd0f6a 0x1e6253dc1bd0af6) (w 0x2b1e3058611044a 0x2b2e024804d08e5 0x1427880fb0ec5 0xe3453b4ad18022)) (q (w 0x19c5af4ad98cd2 0x137c3584afb8006 0x138c4d94aff8d06 0x2258ac1a309be) (w 0x1a8a596c437085a 0x182259bc8eb0bc6 0x68c03e46098cca 0xf660d183d880fb)))))) (q (q (q (q (q (w 0x21f253ec1a314f9 0x68c564487d8346 0xa860d182a09593 0x1b5a000c1a30001) (w 0x68c36746d78346 0x1b560d186d48d9f 0x1c52389c1a30e25 0x68c38747158346)) (q (w 0x1b4e0d186d28e1f 0x832385c1a30e15 0x68c4d9420d8346 0x9d60d182749367) (w 0x1f9a583c1a3160d 0x68c43447e78346 0x33c06a89008347 0x2ce6243891490d3))) (q (q (w 0x2d7645d85651179 0x1c4a584c58b1611 0xe042a74b8d8daa 0x246c0de88808703) (w 0x8f4118861e9747 0xa8615086e49757 0x7160e286d50df1 0x78638786fd03c1)) (q (w 0x4c004800f0f5d 0x1b5c1df46e5925e 0x19b407e84748daf 0xfac31946f988a2) (w 0x1bf60de82ac8c67 0x67c2924bb58522 0x90c12081549773 0x3d456581168483)))) (q (q (q (w 0x1d8c1cd84729597 0xaac00f81c4977b 0xfec305401f8552 0x25942f986b1038b) (w 0x2f063dd87a50f66 0x85e10782170645 0x26fc25e80cb14a1 0xfa428e4a5192be)) (q (w 0xbec5ee4bc387e2 0x120424589069797 0x2f3e2458910979b 0x2f1a382c7050401) (w 0x12044888b250b16 0xf341e385bb0916 0x186a5e8c5bd07a2 0x2f4e2dc85bb0876))) (q (q (w 0x16e42df865b0d49 0x2f7e24486e497ab 0x24425f0c48d1221 0x12044a74485890a) (w 0x2fa632a86a497cf 0x2fa25fdc2970ca5 0x23ea5f4c5b90b7e 0xb3c4014c0386d6)) (q (w 0x195c2cd86d10a7e 0x302e2de85b90426 0xf1c2ce8bd317bd 0x2f4e5e783d1079a) (w 0x253c5e986c317bd 0xf441e683c71816 0x302e5f3892097a7 0x184435884171521))))) (q (q (q (q (w 0x25942b685ed0cfa 0x2d0c3dd87a50f66 0x2f7c4a7888b1296 0xd3c1a48bd512a2) (w 0xf441e683c704b6 0x253c1a8893917a6 0x2a462e589b2869f 0x7fa1a7c2d9069d)) (q (w 0x6f41584bd383b6 0x6f44f181fa97ab 0xb3446088a703b6 0xd3c2b3825b058a) (w 0xbd43894c119116 0x14dc0108a1b0456 0x26fc3c089dd0552 0x6f40fd87030e02))) (q (q (w 0x229c0ed829112a2 0xd2416788c117d2 0x16bc12d8351058e 0x222c1a785670a52) (w 0xccc115844c8043 0x27744df82910552 0x1c0c3c085370e02 0xb1e2b38529037a)) (q (w 0x866088021129d 0x821a4c2c703f5 0x684292402185aa 0x80450582a88343) (w 0xa221a7c1bd0522 0x14f2144c5990b22 0x84c1a8c53f1006 0x7fa505c5bd0b72)))) (q (q (q (w 0x1440994a1b80c2 0x253a099c00b00aa 0x24842408be985b2 0x24442458be89823) (w 0x844a18c11071a 0x3046099883497d3 0x302a60bc05303dd 0x7ba605c6630cd2)) (q (w 0xa2421e8afb058a 0x12245e88911125e 0x81416c894f0916 0x2fa4605855f0aaa) (w 0x16ec10980211286 0x862de83c70432 0x2f1c2c88599050d 0x120424589211222))) (q (q (w 0x16f410c85bb0426 0x155a102c94f0042 0x16f42dd85970406 0x186a144c2050cc6) (w 0x1fdc49786bf0882 0xa2414282870b1e 0x8642dd8213040a 0x81601085bd0b72)) (q (w 0xa2602a805102c9 0x45c06a80cf06c5 0xcac46c45978326 0xb244604bd18042) (w 0xbe438a4be997a2 0xb4c5054c0b85de 0x6f41a44a0b8cae 0x229a1a4c56703b6))))))) (q (q (q (q (q (q (w 0x282c49c834905a6 0x96c10289431116 0xa4c14a8ac89417 0x308616588c09833) (w 0x20d2505cbe91416 0x2ff430b4c25865e 0x282c5e7894e8c2f 0x29e45a78360985f)) (q (w 0xafa5a5c3af1696 0x30c633680fd053a 0x30ce0108c2511b1 0xcc619810317e1) (w 0x230410c8213050a 0x1d6401088d90656 0x30c43ac86d9071e 0x23044358b4b071e))) (q (q (w 0xa142208c2f0656 0x24bc10c8213050e 0x2a9c01088d917d2 0x2482553ca0b129e) (w 0x2a9c505894f0906 0x23cc51a874a8907 0x5a40c08813146b 0x40c01088d904b6)) (q (w 0x96c0bc8a34985f 0x1d6251ac02111b2 0x33c06a8b4b071e 0x30bc51a881313ee) (w 0x21ac19588c10206 0x8144a1888b0ae2 0x2a9c46c8a0b129e 0x2fa41438285087e)))) (q (q (q (w 0x120c10c80210426 0x8446c832f106a 0x282c4a78aa717c2 0xa8615080628907) (w 0x282e33f84a90d21 0xb4c45383491841 0x222c102894304b6 0x84c143859b1272)) (q (w 0x82c01084830432 0x3c42394a358906 0xbb417e8a9e954f 0x45a54fc5b90b7e) (w 0x3144fb847716fe 0xa5c4538a9f0556 0xafc147863d0ca2 0xcbc41a8103185e))) (q (q (w 0x84c14282870c32 0x120c2b083cd0432 0x236451a894f040a 0x2f44460866d0042) (w 0x120c10587bd0dc2 0x253c24185610ce2 0x28d45f3420b946a 0xa1a105c20b1242)) (q (w 0x86401082130406 0x167457d42878416 0xa1c1e3843f169e 0x15c0108213050a) (w 0x82c102821903e6 0x861058203179e 0xe6a101c4f11849 0x17c44d9428780ae))))) (q (q (q (q (w 0x2fa416581f0887f 0x253c102820b0432 0x1e2c55840218042 0x277c22641f1943a) (w 0xc1417a81bd173e 0x2302102c5c311ce 0x2364165820b8656 0x120e0da82b08433)) (q (w 0x1f2c4ee878316b1 0x186629487c30f92 0x1e7c52a83430c19 0x170c3c689dd12be) (w 0x8023c5c67d0bda 0x6f415449df836a 0x2a7e028839a946b 0x86257dc20b11b1))) (q (q (w 0x6d42a2421985b2 0x2d3e14982a89697 0x2d6626d85f70d61 0x153a5bfc6d30f2d) (w 0xdbc29c4bd19592 0x17cc30841bf837e 0x10f428e4be187f6 0x1c3c0ec86ce97d3)) (q (w 0x19fc24886909843 0x1a0417a8692985f 0x30c611189b28d03 0x182a619c67d14dd) (w 0x26ca61ac611044a 0x196c2a24c3784c2 0x182a61cc5bd0b72 0x257c2e4869107ae)))) (q (q (q (w 0x30ee3dd87a50f6a 0x30f619683270e25 0x82a5f3c21917cd 0x20d261fc8d90582) (w 0x310e2788c418676 0x250a61fc2cd187d 0x287c60181d30ee6 0xf342dd89390b5a)) (q (w 0x1ef438482190b7a 0x181c44587b50f02 0x196c05d45ad9222 0x28ec02d8939022e) (w 0x16fc15f81d303fe 0x2ee14e826d0b7a 0x7fc0dd81b71591 0x16fe47a85af0402))) (q (q (w 0x30e417d8bd51271 0x35401880331026 0x62c6124773818a 0x19b405d88d897ab) (w 0x2ee164888b01ee 0x9c0148c390b59 0x1d643b9811700e2 0x222c13687bd0dc2)) (q (w 0x13c409988ec8b5b 0xf4410e832f106a 0xb2405d85ad0267 0x229c33887bd0e12) (w 0x3dc10c894f187e 0x2f3a05dc8d917aa 0x252c35c86210876 0x842dc85bb0176)))))) (q (q (q (q (q (w 0x248457d8219129e 0x2ee497895117ce 0x204a046c08d02a9 0x1dce06785ad94a2) (w 0x74c4a1866b057d 0x1c2419381ff0b7e 0x8644a786710f7a 0x1fb45f884848b7f)) (q (w 0x45c02d85bf04d6 0x1d64059829d0ee6 0x62c07787b505fa 0x229c338832f106a) (w 0x222c10c894f187e 0xac40db887c8167 0x232242c8f50b5e 0x4e408b881300ca))) (q (q (w 0xd1c1968485018a 0xe425183c70426 0x3140328116811b 0x92c135887d0fda) (w 0x2cc01c808d04c6 0x1b843a088f50b5e 0x257c17e87210f7a 0x20d40c580ef0f6a)) (q (w 0x30fc4538671065e 0xb244458219129e 0x2345ec85ac811b 0x257c17e87210946) (w 0x20d40c580ef0f6a 0x30fc4538671065e 0xc9446c8219129e 0x84c10e80bb0d1a)))) (q (q (q (w 0x1d62046c92f187e 0x2f6410186f90266 0x3dc5288813032e 0x1a34192808d1242) (w 0x1c842518213043a 0x19c43da895f05fa 0x253c4978c3f114e 0x82c05d88d90432)) (q (w 0x132c5f1408d91b2 0x23bc4a740b38d7a 0x289c61f88a70432 0x230405988130196) (w 0x842dc86bd058a 0x2ee0cf8c3f114e 0x16c389824b0401 0x32406681170daa))) (q (q (w 0x23d42d780c5054a 0x253c33887bd0e12 0x3c462041338432 0x110c0358bbc8273) (w 0x2b2c36181170756 0x128c062851f0a3a 0xf1c435869511de 0x67c10c894f079a)) (q (w 0x764422420388e6 0x3141528133022e 0x253c33887bd0e12 0xcec60841338432) (w 0x87406a80cf0eb2 0x76609c847307a2 0x82e1d683a70a81 0x19a42a2863b08e9))))) (q (q (q (q (w 0x82c5de839b0052 0x21ac0da81bd1272 0x11cc2de85b9079a 0xa409989a88053) (w 0x1b840ec8acb022e 0x229c33887bd0272 0xa610c894f187e 0x204c01482d51115)) (q (w 0x80c18282f5060e 0x2f9c4908c430272 0x1ed44af82c51182 0x2ec4a8867d0ce2) (w 0x30fc453808d033e 0xa610c894f125e 0x2442046c1d30aa1 0x15a42b7894b1572))) (q (q (w 0x253c01085b90b76 0xa42b0892f0432 0x24845e38bce8043 0x250c2de85bb17ce) (w 0x253c01485610042 0x9ac47940218432 0x2ee313854c8053 0x1b3a099c5ed14de)) (q (w 0x93c2a6413981c6 0x122401041d9849a 0x7f2010c219129e 0x2d60de8529016a) (w 0x14fa101c29d0e3d 0x334367420b8cb6 0x86636a8c3c8427 0x87626184c915c9)))) (q (q (q (w 0x93e355867b0d61 0xf1e0de82fb0561 0x836186820d0e65 0xc3617c81c10561) (w 0x2ac21e6c6b9134d 0x10ec1d743d183ee 0x10bc46444858b22 0x175c2ce86248b5b)) (q (w 0xe0c0eb89b28b5f 0x16ee3a7870e8b73 0x2c4a2dec1ed0ab5 0xb0446345bf8032) (w 0x16dc2da87aa8cf7 0x62c0ce87dc8e3f 0x97612e870e8e67 0x1d3e0db82f90561))) (q (q (w 0x151a3acc2250401 0x1c440d24547836e 0x1dce0cb89a6834b 0x1fb63ff831d115d) (w 0x204e133825f0e1d 0x22e212ec26504b9 0xa840fe4265858a 0x1b3c387825d0492)) (q (w 0xbd45a7424982de 0x2b2412481fa906b 0x120c4d1424982de 0x175c28c86b905da) (w 0x211626587728907 0x2342435c18b0fe9 0xac2445c6b90d76 0x922181c1b70606)))))))) (q (q (q (q (q (q (q (w 0x76c2a842498526 0x2306323853c914f 0x236645c86b91185 0x73a47ac5870a79) (w 0x14b447a49118bc6 0x87e010821e91eb 0xc52490c02113d1 0x8450843158042)) (q (w 0xc3e010830e925f 0x8da49cc02112c5 0x843dc42378042 0x250e0108a128f73) (w 0x9f2004c0210011 0x84007427d8042 0x4e0108012801f 0x2c8a4a5c021167d))) (q (q (w 0x844f6494f8042 0xaee01082ba92a3 0x22c216bc02105ad 0x8441248b18042) (w 0x258e0108b2c904b 0x972010c0211205 0x5bc36782a10666 0xa8600487b084bb)) (q (w 0xc2a367c26d0c25 0x4c3d3430b8da6 0x26a645889038012 0x24009800f0f59) (w 0x1e42d2849c93d3 0x4c00782a093db 0x2400987168543 0x284e29485369423)))) (q (q (q (w 0x2b72558c62b0551 0xc043fd458d8b1a 0x2ac655886949573 0x202a47bc07911ed) (w 0x14ea435c9d310d6 0x3543d749d38b86 0x65c4004add819e 0x3c00a4afb833e)) (q (w 0x124a00ac0090026 0x3c50844938cfe 0x240a508ca8f0cff 0x39c3654903801e) (w 0x1eba591c18b1627 0xa8207fc0f901fe 0xaa2596c4ed09e6 0x10ac2904b3f8452))) (q (q (w 0x28bc10f45218d72 0x1b0c35c88de945f 0x2ef62fa860c969f 0x2e3606480cd1719) (w 0xd525e3c4290c09 0xb9c2ab4bcf9296 0x10bc1b983b097ab 0x2f9e197883897c7)) (q (w 0x29525d3c6b5174d 0x3b4480496b92d6 0x130c44c40ed81ce 0x10b421b88989823) (w 0x30e62208524984b 0x2dda61fc4f31131 0x17fc3104c418256 0x310e35c8b788bff))))) (q (q (q (q (w 0x87a546c5ed1519 0xdfc2354c458bc6 0x28e651c8a56988f 0xfa42928a250a35) (w 0x23ac35183c1078a 0x2ef61258bbc944b 0x150c29f80331641 0x312625c8b149643)) (q (w 0x4a548c5c91521 0x1832625c4c30992 0x24ba1fec61307fa 0x132c6094c4d86f2) (w 0x7d4240898a9827 0x30462648c109317 0x313e2ec83710a81 0xa82268c49509a1))) (q (q (w 0x1502628c4c1098e 0x71e2d081c706ea 0x150a2d0c42f1131 0x26ca629c6350c82) (w 0x240262ac4b90952 0x2dfc2e84c57853a 0x23dc49089ec96ff 0x10c431248f78876)) (q (w 0x316e2178ae498b3 0x1b5a62ec47f1199 0x226236bc3850706 0x226262fc4c1098e) (w 0x2a3c28f8b750982 0x2a3c48a4c61922a 0x13b444c4c639266 0x9c45c44c6596ea)))) (q (q (q (w 0x24cc0c58c609713 0x31846318c6498c3 0x3186499818b122a 0x1a8a5f2cbe50f51) (w 0x196c2f083711182 0xb84113820c9183 0x89e16588bc841b 0xdbc632c9dd07b9)) (q (w 0xb1c15687550e3a 0x319e14881bd0a52 0x7f22a3c1bb0a8d 0x6f41a482c704ba) (w 0x165433c425d83b6 0x22f45fb88b498d3 0x22d42cf88ba98d7 0x1dfc3848c6498db))) (q (q (w 0x14a40de85370f12 0x13044d44c658522 0x26a628f852316ea 0x21f2637c4ed1205) (w 0x27543e04c718606 0x167c33c4c738562 0x2a7654e815298eb 0x87a27cc5fb09f1)) (q (w 0x64440e4c7785d6 0x19bc2b3898298f3 0xdd411c81ce98f7 0x175c07086d10a7e) (w 0x15b42b988db119a 0x19cc4c182db05a6 0x18fc2b086550cde 0x235463d88d30c82)))))) (q (q (q (q (q (w 0x17ec3114c7b8cc6 0xd54175894a8c47 0xde418d863285d7 0x14f429f80351006) (w 0x14b432d85d70b0e 0x14f44888542806b 0x1a448048038cb6 0x14e029855a9223)) (q (w 0xdc401084290c49 0x14fc29e86871296 0x218432d8c0e8043 0x6b40d9883f0af6) (w 0x2aa45c348618ac2 0x2e1e560887e9553 0x38441e86470041 0x24a2010c5d70cb6))) (q (q (w 0x2512607c9310aea 0xf7263ec8870b02 0x1e043838791037e 0x6f4294872b0e5a) (w 0x1f6c0994c7f8522 0x27744b281329903 0x4fc03f807c8267 0x1fe5ea855a80fb)) (q (w 0x19ac15f81e918ed 0x320e32d893c98ef 0xec2010c59d0041 0x10ec2d74c8580b6) (w 0x7d4430886c8b5f 0x3c3b748618b02 0x24da643c0130012 0x1ee2644c93b0ad2)))) (q (q (q (w 0x252a645c61d0bfa 0xe2c27c4c8d907a 0x13042638ae489f3 0x28661b88a18991f) (w 0x87a311c4290c45 0x22c44c4c918bba 0x2ca40a88155024a 0x244603889109927)) (q (w 0x87a5ddc5fb1775 0xcac45a4baf975e 0x284e2b38a12992b 0x14fa64bc3850a9d) (w 0x190407083510472 0x1acc2eb865b0c7e 0x131435540e18b36 0xa4c5e842398d0e))) (q (q (w 0x29f25e8c62f052a 0x1d7a64cc6b1064e 0x2e5a3afc15517b2 0xb2c4614b978b0e) (w 0x319e2b38c669937 0x326a64ec7a10c19 0xb2c64a4c9f8656 0x19543318c691943)) (q (w 0x2a1e5438b9e98d3 0x2a3c4cd84ed0cfd 0x328e26581851826 0x9223d1c1d30f45) (w 0x1c0438e82ad052a 0x31163448c448493 0x178e35585e3175d 0x2ebe2f084cd0d45))))) (q (q (q (q (w 0x22e4410818b1351 0x329619788209353 0x147c4cd890309da 0x1ffc2658197175e) (w 0x26a2653c6551172 0xafa4d4c8b9151e 0x2e6c45e47a38f46 0x2cb25cdc5eb0bda)) (q (w 0x2dd4628851f151e 0x23ae1f488ea965b 0x1aa2654c1970a49 0x311618a86a7188a) (w 0x2f2a475c8eb0d45 0xcac1134cab8522 0x10fe2f7843e995b 0x7c408485b91501))) (q (q (w 0x9b417c82ef087e 0x21c1fb4a818a52 0x17841b884cd0866 0x32c60db82a8995f) (w 0xa2a659c24302a5 0x914034815d0152 0x324c045886902a6 0x143c27984ed1132)) (q (w 0x12820aec4cb0316 0x91444c8c93028a 0x1474145842f084e 0x18f463b815d17d2) (w 0x62c4388a0f0c76 0x20920a2c4cb01de 0x180a122c66b1622 0x156c0f48b67182a)))) (q (q (q (w 0x45a145c66b0aaa 0x31de1c883a710d2 0x14f42a186a10ebd 0xa2c1c88c7710d2) (w 0x162c296865b01de 0x150a3afc4cb0316 0x1c41ba81170062 0x4c276851c98ef)) (q (w 0x200c4808371074a 0xa2c1c8838b18ee 0x162c296865b01de 0x266c597428b8316) (w 0x65c2658c630d4e 0x17043d14b2f9266 0x191c3278527141e 0x2c423d1c65b0c82))) (q (q (w 0x127c22a4b118cd6 0x19a458440c18182 0x127e2ce8c4e88ab 0x301a27cc59109f1) (w 0x159c47d4b098cae 0x215e35c885691f7 0x2fa2422c6b91089 0x19545d34c07833a)) (q (w 0x313e32b8c74974f 0x16ba631c6bf1741 0x16445dd45af8d72 0x2ebe32d8bae9777) (w 0x2a2a583c225160d 0x15c45e94c758ad2 0x1e2e2b1878a97a7 0x3112601c57d1805))))))) (q (q (q (q (q (q (w 0x16c45484c458cb6 0x1b5e1ad86d69523 0x218a21fc5b3087d 0x159c0f848638b5e) (w 0x31962b38c6483e3 0xf72543c563150d 0x15b430c43dd837a 0xd6e1ad85b88c33)) (q (w 0x29422dcc65b0bc5 0x159c63f45e3860e 0x16e618a85b894a3 0x31fe32a86b517ed) (w 0x220a649c18b16e9 0x15cc4a24cb588fa 0x1a246484cb78b06 0x324618a86a70d52))) (q (q (w 0xb2c65cc32b1171 0x92265ec47d1977 0x25940dfc781037e 0x92629481bd0faa) (w 0x2fe265fc2cb1171 0x18fc62986a706d2 0x28425fcc6550cf2 0xcac4ff4a1196ea)) (q (w 0x2a3c63789a89983 0x20844d4c18b16ea 0xb2c35a832b065e 0x1a1c2608a2498df) (w 0x28460c58a10944b 0x224a661c32b10ed 0x11f46374cc58656 0x11fc1658c95197a)))) (q (q (q (w 0x325619588ba98df 0x2fe24d4c1571351 0xab415581b505da 0x23425fcc9bf0eba) (w 0x1c1c1ee4cbd85b2 0x11a44534cc793ba 0x76c395878d057a 0x2fe62f68bf91993)) (q (w 0xb2c665c2d9115d 0x260463388d4999b 0x32f463f8ccd05b2 0x2252666c47d18de) (w 0x33366378ccd05b2 0x3334667c2d91199 0x236a666c47f18de 0x2254070829117f2))) (q (q (w 0x260463d88d311aa 0x332c224867905b2 0x195423e86b70596 0x2fe616c88d281c3) (w 0x32f463f80e10b3e 0x31bc6668ccf08fa 0x38616d82d308fe 0xafa637c3eb0d45)) (q (w 0x30fa63dc63f0c96 0x191c3554c3f89da 0x333603483b498ff 0x22555caab145d) (w 0x250a668c42f084e 0x10d4319861b0bfa 0x2e5c29e81cd06f2 0x1ae432e85870a5a))))) (q (q (q (q (w 0x31845f346338bae 0xec232ec9330d72 0x271c08988690722 0x192c122494387da) (w 0x21c44a1814502ba 0x30fc28784cb0316 0x17043ec824e82bb 0x17b45708a870f22)) (q (w 0x4946598a2e848b 0xe4402c80970472 0x240444c806903da 0x1474591842f084e) (w 0x744122894702ba 0xbec40b84cb17b2 0x9b41a0887105da 0x6f4298818b12a6))) (q (q (w 0x18a02cc88f1156 0x1b3c05087c7003a 0x1c2c37385c7045e 0x1040f186fb0dfe) (w 0x1e945708a1f0402 0x1c8c4ee87070f0a 0xac4193832d0e3a 0x15dc0de826d1396)) (q (w 0x277402081be80c7 0x2b8429481f10f1a 0x7440a289470bda 0x18dc34f869d17b2) (w 0xbe417d8059102e 0x6f42bb806305da 0xd0448a894d0a62 0x254c13688ab01ba)))) (q (q (q (w 0x1660c588c5111e 0xafc0a5825502bd 0x1514320864f0f46 0x22404581cf104a) (w 0x30fc2f0837107ee 0x132c32d88710a1e 0x58a031c88f0ada 0x109c44c8097824a)) (q (w 0x18c050c51d085e 0x1d7c26589470bda 0x194a031c18b12a6 0x13040b180c112de) (w 0x19ac145850d0d36 0x6fe32d818b0a5a 0x1f5c0e9878f0aa1 0x8be355824f18f6))) (q (q (w 0x4cc4df804118e1 0x1062b687370e72 0xb940af8091171d 0x8bc10b823f043e) (w 0x13cc2f0837107ee 0x21c4286850f187e 0x2da2117c9470cb6 0x301c0b284c1098e)) (q (w 0x5d43f88077045e 0x17b42b68041068e 0xbec19681bf128e 0x16449e8063102e) (w 0x23fc4a6818b18c2 0x3741a08933122a 0x223c4a9826d1156 0x11a42318be7118a)))))) (q (q (q (q (q (w 0x11f423f865d08ce 0xae416e404181c2 0x1061a080e10082 0x231202cc2c11189) (w 0x916160823f8656 0x7ba020c0e10082 0x164427c862304a2 0x11fc23e865c84a3)) (q (w 0x18dc0a2428b81c2 0x147461f815d1286 0x576265818b01de 0x1a1c0928a9d0289) (w 0x57421784271132 0x272a0a2c4cb0316 0x25417d87f102ea 0x132c62f8165102e))) (q (q (w 0x7440a2415d8a1a 0x5160c580ef17b2 0x45c12c81471349 0x8041bf805b0abe) (w 0x193c356870708d6 0x2c440f4871d0e46 0x51417683150562 0x254c2bb853110e2)) (q (w 0x3bc44788ab037a 0xafa0e8c66b0316 0xdfc0e9806d18ae 0x11ac50f88f9187e) (w 0x1ab43838bf1180e 0x5d438e87230fe2 0x205c17d89cb0562 0x2454224866b03a2)))) (q (q (q (w 0x5740de826d0682 0x3bc0c5847f18c2 0x24cc44789531156 0x11aa0e8c0e108fa) (w 0x18ac1ad82ad0d9a 0x17141248a6f15fe 0x7c454381dd0b8e 0xc9c0e889470bda)) (q (w 0x10423f894d0892 0xa2c4a9857704da 0x38444788ab037a 0xcac07088c517ce) (w 0x5760ae888e8083 0x17b454085c5150d 0xbec40b8145128e 0xd0447f894d05da))) (q (q (w 0x254c2bb853104da 0x74644788ab037a 0xac43578b7b0e45 0x57428e841703a2) (w 0x254c2bb826d01de 0x135444788ab037a 0x139441c818b09be 0x139441c8c61047e)) (q (w 0x24cc23f89150082 0xb0414580e108fa 0x4f2020c0e1047e 0x1fc40ba83470dde) (w 0x58c0b28119012a 0x576251850d18be 0x4cc4df81dd18e1 0x7462b687370e72))))) (q (q (q (q (w 0x8bc61f837f1765 0x1fc403b843d180e 0x5740e8834702ea 0x6fc4a385ed0ada) (w 0x18c40b82fb065a 0x25340c58c6101de 0xd04499891511fe 0x22ac447895304da)) (q (w 0x11f423f846317ce 0x384020893d0516 0x28626580a083a3 0x105c0ba8be50c21) (w 0x301c28e856d0fe2 0x1abc0df815d128e 0x3bc050881705f6 0x139441c818b18c2))) (q (q (w 0x245423181d109aa 0x9b423e893308fe 0x24f4447828b12a6 0xb7407088ab0082) (w 0x912020c0e10682 0x2372020c04101c2 0x38402080a1858a 0x6fe19d88c482bb)) (q (w 0x1af4630883902ba 0x11f4499804111ba 0x20e2020c0e108fe 0x2314630815d8676) (w 0x11fc23e80410592 0xb2411f41d181c2 0x24cc0e886bd11ba 0x106070804108fa)))) (q (q (q (w 0x3861c881eb14e5 0xb2c23e8cb91979 0x74423e893283a3 0x7a6035811683a3) (w 0x2fdc16c8c691199 0x13fa117c6550d6a 0x269c4d48249944a 0x266c28f8501116a)) (q (w 0x1de2145c4cb032e 0x4c18e835b8656 0x28944fd8009001e 0x266c23189a7151e) (w 0xaf2233c4cb032e 0x76c12ec25d01c6 0x324066829114a2 0x242c44d890d0ace))) (q (q (w 0x11fc0628467121e 0x269c651824888cf 0x8bc145846710fe 0x132c0cb851f1336) (w 0xb2c32a86b508c6 0x32c3ff422f88fe 0x32c44d42499126 0x32c407428b900e)) (q (w 0x32c40644679146 0x32c40044699142 0x92416c832b112a 0x204412e446b8596) (w 0x324066829114a2 0x159c0ed847f0196 0x137e19d881e84bb 0xcac12e8777165a)))))))))) (q (w 0x119c16582490a02 0x1ad423f828b17ee 0x25f212ec4690caa 0x8bc12e87fb0196) (w 0x3212117c1d10082 0x25d86fe 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(15,51177306242105847302383458256748167174),(16,633901773564567404400195633314),(20,299612923976687449788758859793),(26,5192923329041010089927335659077800),(32,139096274690068),(41,74357498236005667501695111),(44,136351589531702),(49,1575594755742178822021648797541661858093871777352709505072),(54,923348437818286213),(62,3166850113202627106908418604445470220431294481),(63,74357793388417197140197542),(65,8117414157133615865989),(70,13208620918393929523270),(71,66800826099900788803485832),(75,8191340745017036873878),(80,136351723749440),(87,1035950524204638342),(89,1139540463197888669),(90,589428548463732511108972005697780283940902),(93,13208422760010325221414),(95,41875671944170399535920279178701938843),(96,14363025563),(105,968373436358566035),(108,1491011),(112,9187519006128850985095),(118,1116980128896811128),(127,8264965591174996852832),(132,111225344864159681416273961),(141,1013430327111630998),(142,37783101322570959992520752),(148,8080475631340185878675),(151,127008023060627),(153,15237519568823500128294),(154,1139534415682830529),(156,119989097627488584571437060),(160,837758051981418645),(162,105736374182215097813452222667402910559611140645223221676578414712),(166,7416347802642181816360),(174,136350046027831),(183,67),(187,106389051217826614903808017),(208,9445746396615688069265),(209,51177427936563469212387987540404125700),(210,262474119626695511910847709250),(211,218259904036963),(212,224307217989731),(213,138554573168781),(223,136351656640543),(226,111225344864161882050388047),(227,1062975419631083653),(231,810742502202318980),(232,15033368663),(236,1612345848116297775),(239,11437445226701466550279),(240,262460819745340580137078677510),(241,10847144912193109417990),(244,720658413684662405),(247,819750800968704134),(248,33249260523574189116170278),(249,1035923583082487942),(257,63475357754257671850197139),(258,37783101291044110716018729),(261,9335115478367811158180),(262,37480611406061045184503836),(265,14647012061239258005510),(267,864795044384989340),(268,32038969482763569033428996),(270,8302030241949530955840),(271,102266259734690),(275,136904633532470),(279,76473745596093685019115607),(282,76473782561672966145056988),(283,633901471333153050184327495884),(284,9335151509363181977757),(287,136351656640577),(288,8744747577974843482260),(290,136351589531713),(292,819754098697355285),(295,945862663575195233759448121438),(296,633898146418074599845939970182),(302,936859236565573641),(306,123158255108150),(314,277330607695589446404865884176),(318,869296994543485073),(323,1035941177416278183),(324,999908529421934727),(325,900818891990171669),(326,123160269340830),(336,981897982156111924),(339,1866112920293351043608965686657036),(343,15643401961846073491485),(346,1008928925903593630),(349,75264155684704446714396840),(355,10957829906074121445417),(363,75264155698215245596508328),(371,131957435981998),(372,15385134050509878386741),(373,42540367064263657393655012620493906077),(385,11363433064927097757716),(389,262462633392378466706752110620),(390,11363649248705133256724),(391,869298643609600157),(394,1139514621251829917),(396,309521886228302928163606331430),(420,3800484172986658979881),(423,257522055762161382530610438152),(424,604186074354943536044875022504),(425,1157531217173840008),(427,1013430876397371487),(428,1108007568822427798),(429,864771401797632055),(430,1612420614974136387),(431,1139543210634780829),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(444,112163609419908),(445,125357748953220),(446,125358017388676),(448,108202698242201285311119367),(451,12027664488512367419398),(458,122060220784775),(460,963883583378350214),(461,1035941177416278150),(462,1035945575865442438),(465,7933032307332180639879),(479,15053020595190753755202),(481,923326993851793540),(483,93091014645392451370721300),(484,932334193106534532),(486,9335137992517053128864),(487,986377388634980484),(488,886398317425758372751909134373),(489,119860593524899),(492,20771479608898944531284343423091736617),(494,7261835529744121302002566739337220),(510,13577312604388730724400),(512,13208332683068297371689),(516,8191295734859353546902),(528,111225344864159680946511889),(543,279808000370424893023302664236),(550,886396201694690895436865437737),(553,8744801651410163278022),(554,1071983720276877513),(564,1026919681556774933),(565,136901278531605),(569,122060220711062),(572,1013428127551529110),(577,6247608628430823146992894694826004),(578,8892371098750475092164),(585,126035128804232467466305562),(590,8892375602350102446216),(591,1085493418036633764),(603,1711436584387518493),(616,1008928926910218396),(620,1720443784515035223),(623,98966650150964),(638,13208364209366676987945),(652,9335137994716412084412),(656,76473450434700800018735264),(661,13208413748962578186278),(663,15436906723),(666,123709488226439),(672,1062977070777794724),(675,2150098843603716500108249126813702),(681,131404995559591),(684,8560316181430479790216),(686,1035953266741813289),(710,9003051565391419875492),(715,60150036978055297937506438),(720,74961702832839809687953528),(726,72543851193610551338541168),(727,9335137994716411928752),(732,5132068668962635871980456785469597),(733,262474118076966323544475885574),(734,74357498236005667501957255),(735,10920940888539839766533),(744,13429734148748914294828),(745,13429788193594314162220),(746,13429788191944442740780),(753,229256563433501),(754,1080994217999302828),(755,1135039063399170220),(756,1135037413527748780),(767,77380144848943670346776751),(768,131957436235982),(769,131957436039342),(770,131407076245678),(772,1139547611097530583),(775,905311496099233927),(779,74357424408490929508958408),(780,115154353777909426801123369),(793,626470506182461410583694975138),(829,138550612820022),(831,981897982156013608),(832,1711436585125765173),(834,9445746396615218036881),(837,138555311210682),(852,1153060608667254972),(854,3383639),(859,1157564209166024768),(869,8191075032089131925651),(872,9187541525778134745284),(873,1751958533056086060),(874,1823994134176776196),(875,262474421489161483201370275844),(876,8560226109437798129797),(877,15385147558008749203476),(878,169882935853116),(879,3514653),(880,3547445),(881,15237506058024618049606),(882,1008926177124515936),(884,3318029),(886,3318043),(888,2531613),(889,4295393320),(890,3547421),(891,3318049),(892,122060220588179),(894,11363649242107862130708),(898,13614165527149926449160),(899,3481897),(900,3547433),(901,1769972931565568044),(902,121509458256037),(903,1783483730447679532),(904,14942340130748496445506),(905,1819512527466643500),(906,1842030525603495980),(907,756685010740740136),(908,8302034753246612496544),(911,227056332455986),(912,208915598639164),(915,115154169283443240294711316),(916,3383607),(919,3547447),(920,968387732626989206),(921,123705862897680),(925,4464580475937112850464),(928,3547457),(929,3252551),(931,3318087),(932,3318097),(933,968374537145335958),(934,13171443669380897210376),(935,11363487112520941248532),(936,13208413752811003355174),(937,12950091770787864870978),(938,257522057164172478927826354196),(939,1878068121400131634),(940,89464532510089730620424200),(941,80273342496875),(942,3416405),(944,3514709),(945,8523395679379461947524),(946,886458763716739087168616841238),(947,1085493419378811013),(948,936859236700815493),(949,1026900988382969956),(951,900800198816596040),(953,9445818456959310438557),(954,3514721),(955,810736450055700532),(956,864771401797632064),(957,1134987379439861884),(958,1080944183911415920),(960,3416421),(961,3449189),(962,3481957),(963,1607835650009628692),(965,13245325257006199382081),(967,3449191),(968,3481959),(972,307042076661112988414421516332),(974,963850593599782998),(978,3481969),(979,819735405523927094),(981,1860053722890649650),(982,1035908187637710950),(983,1008886589873487968),(984,810728206269186100),(987,3121529),(988,1139516821281816738),(991,1387163114612752404),(992,881506399244266231986032812052),(994,1387176309222187028),(995,107598382910851808959569961),(998,15790975927630359339028),(1000,5030607103040759198264794079887496),(1001,4612194981816907989030),(1010,8855301925678172479529),(1011,32039854985043497655394348),(1014,9334903781686459678748),(1019,9187550532977523703905),(1020,126034354072493372836585513),(1025,626467786025566774630070681732),(1026,1085494518890438791),(1033,14610330271413866733609),(1043,711649014467035166),(1050,1387177408666705956),(1054,9445872508951535780027),(1056,13208377720165559099433),(1058,1139543211977023645),(1060,31133566403654604560826376),(1062,1134992872366907445),(1063,1139534415481462938),(1064,1026930674324283433),(1065,1026940575633997924),(1067,9335137996365679403184),(1069,4612194975767178092576),(1071,9445872500153832145056),(1072,1139500324043431977),(1073,76473450466227645402628272),(1075,1153054010859307153),(1076,1116979029250982008),(1077,88517128732700),(1079,15053020599040051101762),(1086,51177427936563469212387987541813526534),(1093,1157564208629153856),(1100,1117012568181407864),(1107,108202919607636518030991401),(1112,1013429776953188487),(1113,8892362091551219843205),(1120,77380587552798586611278025),(1124,1080983771162443888),(1125,11843372695856515293204),(1132,9482765964655509372982),(1136,14020088513049064284205),(1137,4611978781543446609949),(1139,4612194980714644938793),(1141,633901773896676373164203933905),(1142,122060220711095),(1143,4464580473187998277652),(1144,1135012671898681519),(1145,36573843258872980180303901),(1146,9003096605238333579460),(1147,9445818456958035108000),(1148,98966516703367),(1149,13134545706772720951337),(1150,1080990366486618164),(1152,1116972980930379896),(1153,981897982156128310),(1154,1026930674324349033),(1160,1117003218305491064),(1168,9445746390018014355616),(1175,623995533130310267332200071364),(1180,8301953676905360367766),(1189,1085473625552068770),(1191,65894390187793823386845316),(1192,1031448024156020871),(1196,8855473083358559150134),(1197,15034138745),(1198,279807698323500494243930701892),(1199,3416445),(1200,544759509646406076895413289100),(1201,1013429776952729733),(1202,3383679),(1203,3137917),(1204,83021986971678),(1205,13614260143428863828028),(1206,37783101313563761341857872),(1207,981885336094474395),(1208,105561169854504),(1209,8744567407048492089396),(1210,1157562001754161216),(1211,9445872512251077689564),(1212,13577348635934461657136),(1213,13208364209916567396422),(1215,1035937876733272169),(1216,16710631464),(1217,8053588008),(1218,106113677393950),(1219,9445818456959444811977),(1220,1080989268317249641),(1221,11342110772),(1222,3121461),(1223,111225640025578959729721392),(1224,74357498236005668642955430),(1225,2629941),(1226,15827743316089871400992),(1227,1040449725517078678),(1228,210015110414430),(1229,1153045214430617760),(1230,1108009217821393055),(1231,1873533183140954144),(1232,999917328266346631),(1233,77380587570812985120686244),(1235,9445818456959310438560),(1237,210014103650355),(1238,131407076188334),(1239,10957861432924002074662),(1240,9445872508951536042172),(1241,262470492037476332793191841836),(1242,7933005284632488460420),(1243,1108020212937572502),(1244,8412616117600708796470),(1245,1080990362527146085),(1246,1044947826982305928),(1247,3416373),(1248,7181090856),(1249,11342381110),(1250,9445872508950931939516),(1251,594282856124500891624589729940),(1252,13208765030283403345958),(1253,279804976653788186213557207060),(1254,963858837386477632),(1255,1108003719122149526),(1256,88521222914112),(1257,107599010140684363212816420),(1258,1153060607592603709),(1259,3449209),(1260,1108003719927611575),(1261,1013428126947205270),(1262,3383655),(1263,10921215642752396894216),(1264,77380587593335931865440464),(1265,19932323944),(1266,9445872500154973159629),(1267,720662262109593736),(1268,1035947774888738918),(1269,9224371956933029240979),(1270,1085491218744901801),(1271,1035937873579024425),(1272,1391681012522254396),(1273,37783433282875301464145940),(1274,136903560527958),(1275,905311496099233937),(1276,16711860310),(1277,5192923328738667914020240177209492),(1278,208915598770236),(1279,16710549556),(1280,136902620020790),(1281,136902620225601),(1282,109963377385526),(1283,109964048474176),(1284,16711745633),(1285,208915598770267),(1286,1387141674270367780),(1287,76473782561670216627486877),(1288,633901772974222054443910946856),(1289,13134568225872583925796),(1290,13614165527149926465572),(1291,1139531116677685405),(1292,76473561146694288360972489),(1293,89464347903039054343880721),(1294,89464348029142593159110694),(1296,208915598770268),(1297,107598124629397786098835497),(1299,1153027619291398205),(1300,8855464076159572877366),(1301,37783433354935644281241632),(1302,9445602263833211363488),(1304,1026930678417629238),(1305,14020088513049064480837),(1306,11363649245956354228265),(1307,66497856896837421320347788),(1308,7708197100478707265419444872773700),(1309,89464680070542517336350758),(1310,77380144799411770892746909),(1311,563016480854868028),(1312,4949482415780776796520441406890021),(1313,8302025743298779676831),(1314,819740900598718518),(1315,1396146124611698710),(1316,131951999451191),(1317,89464237222577360865640456),(1318,62870636653085369849487502),(1319,1711436584052031539),(1320,11474338740137988890665),(1321,7674566190327676371077),(1322,14020088513050473963580),(1323,14020088513050473963612),(1324,1616859344019447902),(1325,14020088513050473570349),(1326,9298023808193998979227),(1327,113260906021007),(1328,11806208974137992675345),(1329,37783101313563761341874224),(1330,36876406948852788856479785),(1331,8302025743298712887456),(1332,810733703222796349),(1333,9445818456959444811983),(1334,124523971655826516107239465),(1335,1720442135448969310),(1336,3137895),(1337,1121523316177813670),(1338,9076811512392852299974),(1339,1108009218089869510),(1340,118210789040275),(1341,4612231016111485132841),(1342,33551491928950896100589612),(1343,208915598376989),(1345,279807698323500495343442247728),(1346,4612194981816908087334),(1347,34156213174254881670037540),(1348,4464607518978239905830),(1349,13577312604388730921008),(1350,13208422761659592663110),(1351,9445872500153832251552),(1352,309519165997544756919495245870),(1353,9445818456959444705440),(1354,9445746393866908729503),(1355,9445818456958974943392),(1356,9445746390018416705693),(1357,9445746396066401747101),(1359,1035941177416278159),(1360,9076843046387410083975),(1361,206716307120231),(1362,8892371100950437871782),(1363,122060220711071),(1364,1080989266169765993),(1365,549697367230418014353709252753),(1366,5030552625516973389041000359534712),(1367,1711436586065297437),(1368,114859316620739711664037924),(1369,8560329696077853819015),(1370,1080943079768596521),(1371,1032535084037082625523725967380),(1372,6198808639032118452264),(1373,9076870068535266418886),(1374,900819991636017217),(1375,9297978754048064987190),(1376,1080973869852729385),(1377,9261364533069014925476),(1378,9298185943824139755625),(1379,500916249433740747871160036878566971506754),(1380,2150190453584585897409895756611588),(1381,999917325514866823),(1382,123314603042287727034376258),(1383,1130538760830238870),(1384,1040455223410417811),(1385,11806425149670160670752),(1386,7932901679850289528979),(1387,1117018059497611305),(1388,1040455223679312073),(1389,108202698242202934377373737),(1390,1008892638194090080),(1391,9150589481488032718968),(1392,1612350795918647366),(1393,7261716721353962852075719434764389),(1394,981897982156210240),(1395,11437229051169969717255),(1396,62871559003799854209179781),(1397,999917328266420359),(1398,107599010140684363347304516),(1399,9335178535360133824573),(1400,1711436585461653564),(1401,1711436584052072507),(1402,1711436585461653596),(1403,74961333834901890245099640),(1404,10921215642751927107592),(1405,123705863176220),(1406,1603340298196131876),(1407,210014103625815),(1408,13208337187768711176199),(1409,1013428127148531847),(1410,13134568226422474448964),(1411,37480832969660160073408558),(1412,140754200355045),(1413,14020088513050137993261),(1414,14020088513049668231213),(1415,108312969494662),(1416,1040432131183337622),(1417,999887088878067859),(1418,262472003526792244406432153644),(1419,9076766458802244731039),(1420,118207567093831),(1421,118210788319255),(1422,1108007568553697430),(1423,118203875909655),(1424,73753035317191153793925269),(1426,981902380337037398),(1427,968389382095954055),(1428,9335169515514481582200),(1429,1720497661390233703),(1431,5192923331157109704927624041332808),(1432,8560329699926614810760),(1433,8892371093253386739848),(1434,9150670547930928717944),(1435,633901773896676373163666931885),(1436,136352864600161),(1437,14942340134597927993410),(1438,8228216242957416915008),(1439,11363685274753373192237),(1440,1135007168165814326),(1441,206716307120169),(1442,8560226111637156855941),(1443,1040453574143320214),(1444,8560316181430479683716),(1445,9003074083391570214949),(1446,609136625549358428175966994566),(1447,1157557610485874752),(1448,594281344819665938696702656648),(1449,1044949476249747589),(1450,8560316185279173566662),(1451,89464348038150891925479460),(1452,1720442134777831503),(1453,999917328266616967),(1454,8486529194685113376822),(1455,68916446482413364322566276),(1456,73753035317191154398240964),(1457,66498484090639526938181777),(1458,72845455265533977341075596),(1459,131957436063918),(1461,12027664488512367419431),(1462,14020088513050138124341),(1463,122608969900183),(1464,981886983952621719),(1465,9445746397715132653728),(1466,9445746389468392456351),(1467,8302021209459294158998),(1468,9445872513900143747292),(1470,1932094823180304404),(1471,277331515939669825596911108140),(1472,8892375604549394137252),(1473,77380144830940816776732848),(1474,1108007568553951415),(1475,8855337967673156640840),(1476,111225344855152483302383633),(1477,7785431311700773118084),(1478,262463237744585288282276012038),(1480,549707643542606596470253682822),(1481,8855193826645483528232),(1482,756691059061342248),(1483,9003096605238333579428),(1484,1121526065091354820),(1485,75264081699513687138377782),(1486,77380144848956865694474416),(1487,13134590746619634556964),(1488,9445818456959444656288),(1489,8412679160296561352741),(1490,4612194980714980483113),(1491,9335178538108174434461),(1492,2941237),(1493,8892402627796626940069),(1494,8449631216137508806790),(1495,9445872513899338244253),(1496,1153045214564941983),(1498,11363649243207575085076),(1499,1040449725517054102),(1500,1153045214430625985),(1501,9076883578784056991945),(1502,1657386792527921199),(1503,4462669916623847844076646281920645),(1504,13909394532861196697679),(1505,1067476821644779680),(1506,8302025743298712903840),(1507,8892407130296810021038),(1508,614079015092353729869428998292),(1509,1387144422915194909),(1510,14362935417),(1511,77380144655277889844166816),(1512,487301963811353665401371977905545115148292),(1513,89464975227449398050234376),(1514,609139043437913678974176051366),(1515,9445746397715132317841),(1516,8117414157133615906949),(1517,27918278760),(1518,1387141674136125469),(1519,1008926177124515961),(1520,13577312602189103489072),(1521,8301958181607116439685),(1523,136350046027841),(1524,8302034753246343725201),(1525,2924853),(1526,1108003719927685270),(1527,8117414155483744403489),(1528,905310946343420049),(1529,36875853429412795251048468),(1530,1153058410180968679),(1531,1153058410180960457),(1532,136904499298368),(1533,75566940623001156505231541),(1534,1108007568553951367),(1535,9187518998432538239112),(1536,14130701413602044952646),(1537,13134545706773056495657),(1538,1153058410181042407),(1539,1013431976714641553),(1540,999917328669073543),(1541,15089914069593136472110),(1542,9187577559523157352663),(1543,8855464099249048592480),(1544,9150598491985956544632),(1545,9445872500154972758173),(1546,8302025739450421870751),(1547,819750800968704151),(1548,2150190453584401461496005454520324),(1549,1387141674270367764),(1550,11363487112521276694548),(1551,8560257636834548449415),(1552,17613609726801645310645872814238875652),(1553,8560329692229227577479),(1554,9150598490336890331256),(1555,58336574457153459776979076),(1556,4464607518978239905862),(1557,138003609215111),(1558,24093073512),(1559,1711436585126060123),(1560,2150158270771006118243477641109550),(1561,1720443784716410974),(1562,13577312605488242360365),(1563,18777495598732707710884520403124232236),(1564,9445818456959310102673),(1565,113945870734198511432958029),(1566,222108462882860),(1567,9150598493085333971064),(1568,8302021209459294126227),(1569,9335178533710396661980),(1570,77380587539282836839481501),(1571,12618469214426065682454),(1572,2535563672460207005706293258600492),(1573,1013431426018943123),(1574,5111771407403501709985382984646788),(1575,1153058410315161801),(1576,9335065932723052249140),(1577,1112516666678870180),(1578,309517049787010571166598676524),(1580,77380144848956864352297136),(1581,68010121075104613750276160),(1582,109964048392256),(1583,9335169517714511872120),(1584,77380587624817691030454344),(1585,9187564039927510933664),(1586,32644797613767974375989252),(1587,3800484172986658922516),(1589,77380440032863346020122678),(1590,9187527987482803634230),(1591,77380587633871627314897093),(1592,51177427936563469212387985891740778502),(1593,484613270966177413922415724968892382347284),(1594,13577348635934797389872),(1595,604184865318429932429323190405),(1596,8301904120267162320926),(1598,8855473075661977755750),(1599,9335151509363719110844),(1600,130577196896100666317717542),(1601,1139547061609234532),(1603,981897982156275784),(1604,8855473108647326589028),(1605,42540427911505465924779328036943560866),(1606,633901773564567400001813487778),(1607,9335065932723052347456),(1608,633901773675301922482066571421),(1609,1153045213558153375),(1610,125356540198977),(1611,108202698242201286250643463),(1612,7748182557097831983063236356874284),(1613,136905304703030),(1614,15348200036564627947568),(1615,136905304703041),(1616,136902620020801),(1618,100066161860662),(1619,42540427933792315529928726371310682140),(1620,1153045214430625949),(1621,1387144423049437213),(1622,136904633532481),(1623,9335083938325132976273),(1624,11363464594523139973161),(1626,123156577312808),(1627,1080990361453142057),(1628,123157516910657),(1629,136904230830145),(1631,136904230830134),(1632,16710639668),(1633,100066832949288),(1634,100067638255668),(1635,8621046651157975999391358970568708),(1636,1029999361982862476944028876841),(1637,136901411995702),(1638,1044949476249747591),(1639,136902620020800),(1640,1013429776953188485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695455,get4 s2695455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb2117c2d3045d 0xcac46a4467994e 0x171619d882289f3 0x119c1958ae509da) (w 0x266c16581370a02 0x65c54782d90a3e 0x132c627863f174e 0xcac4c144678d6a)) (q (w 0x22d41958cce8c47 0x11fc23582cb08ce 0xb4c0e8822f0082 0x119e19788dc845f) (w 0x20e44fd846b863a 0x132c2928c610876 0x192e2808197122a 0x1c4480829d1621))) (q (q (w 0x51408b860f062a 0x65c265887101de 0x23ea0a2c6bd108a 0x45c4a3805b0e9a) (w 0x22ac0de80ef028a 0x9b456b8197127a 0x254c44786bd11ba 0xcbc41c82dd108a)) (q (w 0x245432586bd11ba 0x32c40b847f08ba 0x74402080c51156 0xcec02c4145845e) (w 0x11fc63080599072 0x8bc0a281d10a02 0x91612288dc8c97 0x7440a2864b0d7a)))) (q (q (q (w 0x11fc6304145845e 0x192e11781d10a02 0x205c23f846b165d 0x140402088ab0196) (w 0x20e40a2865b03a2 0x162235c22f0c96 0x166117846b0c96 0x237413680ef00c5)) (q (w 0x1ae44a9888f0d7a 0x24545f386bd05ba 0x22ac065881708fe 0x1af446e81450082) (w 0x91411781d100b2 0x74411780590d7a 0x1663598c048083 0x1040fa86231385))) (q (q (w 0x18e428887e8083 0x15744428565110d 0x220c2b8892a828b 0x15a42b8888c83a3) (w 0x18c2bc8884845f 0x2e4c5c3406390a2 0x218441f42459582 0xd161a287c488d7)) (q (w 0x188e1d283e506f1 0x102325c4271829 0x26ec644465d8902 0x22a42b488a28d37) (w 0x26fc3c08c728d3b 0x70c0d1469f837a 0x2ada357c30d0562 0x15dc64e86cd937e))))) (q (q (q (q (w 0x1bec01e81e28d9f 0xbbc17c824d0e16 0xbbe374871283c7 0xc74648827906a9) (w 0x13cc04a81648dcf 0x1bbe14982aa8dd3 0x1bf237dcbd514e5 0x9ac10046ff8dc2)) (q (w 0x1d7e4f580128e9b 0x1e8e13682710fbd 0x2a23e2c26f1435 0x38c57340918122) (w 0x2a419985468153 0xbb43fc40e38522 0x196c5cb454786d2 0xb6416988948fbf))) (q (q (w 0x177411986208fdb 0x22bc17d87fe8bbb 0x1b842df86fc9023 0x319450987890e12) (w 0x76c1488567037a 0x20961b487c68b7f 0x17fa430cbeb0561 0xc4618887b91296)) (q (w 0x146a2ffc4290769 0xf4c1b2490b884e 0x244c2b6890c9287 0x15ac443497d996e) (w 0x15ae4be888d10fe 0x2d201ac6330069 0x23da05ac70903b6 0x2bf405a4633833e)))) (q (q (q (w 0x1843a640b5837a 0x284c0fb87508e9b 0xc6c18b835083ef 0x175c5bc89b10c8e) (w 0x9ee13d821e8637 0xcac45c80ff057d 0x31d42f681f681ff 0x1ecc4ee87b50f02)) (q (w 0xac20fbc7bb0f4a 0x76c0994751818a 0x17bc1c1897a91ef 0x26962c583b68707) (w 0x4e24d4c5ed15fd 0xdfc2a840df81be 0x230c2bf88b48273 0x23542b288d29377))) (q (q (w 0x234c2bc88cc8acb 0x20362bc880c9387 0x27ae46a856f1199 0x226a4fdc00906c9) (w 0x235250dc8a30ade 0x21e250fc8db0ad2 0x31437e4a2598f2 0x29ce0ce851c945f)) (q (w 0x22540c26918e9 0x2fa254ec4290862 0x2cfc63a41998332 0x237217cc26905f2) (w 0x267a55bc6b30d76 0x3dc4cb499f8ff2 0xe342cc855a95cf 0x2c8e3db867095fb)))))) (q (q (q (q (q (w 0x2cb64528b6d11ad 0x16d42d985711511 0x13c419788329513 0x25042b88c289067) (w 0x20cc239837f071a 0x1224245892d121e 0x16cc16289c111ae 0xb2c4a680f70b6a)) (q (w 0x17ec55d45b3917e 0x20ce31d84708b6b 0x243e136856d1505 0x15522d9c5b3123d) (w 0x18145d549c18b2a 0x2aee10783c10862 0x2252597c32f1075 0xb4c59fc2d91982))) (q (q (w 0x2dee0ea8c2096d3 0x102627984090a39 0x22dc60c856d192d 0x1934296899d117a) (w 0x6ec23083690a86 0x1d3c3178631036a 0xcb45e582b118e2 0x1f343e787610dc2)) (q (w 0x178c12487210f1a 0x1ffc45f816f097a 0x230c4268ba51176 0x238a5c3c877118e) (w 0x9b45c3882102da 0x231c45c86bf1186 0x19cc19588770ffe 0xb2c33b867505b6)))) (q (q (q (w 0x3292339cb6905a6 0x3dc15f46758656 0x1ba60ce86e8970f 0x155c2aa805703dd) (w 0xaac4c6869680af 0x1a5e18380cb097a 0x24ba29dc5770a75 0x4b25c7c6350c82)) (q (w 0x56405e82e50286 0x8f40a080368287 0xeac1b182110486 0x11c45fe85e5074a) (w 0x1a9c35486350cb6 0xde05e81590286 0x2ec20a0c32b116d 0x86c09641598982))) (q (q (w 0xc8a01bc0bd006e 0x2cdc17285430566 0xe941d486a711d6 0x11d423986350c82) (w 0xf14227884f006e 0x146c21d81590d0e 0xde260851f032e 0xdc05ec32f1055)) (q (w 0x84632e81590682 0x140409a80371399 0x197410884c10a3e 0x11cc005839a806f) (w 0x4b61728143025a 0x185a0a1cbfd0735 0x4b609686a70c6a 0x3dc2458abd1199))))) (q (q (q (q (w 0x213c096866906b2 0x65c09a8159089e 0x130434383cb0a3e 0x4d601b8bcd006e) (w 0x17042df82d31139 0x1a8c45b8881123a 0x195416582db00b2 0x84662189251236)) (q (w 0x4b4334810b06b1 0x110c108844f109e 0x4d40cb819d006e 0x1a1c1e283cb0cba) (w 0x564260851b0a3e 0xa60ba8028806f 0xda040c2ef0101 0x104492412d89d6))) (q (q (w 0x4d61c484708083 0x2c120acc4ef1215 0x15845ed42118f02 0x4d627781348437) (w 0xbb43dc824700f9 0xace1a686a88487 0xe34292845310c6 0x254c4a38915166a)) (q (w 0x24f456b85670afa 0x2262172c5610d7a 0x160c48a88c102b2 0xb9432d831b12a6) (w 0x5662b0888f0d7a 0x11ac122803512fd 0x13bc5b940358d7a 0xd844a78484848b)))) (q (q (q (w 0x4c00488c913d2 0xacc42b42e5801e 0x2a3c460893b0bb6 0x15c42bd82e5098e) (w 0xace2b086bd0b02 0x2c92177c66d13b1 0x19342af43238cba 0x20a21a6c66908e2)) (q (w 0x110e24588b50676 0x2122229c64d08e1 0x110c455446b837a 0x100c007839a8abf) (w 0x185e2458c868bcb 0x1304263884f98be 0x254c3e287f090af 0x24522b5c56b0886))) (q (q (w 0x1cb4383856b0886 0x15ae14881db057a 0x15ae2b58443128d 0x15ae2b584431305) (w 0x157c2b584431189 0xb141a08857152e 0x11cc07880dd05b2 0x67c35e85230bca)) (q (w 0x215a221c4c70982 0x157e16c844309de 0xa2a2b5c2d910ad 0x1cac4df8c1b0916) (w 0x90a145c291057a 0x32c0b582ab0de2 0x253440b87f11072 0x90e17682910516))))))) (q (q (q (q (q (q (w 0x2314145c48b1169 0x1cae245889a8de3 0x1bc412187c59156 0x74c60b8a2d01b2) (w 0x101c06e80f1069a 0x13bc1c9852308e6 0xb642af856b07f2 0xb1435e84a30996)) (q (w 0x268c2344243833e 0x5451a83e907ca 0xaa406581b50ff6 0xbb418e82911836) (w 0x5442f8616802b 0x266c33887bd0dc2 0xd403140158d7a 0xb640ac4015802a))) (q (q (w 0x1af40cf851f09d6 0x268c38389de806b 0xd3c155893d0e46 0x254c40b826f0196) (w 0xf9403082ed063a 0x245442f843507d2 0xd444788990fe2 0x2ee416c8291002a)) (q (w 0x67c28f84eb1336 0xb6416286f10d7a 0xb6412187c5002b 0x210c1508437006b) (w 0x147c275899b1772 0x209a0acc6bd033e 0x4c48182438676 0x5421b8963001e)))) (q (q (q (w 0x266c27584f102b2 0x67c1628bb90a3e 0x10b442b40158d7a 0x148c277884e82b3) (w 0x131c35e82d9033e 0xd34221434f8982 0x6bc1e98403080e 0xb642858159006a)) (q (w 0xd3c00a84c1098e 0x13bc5eb4015802a 0x561668014806b 0x20ca0acc63512ed) (w 0xb5400a434f8c6a 0x110e4ce8242802b 0x76c47b8b1b0579 0x1cbc22186690f5a))) (q (q (w 0xa4433887bd0f66 0xb3433f82a10566 0xb1448188c905aa 0xd944a782d91132) (w 0x24007801307a6 0x54122812d151e 0x90a159c6bd033e 0xacc5d0844389e2)) (q (w 0x24009800f1206 0x4b400a8a8f048a 0x5616286bd033e 0x1a8a159c63f159d) (w 0x5661598159136e 0x11cc23b849b09f5 0x172c2e1801e88d3 0xbfc1788b14803f))))) (q (q (q (q (w 0x142e36486a88937 0x1e043c783d10a6d 0x17b453187d50fae 0xf462e185291866) (w 0xefa2afc3051961 0x3f406144a7894e 0x11c22b5c451053a 0x191632286178ca2)) (q (w 0x1c1e1b1836508e1 0xb2c3e2c32b0f4d 0x213e16c87791067 0x233a42bc65d116d) (w 0x1e6c2ea48638902 0x16242a145d58e2a 0x23ae5a582b09183 0xe340d781b30ab5))) (q (q (w 0x3012485c8590cd2 0x130c1e9493b8d7e 0xe1c3a1870e92ef 0x284c11281fa92ff) (w 0x1e043de87090372 0x4441941b98f6a 0x21c43bc800d000e 0x20ce0088007001a)) (q (w 0x1f7a37dc5890df5 0x122c3b747df8bae 0x25de26489768edf 0x242a3a9c75309d1) (w 0x120442c49b78902 0x20ce2408832939b 0x2e1a1adc35b0f4d 0x6c40d789d98cda)))) (q (q (q (w 0x3400880070f3a 0x132438c41b186b6 0x1c41981b086b7 0x84a0d8c011001a) (w 0x52406d42138192 0x2741cd8bf1180e 0x5940b18473081e 0x34003801109e2)) (q (w 0x103c0b2409d842a 0xa8c2a4809c8e33 0x624231800712d2 0x122442e881b0362) (w 0x100c1cd409d8676 0x27604e89cc9037 0x21c4419c2d90361 0x159c1e8409d813a))) (q (q (w 0x1e9c16281b087a3 0x274008800d000e 0x2741668842813b 0x198c03f409d8362) (w 0x6bc04e88650b2a 0x240203fc2150366 0x181c03f82158912 0x215400680070022)) (q (w 0x2dac2a5407f890e 0x29ec38b48558a9a 0x3400381b105aa 0x162c4db48718022) (w 0x1ed44af8a20936f 0x1c746638722939b 0xb1c0fe49df8522 0x6460c88a94945b)))))) (q (q (q (q (q (w 0x147a37dc6630df5 0x25ac3064a7b87ce 0x170c2b185ed0cfa 0x2af6240890092d7) (w 0x3400880071066 0x2c1616681b0959f 0x1dba57ec66915f9 0x44003800d136e)) (q (w 0x26dc438876a936f 0x27400a886510e6 0x2c143d8807f10ba 0x20cc4808acf0f3a) (w 0x1fe0068011000e 0x6c2438c66d162d 0x10f4521407f80fe 0x26de0818aaa90e7))) (q (q (w 0x1f124edc0f113b5 0x25a423b47c58cda 0xd941b187c5065e 0x1e9a3e2c46300fe) (w 0x118c07b89690676 0x209c4ed8bde92d3 0x19943d389010676 0xd941b184770cda)) (q (w 0x1fc1e183cf0792 0x95c301482792d2 0x21522aac55b0aaa 0x15b447b47438e86) (w 0x1cbc3c88c8090ab 0x16545a6472d8e5a 0x209c2408b248f23 0x1fc1e783c30792)))) (q (q (q (w 0x167c32b892e92d3 0x1de45d288531557 0x181c4b4889905b2 0xf241b083cf06ce) (w 0x214e346807f0786 0x214c3bdc3230ef5 0xf3c1e183c9104e 0x9bc309485380fe)) (q (w 0x27364e68670960b 0xf241e78853190d 0xeca429c07f0786 0x25a444c85a700f2) (w 0xd8c1b088530e2e 0xf0c1e483cf190e 0x262c59245a780fe 0xf0c1e483cf104e))) (q (q (w 0x156a429c5a700fe 0x74c0ed87ad0b2a 0x198c3c8498b86ce 0x277442087ad1637) (w 0xae433e8a570f86 0x1dac429871706c6 0x1a344b488991556 0xf0c1e483cf190e)) (q (w 0x181c1b3807f06c2 0x2cdc16187a6966f 0xf241e789691132 0x169c3d8807f0786) (w 0x262c3e987ac92d3 0x1de43d3879104da 0xd8c31f82cf0586 0x2aac3b585a70f62))))) (q (q (q (q (w 0xd8430383670d1a 0xf3c64388530e2e 0xb0e03f83c30792 0x1a3455587d30ed5) (w 0xf0c1e483cf190e 0x181c1b3807f06c2 0x9b41678ae4966f 0x1e444c587ad166e)) (q (w 0x169c3d8836306ce 0xf2464388530e2e 0x1e9c03f83cf0786 0x99c199830a8f23) (w 0x1f4c542878b04be 0x198c3d681db1082 0x169c3ad87a70f22 0x2aac3b588530e2e))) (q (q (w 0x12f430383670d1a 0xf0c1e483cf190e 0x97e4b4807f06c2 0xb0c12f866717f5) (w 0x1ec403f836506ce 0x209c5928abd0b4e 0x1fc1e183c9079e 0xf241e788270ef6)) (q (w 0x2af212fc07f0786 0x209c592825f0cb2 0x1fc1e783c30792 0x2c9212fc5a70f62) (w 0xf0c1e4882708fe 0x97e12f807f079e 0xbdc1848bbd1365 0x2ff2161c4bf095a)))) (q (q (q (w 0x2d8449742f789d6 0x2f842f989988613 0x1b0c22081a086cf 0x2f041618a548343) (w 0x257c2e1867d1442 0xb0e3dd87a50f6a 0x3a607480f30f39 0x242079c52903b1)) (q (w 0xe2c5aa406780ce 0x293c51a41d98b2a 0x29821e4c9bf12be 0x257c558444182f6) (w 0xe4c2da44ad937e 0x16d60ed8a468b4f 0x11ca333c4f506b1 0x2d32206c40d0822))) (q (q (w 0xe4c53a405380a6 0xbd45bd475b8cd2 0x1dee136873a8ed7 0x5523c8c17f1625) (w 0xd1a3d6c14f14ba 0xd62180c30102ea 0x1afc28d482789d6 0x14b446048538856)) (q (w 0xe3424248c18cae 0x24be2d18608890b 0xd8a4b4c6551905 0xe7205cc0310172) (w 0x262e0018071134a 0x31624d2c0770939 0x3ac23b4a478bbe 0x11162028444949f)))))))) (q (q (q (q (q (q (q (w 0x253e4a783890011 0x15541e0840703b1 0xf9c15049c19382 0x11ca52ec495080a) (w 0x266c28d810b0806 0x19444ce4a6189de 0xf142648bbe94eb 0x2aae197881e950b)) (q (w 0x11e2558c0d5022d 0x315255ec2450216 0x67461c4b138be6 0x3d407587b0966f) (w 0x2d2e3c58ae08f63 0xdfc4e7c9cf057d 0x2d862a6854b03a6 0x2d923a1c7430e1d))) (q (q (w 0x3ec3834b658872 0xa82080c7630202 0x13ac383c42b086a 0x22aa5b5c51f0a4a) (w 0x276a5b9cb3f0902 0x15c444e88a706fe 0x21d45a187b313ba 0x2c744384b87903e)) (q (w 0x19b41bf855103a6 0x2e1c44989db0206 0x23f42b8889d103e 0x259461984d513ba) (w 0x22ac43a8b430f66 0x2c7645488a3167e 0x2a444d98b0b18e9 0xcf419a84e109ce)))) (q (q (q (w 0x25943d28c33163a 0x1ecc3dd8c3b12be 0x225c33e8b430f6a 0x21d42b88b73114a) (w 0x22ac45488fd1146 0x544564b0b967e 0x2c2e5b9889d1616 0x186e30d82790c09)) (q (w 0x122c44d843b173a 0x2a5c25186910b82 0x1ed44af877716d6 0x14041a0867d0ce2) (w 0x2c2c36188750ae2 0x22ac4518b73113a 0x32343124b1d967e 0xc6c628842b0622))) (q (q (w 0x2c7445689730cb6 0x14c458586070d86 0xcd462a43119086 0x91c1ff831b8ea6) (w 0x1814247899912f6 0x187421587070bd6 0x17042e685cf0c4a 0x225c17686950d26)) (q (w 0x257c33e8501114a 0x1ecc4b289dd0f6a 0x173645188ad0ce2 0x1734361819f06a9) (w 0x227400a86c31142 0x21d42b8831116e6 0xd5659f88ab1146 0x17e4030803f12fd))))) (q (q (q (q (w 0x10045e981b90a56 0xb1444981db09fa 0xa0c4a587e105be 0x1c244ee835504b6) (w 0x210c33887bd0f66 0x21d42b88b73114a 0x22ac18888a11146 0xb14449403f967e)) (q (w 0x19c43d989dd1082 0xc44450803f1152 0x22ac45188750ae2 0x8845cf403f967e) (w 0x18920dcc5c718ea 0xdfc45342218c36 0x2fe06080be85bf 0x3232060c4311705))) (q (q (w 0x30a13cc2790f72 0x19a42d3429f853e 0xd562ec88f48623 0x1006081866d08f5) (w 0x14ae50d843b0d39 0x109c2d3c489113d 0x19b45c245cd8e56 0x173462885a68b9f)) (q (w 0x186e240889c8b9b 0x1f862138ad90541 0x169c295861b0e56 0x71c450452b87ce) (w 0xe3424b8470838f 0x1734267866914ba 0xf9c240889d0fc2 0x137c44944cf8e56)))) (q (q (q (w 0x252e2e787e193b6 0x17042e181c7007d 0x207c194896d112a 0x22a445187b101e2) (w 0x19c416188a0807f 0xea401f8359171e 0x173c449894b074a 0xa8426184970ffa)) (q (w 0x226c5d084271152 0x1454240848b113a 0x225c244889f0a26 0x29742518417114a) (w 0x14ac2e688ad07ce 0x2cfc455403f899e 0x3c41ac403f807e 0x108c0bb41c78cca))) (q (q (w 0x77e58081de82ef 0x227c59f84891155 0x9e635d82788543 0x156a24bc0f117e1) (w 0xe34296858b04ae 0x95e30086030cd2 0x290a267c4f11555 0x1a41d845138316)) (q (w 0xec41f68c6e8a2b 0x2e2a236c63b08da 0xf0415a452b80e2 0xdcc04483f6856b) (w 0xc462c383108113 0x26da048c0650121 0xfc28f455b8302 0xe5c5db403f8a46)))))) (q (q (q (q (q (w 0x18065348a3e8b9b 0x2c2108c2110f41 0x229a141c19b0506 0x28da3d8c8f71632) (w 0x9de13b827d061e 0x17b42b182110c19 0x1406a8a848423 0x3d4307427d832e)) (q (w 0xbc1f78378861f 0x30f41f087108ffb 0x2664349869509c6 0x1b844b287cf15fe) (w 0x7a388c67d0e3a 0x1a5434c862703be 0x1cbc370895f13ba 0x1ef43da87b3018e))) (q (q (w 0xa442b4867111de 0x10cc033401f860e 0xafc52f815e80cf 0x2c5a063c29b0246) (w 0x11cc328837f011a 0x16f2046c10308ea 0x24920efc66b0722 0x97c3be429b88fa)) (q (w 0x19ac1cb85bc84bf 0xe4603f886c857f 0xada2dec48b1225 0x72632f81c9063e) (w 0x21fa18fc2ed15a5 0x122c46646278916 0x1df632e88808d33 0x22aa3f2cab50fc9)))) (q (q (q (w 0x12a424948978c36 0x9ac18044938896 0x97c2c883b28603 0xeda44dc36306c2) (w 0x1c343ef48a18862 0x82a386c5d711ea 0x6cc0d685d70b3a 0x258a03fc07f10da)) (q (w 0x13ac29141b3904e 0x9de13b80b08417 0x162117c22f18f9 0x3dc07440598caa) (w 0x2e60d680b881d3 0x20a0d6c4f5038d 0x196c50c40838326 0x18ce3618632838f))) (q (q (w 0x21ca17bc44f05ed 0x167406047df831e 0x21b62288a4e8183 0x1752010c6bb0041) (w 0x1454245d58b62 0x406334810090e7 0x1bea1eec29107b9 0xf4c17246fb8a5a)) (q (w 0x7661e081d885cb 0x2d21e9c6bb0dcd 0x15d416140b58ace 0x11b6324846c8587) (w 0x270203ec16b00f9 0x19b45b0416b8cc6 0x22d42b788bc8dcf 0x6ac12087ac8adf))))) (q (q (q (q (w 0x1b0c0cf8ba08483 0x23d62d88b2c914b 0x147247bc37106a9 0x4a24a5c50110d6) (w 0x12544d34129853a 0x1b0c4b1c19f114a 0x1056215841492e7 0x4844bfc00904bd)) (q (w 0x6943ab49b7824a 0x122448441a58e3e 0x2b641b882e48e3f 0x181c2a484850622) (w 0xd9417787a685cb 0x177c1fb42ef86c6 0x218c46e47578116 0x270612581fa90c7))) (q (q (w 0x28662c583750a85 0x286e07580f50f5d 0x19a4296858b1321 0x19e04380669323) (w 0x277c00d80190ea9 0x76c1638a0d03fa 0x660de85290522 0x2a5200dc59b1819)) (q (w 0x24324efc4f114f6 0xcbc4184a378916 0x29762ea860a949f 0x29a621684ef0a39) (w 0x235253dc65d1239 0x20c418e8a85865e 0x147c4f484f110be 0x4b426581971336)))) (q (q (q (w 0x2bfe53d86b51557 0x30ac238842f0735 0x192431f83c10a36 0x2aae5558a7a9603) (w 0x2a1655586bd1509 0x14744f4840313b5 0x2a144188185142e 0x27a2201ca7b0996)) (q (w 0x29ec20184ef09d6 0x29ec2788a4e8807 0x27a655586bd11aa 0x20c40c2835b146d) (w 0x251c20189e9150a 0x5fc04b440395fe 0x27a62d18c0c812f 0x293e28f83e70a45))) (q (q (w 0x231a0a1c143069d 0x237c53dc2cb0656 0x18b45be4a8585b2 0x2aae0388ab08c5b) (w 0x2bfe1d783eb16a9 0x2a2a585c9210939 0x27743b24a8b8ada 0x1d963de87b30e5e)) (q (w 0x128258bc35b129d 0x245a250c1250986 0x76c0f84b198916 0x2a142408956963b) (w 0xf040018c4c965b 0x2d862968555169a 0xe721ccc3991699 0x5a439d439d8b22))))))) (q (q (q (q (q (q (w 0xcac16688de96d7 0xc9c3a1467b8cf6 0x2dce22587e68e87 0x17c62f881d70a99) (w 0x2a6213dc28104f5 0x195c00d4281830a 0x50e31d81428037 0x165a039c0731689)) (q (w 0x165e239838f00ee 0x282a54cc6c71611 0x17463cd83bf0ba2 0x23b61c984ef11d9) (w 0x28fa5a2c2c51129 0xe343954b838946 0x2d142678473170b 0x22ac44f889701ee))) (q (q (w 0x2cfc4558489167e 0x2aec4f681ce899f 0x167424f83710ece 0x2cfc55188aa913f) (w 0x23f404649ed9146 0x22ac2b4860709e2 0x19b426788a3167e 0x27b43d985a713ba)) (q (w 0x2cfc26788ab112e 0x1caa4f6c32f103e 0x2cfc4558843162e 0x18040c589db104e) (w 0x1ae428e88ad0946 0x209c0c5803f0e0e 0x207c07788ab0542 0x19b44f688a9065e)))) (q (q (q (w 0x7a2300cb3f112e 0x13c42d341e981aa 0x2cfc45588970c02 0x21d22d3c32f103e) (w 0x22ac2d385710592 0x133e26788a3167e 0x2d122d3c6bb179d 0x225466284cf899e)) (q (w 0x227427884de8c03 0xfc26788930902 0x1ddc59f88ab0d86 0xa8428086010682) (w 0xb740378ab0807f 0x1f82037c0f10202 0x22ac30d82a1099e 0x2cfc44b4101967e))) (q (q (w 0x137e07881168543 0x22ac0808b850541 0x229c37942a1967e 0x19c419587b313ba) (w 0x4041bf84cf1126 0xa8434e88fd1146 0xfe59f88ab007e 0x540788719191d)) (q (w 0xa862078a9e8203 0x2702267c6b913c1 0x16ba0eac1d50e12 0xc1c60d460184f2) (w 0x131c592461b8196 0xc5c01f469d8982 0x1c1e1ed8a32862f 0xb7238cc6b913c9))))) (q (q (q (q (w 0x97a03ac11700ea 0x2a34537472b8b9a 0x1f862e187c68eef 0x249a2e6c0f50b99) (w 0xb3c01f481f965a 0x149427585ac859f 0xbaa2d6c2450a3e 0x2382175c63d0c6e)) (q (w 0x1272421c55f131a 0x10ec49080af009a 0x18945e3861c815f 0x224e18388ee90eb) (w 0x254a250c4ed0941 0x97a44ac2d90912 0x1456097838d0a2a 0x150a44bcb730f55))) (q (q (w 0x1a412f489d8ac2 0x2922451caab022e 0x2922454c82701e2 0x1a6c47748ab93be) (w 0x20545c780cb060e 0x130c45483a9074a 0x16b445588c90416 0x82e4aa8389071a)) (q (w 0x205430d830713e1 0x27c21d2c4a30986 0x186c2d6c307097a 0x2aac067825e8d37) (w 0x19c43b280dd06a6 0xb54446822f03b6 0x20521a9c94506fe 0x14741d583530d36)))) (q (q (q (w 0xe340cf84eb074a 0xd4e00a8955071e 0x29221d2c67d0d35 0xe9440a835b09e2) (w 0x19f41058353129e 0x67c1c8801512aa 0x1204491420b9262 0x276c524420b8416)) (q (w 0x24c410584811246 0x244c16c8953112a 0xb36166803e8417 0x104c0af420b8416) (w 0x3f412f435382c6 0xb144614413820a 0x2c8c4fe420b8416 0x16441c68b528ecb))) (q (q (w 0x9fe13f8a46912b 0x1c424e839d17c5 0xe761b983c10006 0x1492454c9cd124d) (w 0x202224ac523092a 0x209c4a748ab8902 0x3f633680fd14f2 0x242a456c4eb130d)) (q (w 0x120448e48c98b22 0x1a0634089b291c3 0xc144fe82290561 0xcd419e89b28453) (w 0x11ee4a7847a866b 0x22e2477c4811235 0xf043018c0d090e 0x8f402b86d106f2)))))) (q (q (q (q (q (w 0x2c8401881cf041e 0x195c33182d7116a 0x2a621bcc5890a5a 0x12c425648fd85b2) (w 0x14fc26c81b50faa 0x22bc17e88fd0c2a 0x22e43fb85eb05b2 0x2c242c4852d0cae)) (q (w 0x12b6463803f116e 0x2d9c0f78ccd16c1 0x198c02b86fb05ce 0x1afc2c4852d0cae) (w 0x2fc0a941ef9612 0xf141f88bc309fe 0xd440d585e70782 0x65c0f7820f11e2))) (q (q (w 0x1afc36088af0ce6 0x195c33184ad0a02 0xb6c58485890a5a 0x54e15189fe817f) (w 0x1fdc45c40bf817e 0x162429686bf0c2a 0x83c30180568357 0x14fc1f681ab0bce)) (q (w 0xe4c58486571182 0x14b42c48003169a 0x12b605f82db0cc6 0x72c1a881ab0df5) (w 0x2c2425681cd0cae 0x16240018b4d0aa6 0x136616d86630a5a 0x9bc03087050c19)))) (q (q (q (w 0x94c12c80ab0fc6 0x9c0da85eb09b2 0x230c2c185c1005a 0x2fc16b88b510ee) (w 0x2c240d585e707d2 0xb6c32b81cb06a2 0x12b40e6852d0b12 0x28ac5f786728157)) (q (w 0x1b0445788f104da 0x1fdc02b88b90cfa 0x230c2f383f10156 0xfc1a885c10356) (w 0x7340e58031005a 0x14b432b8663095a 0xb6c43b8b090b12 0x2b446524031918e))) (q (q (w 0x7ac36087a7115e 0x1fdc02b85571172 0x2c242c4852d0cc6 0x15e01882db017e) (w 0xd440cb8c4b0481 0x14043d3820f0ce6 0x1b1c1c9839705ce 0x14b432b866316c2)) (q (w 0xc416b8b090b12 0xb6c05f837900ae 0x332c30381530682 0x15e50288b88063) (w 0xb5c01888c30d7e 0xc616d8b09017e 0xb6c42b82d71409 0xc458486b51172))))) (q (q (q (q (w 0x2ae02a81648063 0xc205fc5e706a1 0x1ad409640318596 0x6ae1bb800882a7) (w 0x14920e5c62b16d9 0xd448184c7086e 0x132c35441cd833a 0x1f1c17688110b82)) (q (w 0x80438187810ff2 0x54c0e687e300c2 0x31ac5188057037a 0x15dc2a486770b2a) (w 0x2e94463865504da 0x21dc46182d9115e 0xc445d89ff05b6 0x156424b8ca480af))) (q (q (w 0x22e4502838d00ee 0x231c32a8bf50d6a 0x21dc16c88af174a 0x18601888bb13fe) (w 0x11c423b810d16a1 0x198c15d838d0c9a 0x1ad445c8061140a 0x231c32a805717ea)) (q (w 0xb644ff88af174a 0x22ec46182db10ee 0x193402940578062 0xe4c277875b08e6) (w 0x19f43938a5680c3 0x15e02b88b6839b 0xb644ff8ba5115d 0x22ec02b865d165a)))) (q (q (q (w 0xb6c43b88c30062 0x72c15540578596 0x40c0d9851c8397 0x13c460941b389e2) (w 0x90632e880883d7 0x80216bc4130e55 0x1c0c5698a3b03c6 0x9b42bb81bd0e72)) (q (w 0x1324261800883c7 0xbf436e83c685cf 0x1964457803f0492 0xc445d8bf705b2) (w 0x15c35f87ff097a 0x1c943168a228493 0x32c15782b10f0a 0xabe25e81bd060e))) (q (q (w 0xb9a1a8c43b1615 0x148c28f87ff0856 0x22d45188b6f055e 0x2d34086810b06a2) (w 0xb4c01f893b0c72 0x1afc01882cb1176 0xc33180570b1e 0x195449d437783ea)) (q (w 0xdde02b8377150a 0xddc16582db10ed 0xe645b78a9286ef 0x1541b1835101d6) (w 0x42c49d863900a6 0x198c42382db021a 0xddc02b86bf0b1e 0x240a02ac2cb197e))))))))) (q (q (q (q (q (q (q (q (w 0x92465484c30992 0x1afc018843b03b2 0x16454282db10ee 0x42e65f80570596) (w 0x240c21a84c91951 0x1ffc45b8061104e 0x22d451882af08fe 0x16401f8a850216)) (q (w 0x22ec16d82d310ee 0x32fc35f80550596 0x15c2c780310cc6 0x240a02cc48700ab) (w 0x3292030c4290862 0x3ec3d3410b89ea 0x2a843d340498092 0x12423b864d08a2))) (q (q (w 0x2ccc44a81d909f6 0xc4331810b00c2 0x22bc02a85010b1e 0x22d445b838d05b2) (w 0x2cca018c05700b2 0x14c57e8061040e 0x11cc238864d089e 0x198c45b838d0062)) (q (w 0x16445a80570b1e 0xc6165805508fa 0x274a024c47d119d 0x1560de86fd17d6) (w 0x170c3c0895f1471 0x16652d868080af 0x204a030c0f504bd 0x292c50e805d0426)))) (q (q (q (w 0x1b842af883516f6 0x32406687890e12 0x3642e180550a76 0x6f41b582910572) (w 0x20d45c6405d8afa 0x1b840ea80a90abe 0x1f1c02a87890e5e 0xa442e182b901b2)) (q (w 0x40428f40a9837a 0x3ee0c589db09e2 0x3ec080c65d119d 0x2df207dc8d10d6e) (w 0x28d45f987250a66 0x200418380cb0d2e 0x316a085c4a3043a 0x42c28f852509da))) (q (q (w 0x317464987ed0522 0x19f40c580310892 0x42e43c8b0911a6 0x37c58a8c4702d5) (w 0xdbc1b6870f0a4e 0x2a418286ad0f56 0x14c42bb88e714da 0x112433e82b901b2)) (q (w 0x2a601882910b2a 0x73c58d83c11315 0x2fc21783711182 0x14b40f7820f01c2) (w 0xfc05488d30cae 0xc415c859505a6 0x236c467887911ae 0x233c08586bf18ba))))) (q (q (q (q (w 0x234c0d58b988153 0x2b9446d805d1786 0xe4c3bc893b119a 0x1fb431d838d072e) (w 0x6b44ed8ad109e2 0x3ec54280a9133a 0x235c46888230316 0xccc19c833b10f2)) (q (w 0xb6c01886630656 0x1f1419140a985b2 0x131c004800f0026 0x1860308762817f) (w 0xae406c83050ed5 0x3ac3b140e18552 0x11f4054406180c2 0x1934086847681f7))) (q (q (w 0x198c15d838d17fe 0x233c50380310572 0x3ee16d80a901f6 0x1712024c0490151) (w 0xe343268471167a 0x3ec15c86630576 0x12601882db0092 0x12446684870151)) (q (w 0x2a607887308093 0x242024c2d90091 0x2a845594091830e 0x124195803081f7) (w 0x12626689608063 0x42e1738c4b06c5 0x2b92086ccd116a5 0x27ea0b5c42f084e)))) (q (q (q (w 0x61e21784271162 0x22420eac0091285 0x7be43c81d99572 0x130c103c00f12fd) (w 0x81a124c4c91896 0x14c23942078026 0x1a1c191405388a6 0xaee3e58a548553)) (q (w 0xb4e26284cd040d 0x81a02ac57700a9 0x38415e42e7885e 0x386148872f0dc2) (w 0x2aba1a8c2f50d29 0x259c5784377860e 0x13c448d43799866 0xb4401f4399905e))) (q (q (w 0x83c2f48b9c85a3 0x2d5411b89ad04a6 0x1ad433c42378876 0x14a44ae44538caa) (w 0x22ec51485630bda 0x2a1a256c8c3117a 0x70613485c70382 0x19fa134c66514ed)) (q (w 0x149428f842f09d6 0xcec40e44d9848a 0x3c4291c87709f7 0x1224441453b81ee) (w 0x154e2b18aec8a7f 0x26022abc96715e9 0x70c3aa45598682 0x120444041c386de)))))) (q (q (q (q (q (w 0x15642c4c88f0afb 0x10ec0c884fa8b1f 0xb1443b858f0d86 0x1564447853f09f7) (w 0x16561c480a88b1f 0xe8a061c63d0185 0x158402943a38712 0x95c2088669071a)) (q (w 0x223c554822f08aa 0x1c5a029c58f0ab2 0x20fc209847b08a2 0xf2c02982bf16a6) (w 0x95c20884070782 0xe3433484550a5a 0x163c2b08aa9045e 0x432029c559111e))) (q (q (w 0xc444742bf95b2 0xcac43c4413910e 0x223c338822f0b1e 0x221a23dc88f0c4e) (w 0x223436285ed0062 0x17a627788528bcf 0x330a301c4350e31 0x156443c86158596)) (q (w 0x35e06b803e8c5b 0xfa31cc32f10f1 0x18dc56142998532 0x19663428bcc8c6f) (w 0x36a15bc2b7007d 0x34401f40db8546 0x1986151866081a3 0xfa32fc65f007d)))) (q (q (q (w 0xa5c01f42c18582 0xc4e189803e852f 0x73a16ec2a305b9 0xa8c19241cf8546) (w 0x34e069803e864b 0x23e2331c2a311e1 0xa8c10b46818546 0x1a161518802842f)) (q (w 0x1eb2356c2a31791 0xa8c47a46b78546 0x7260e4803e8d83 0xfa36ec2a3113d) (w 0xa8c037403f8cf6 0x1d6151807480df 0x2472151c29117b9 0x1a74477825118ce))) (q (q (w 0x1b0c4d388590c02 0x2f3431984fb033e 0x22da128c2c5116e 0x13ee16682c5074a) (w 0x102c001806916bd 0x2a3c300869d04a2 0x216406584fb124e 0x269c452843b059a)) (q (w 0x9460cf8bcd0d86 0x2dd4205c33b1055 0x22ac2648b2509f7 0x1b0c4d3896304a2) (w 0xb1445b819f179a 0xaf4021838684a3 0x69c2f681db114e 0x26cc3a3844b0f56))))) (q (q (q (q (w 0x1a5417a87130e1e 0x19f419c8af50b92 0x128c12483f91152 0x1cbc24588e5123e) (w 0x1ecc4ee87b512be 0x1ef4370881f0abe 0x94449185810ce2 0x220416288b70522)) (q (w 0x102a021c2cd05aa 0x6a444b41a78c96 0x31545928af507aa 0x1c5441585f309da) (w 0x2154199833b1332 0x2594472891f09aa 0x115c1a841a98cfa 0x170c2e481a51522))) (q (q (w 0x184430985f30bda 0x105c3f4848f04de 0xd6c28e8199040e 0x19f419c81a70352) (w 0x1ed44af87b311ca 0x1b842af87bb0f4a 0x248c2c086710f7a 0x2f3440f80430522)) (q (w 0xb5444082cd033e 0x10e12882c5116e 0x17043f484171609 0x132c05986590a4a) (w 0x1e940cf80430d7a 0x248c2c086710f76 0x10e16a888104a2 0x2ce4cd82a90d4d)))) (q (q (q (w 0x196c05984fb0d39 0xbb45d186bd151e 0x178c15182ad124e 0x1b8402188ab0196) (w 0x160433887bd0f6a 0x22dc14882511246 0xb5416282cd1102 0x2862021cbcd033e)) (q (w 0x14b42c586850a5a 0x2ef402c40b38b1a 0x19f42e18bc11416 0x1eec3d287b512be) (w 0x139c270833480b3 0x1ecc4b283668333 0x1c4a0d2c7bb0f4a 0x1bac0728331066e))) (q (q (w 0xac2000c0010daa 0x26bc0fe40e5836e 0x30c20d3c56d0bda 0x183461782e10496) (w 0x1ed44af87651782 0x25944cc87bb0f4a 0x19f43388c3b0f66 0x17b4232897a8353)) (q (w 0x1974415425186f2 0xaf64658ad28553 0xada173c42705cd 0xdb402b433185da) (w 0x257c5058c551366 0x168429243358b86 0xcde1228c111536 0xd461c687690a29))))))) (q (q (q (q (q (q (w 0x72a1b3c8550ee1 0x2b820e5c9bf12be 0x6c41774379985a 0x11e408d800e8817) (w 0x1b6c3da444b871e 0x82c46d44578ce2 0x314c413800889f7 0x22cc1ba8027093e)) (q (w 0x1304263894e8a2b 0x10ec36181908b1b 0x16860c28a3c8323 0x231a300c65d1659) (w 0x10a306c8df058a 0x18ce3008265002a 0x9145478037040d 0x81e319860c806f))) (q (q (w 0x1d2c0f9820900e5 0x5ac0ea838d0ca2 0xd64239847506ca 0x1a6458184790df2) (w 0x2344278866d0206 0x212c41188af0202 0xcf419c860d040e 0x21c2039c247065a)) (q (w 0x1152080c66d14ea 0xb94469416b84ae 0xc4278806e83ab 0x253c2ff8ae480df) (w 0x6dc3ac42079096 0xf2c269899a8413 0x167429e42478782 0xf0a1acc3710bb2)))) (q (q (q (w 0x256a1e0c0d5019e 0x2a741db43c38086 0xb6446745d98b3a 0x27d416c89248c1b) (w 0xf0c4674633924a 0x18bc2f881a28787 0xac415581b70376 0x19662c58c228347)) (q (w 0x184a33dc37f07b1 0x75c63846858f32 0x1f3c2a886e103ba 0x19f436d86950f1a) (w 0xab22a8c3070bda 0x50a0fcc1f91832 0x63c28e41438c6a 0x1c443e78a5a831f))) (q (q (w 0x223a36ac67d0dc2 0x21e455186db8c2a 0x1bae61987d713ae 0x1bac2ac8aa3111d) (w 0x1bae61987d713ae 0x223c37dc0150a7d 0xa5a381c8810ab2 0x11443881e105f2)) (q (w 0x20743158cc30656 0x29bc3bb81d3049a 0x4cc3d28327065e 0x1eec37089dd12ca) (w 0x15a455187bd0f66 0x220436d80459112 0x224438188790c02 0xa1a0f0c6eb0c02))))) (q (q (q (q (w 0x102428e86f9030e 0x276c2788101133a 0x3dc40e88270316 0x2204661832f0cda) (w 0x14fc447883f0902 0xcbc40e4101911e 0x152430a8100830f 0x936313888e8203)) (q (w 0xa1e43c85590b1e 0x4060f0888d0202 0x40444380310499 0x936018858883c3) (w 0x4bc56c810d0e2d 0x223c244888312a2 0xa5e1c6858b0062 0x1c5c5a6837101f9))) (q (q (w 0xb9c08680fb075e 0x14b441f8ad905ca 0x3f61c686690b16 0x221c0f082970499) (w 0x106430541018202 0x223c14b862683c3 0x122c447424d8062 0x9a417b839a852f)) (q (w 0x23466142f78cca 0x179217cc5ed13ba 0x1924238851b1602 0xa5e31682968833) (w 0x135421d81970a39 0x12f43fd84b11106 0x26dc0788b7688e3 0x2c0c0c2835b0cfe)))) (q (q (q (w 0x13541fc84e7103a 0xfe614b887f0202 0xfe43a9833d0635 0x22342f681a90b96) (w 0x12f444187fb08e2 0x222425884b90922 0x21fc231810110f6 0xc6e1268887052e)) (q (w 0x21dc046c66d0119 0xfe619e8339103a 0x3c400f80970ff5 0xcfc52182e70de6) (w 0x181c26a887b144a 0x220c444870b0e6a 0x234661401f903a 0x135440e801f011b))) (q (q (w 0x7e33887b313ba 0xcfe27084e7077d 0x1c4c38a8b3b003e 0x17b461d82e107f2) (w 0x277426a887b1112 0x19f434a822b0f66 0x19c43da895f1442 0xefe2c78638803f)) (q (w 0xeec3b6848909d1 0x2dfc38583b90777 0x21e457984631112 0x1ed44af888d0b1e) (w 0x163c43c83bf065a 0x2884115801f111a 0x14c433e831b0d2a 0x257c14b887f0202)))))) (q (q (q (q (q (w 0x93444386710f6a 0x224428c853e803f 0x18fc17c422b803e 0x31d217cc88d0d56) (w 0x135417c85c10686 0x19c43dd87a50f66 0x220a17cc88d05da 0x1c6c1398423002a)) (q (w 0x88c12582e10e16 0x1e944448c750c16 0x17b444886710f76 0x1af429f422390f2) (w 0x21e411185c10d52 0xbb4115888d05f2 0x196c12688870202 0x88e40e801f1122))) (q (q (w 0x8ae38583bb0ba9 0x92e19982c510ed 0x220c170ca251485 0x182c13984170846) (w 0x1c2c115871b18ea 0x1eec3d288790496 0x118c33885ed103a 0x277426a808d1112)) (q (w 0x17b440e86710f66 0x1e8c1258878811b 0x220c30587df0baa 0xee426d83fb17c2) (w 0x1eec3d2887f011a 0x2362f6881d0ce2 0x2dac115c2e11039 0x105c24488831486)))) (q (q (q (w 0x17b440e8225131e 0x89633887bb0f4a 0x2a0420b822b0a7d 0x1eec3d282250c16) (w 0x1ca112c5ed0ce2 0x236112808d0912 0x223429f86b9130d 0x13542988223011a)) (q (w 0x21fc12688870202 0x7e00f8891052e 0x21e4162833b10ed 0x18e200fc01f065e) (w 0xa5c43f801f00a6 0x14fc21d8512811b 0x7c117808d103a 0x7e14b887f049a))) (q (q (w 0x236332853b08e9 0x7c080c62d111d 0x59200fc1010afa 0xf2c17b42238542) (w 0xa5c43f42258062 0x92e24481008457 0x114a126c4810201 0x19fa139c59f0cca)) (q (w 0x220c00f84c90986 0x19cc43c42978496 0x15643328273189e 0x220c115824d1102) (w 0x1edc23d42e18496 0x3f400f84a30e42 0x92c441824d1102 0xb8443b82f78456))))) (q (q (q (q (w 0x31da17cc1ef1122 0x19341b285e30436 0x3dc37c82c10c76 0x143428b82f90b9e) (w 0x1fec4a8801f107e 0x93444082e1111e 0x2244115824b1106 0x145411881ce8437)) (q (w 0x15841178541173a 0x1ed41f883eb0ce2 0xb0441385e309a6 0x223c3fd801f01ee) (w 0x2af444880fd05c2 0x934440824b1106 0xb8417b40fd8456 0x3f2117c1ef1122))) (q (q (w 0x86c11788770cda 0x1da207ec24d1102 0x11e4075871706ea 0x163433f821b884e) (w 0x7c41f84c70982 0x2204125888312a2 0x1ed2117c22b049a 0xb34118c6710bc6)) (q (w 0xb8444780fd00a6 0x8ac12688810ff6 0x86a029c22f1122 0x13242618297129e) (w 0x934440895100a6 0x7c115824b1106 0xcc451f401f907e 0x15c446858f05ba)))) (q (q (q (w 0x2c3c44786710f6a 0x1c41d8867706d2 0x19145ca85610e2e 0xd3c57f80eb01ee) (w 0x11e42778395048a 0x224433f894f084e 0x128c26584c90986 0x65c00f8885107e)) (q (w 0xd2c194887880a7 0x15e26c802f02aa 0x3f656c82690fa1 0x7c442856306f1) (w 0x86c046888e8437 0x223402b80fd06fe 0x113c28e88870876 0x21cc33f84eb15b2))) (q (q (w 0x207438b887700e2 0x7c07880eb01ee 0x2e540cb8053178a 0x2b841df888c80af) (w 0x51433887b313ba 0x290c40e862d111e 0x7c442837f0756 0x29e4291408d910e)) (q (w 0x1c5c097808d13b6 0x2e5402b8aab022e 0x1aba02bc053032e 0x1aac43c82ed065a) (w 0x265c448863b0d7a 0xefc44685a900b2 0xfb433887bd0dc2 0x19dc1ea83b1111e)))))))) (q (q (q (q (q (q (q (w 0x31406b88b10ac2 0x2d24159844b103a 0x1a4581830f0236 0xc01c838f01ea) (w 0x65c02984d900ae 0x7c442887b1112 0x2d22029c88f0a7e 0x15e00f886d029a)) (q (w 0x220a029c62d00a5 0x158c20940598496 0x223400f88851552 0x4040298626811b) (w 0x294053834680a7 0x1afc2d18236814b 0xd0c15d40fd8062 0x170c2a982110f0a))) (q (q (w 0x1dc3d141018cfa 0x11941b483b114c6 0x2d2c080808d06fe 0x109c07e888d0b86) (w 0x1df400f88850cfe 0x21e401888870c02 0x21fc240888f0ab2 0x3f6029888108fe)) (q (w 0x4044cc84590aad 0x135435f85e7111a 0x1324217835b0a4a 0x18043be801f110a) (w 0xc4443855910f2 0x11fc43f8481111e 0x46e0298881032e 0xbfc1788c3714c5)))) (q (q (q (w 0x9441c1846506da 0x170c3c58b4b0202 0x21ec444888d011a 0x21e4300801f110a) (w 0x223c01888870ab2 0x123c02988810902 0x1dca080c11b01fa 0x3f426181010d7e)) (q (w 0x223c23f887f0236 0x32d402988810902 0xa8a029c0531102 0x16b45e540fd8dc2) (w 0x1d8423086310c52 0x28440c341018f9a 0x46e1268881025a 0x19a41c6889500ad))) (q (q (w 0x220400f8561028a 0x15e316888f049a 0x46e2c7811b10f1 0x46c44881ef14fd) (w 0x15c33887b512be 0x18b444780530ff6 0x223c313858f0876 0x18b4447853f0c5a)) (q (w 0x18c21d80568237 0x22440ec84bd147e 0x14c3fd801f0d72 0xa1c08d862d111e) (w 0xffc3a1405780b2 0x6e40798ae10bda 0x22144448529008a 0x22341268881003e))))) (q (q (q (q (w 0x1ed43c08057011a 0x1eec3d287b313ba 0x61a022c62d111e 0x92c441838d13b6) (w 0x221a02cc24d1102 0x2343388059008a 0x18b4447839f00ae 0x16626080be808b)) (q (w 0x189a031c43714e5 0x116316888f008a 0x224412686fb1101 0x221404686710586) (w 0x21e4444887b003e 0x2234316888f008a 0x7e02987fb00ae 0x10a022c4c71389))) (q (q (w 0x5432e86330cba 0x15e16a801e80a7 0x2b82046c4eb1131 0x268448a40bf94b2) (w 0x79c3a5411b81ea 0x2b241c04105820a 0xa4c14a81bb0346 0x15cc15582b10c5e)) (q (w 0x53624088b6828b 0x61e25183070d29 0x2fa0d1c65d0fd1 0x122c49240bf870e) (w 0x32c08041b993f2 0x14c19788ce8203 0x2f60c580bc83b3 0x20aa0dcc1b9120d)))) (q (q (q (w 0x6e435c8c9303b2 0x6e405e83cc83b3 0x242205ec1d90d3a 0x16741be41b98916) (w 0x24ca0ecc3a3076a 0xdf41d141e78372 0xfb41f483b083df 0x1fd419d87fe8437)) (q (w 0x214455289ee8457 0x27604e8864845f 0x8de44d88c904bd 0x2402125c80d100d) (w 0x7ba126c0eb01ea 0xec20f7c469056a 0x94623782b5088a 0x13fa143c46312b5))) (q (q (w 0x29c44534247848e 0xa5e2f6856d1866 0xf7215dc67d06ed 0xb1c3bf80cd13ba) (w 0x2ee2170cc0318ce 0x1c72178c4c9086a 0x224c49a42f790aa 0x118c097823685f3)) (q (w 0x24a42bc8908846f 0x229c07e879485ff 0xbb445c82d5003e 0x17ac18e880b062e) (w 0x21743dc85fd1256 0xb540e8431786fe 0x21743dc85fd062e 0x24ac4c8890883a3)))))) (q (q (q (q (q (w 0x24c42b4857f181e 0x13dc27a86e485ab 0xc9c1318714862f 0x98e1968c0b068e) (w 0xc6e2e484b512d9 0xcc63f484810fe1 0xd0e21d859d099d 0xd8a022c6b90089)) (q (w 0x64c23981e90512 0xa26423879101e2 0x22e40c980671409 0x285c27b890309e2) (w 0x3c40c981e886db 0x7a409087a683d3 0x211c1b683c1029e 0x13dc48180870326))) (q (q (w 0x7a642b8289142e 0x240a024c3c50091 0x1eba144c4cd098a 0x232404e436d8912) (w 0xdde231836104be 0x67c55286231241 0x97c0d8809d0d86 0xddc1bd8361035e)) (q (w 0x6bc567879c835f 0x20cc1b041af86c2 0x6be0d787af042a 0xb9a0d8c5a5003d) (w 0x13dc60442158876 0xc5e278831685cf 0x82113c031044d 0x16dc360402180fe)))) (q (q (q (w 0x19e0c0806680ff 0x42a07cc0f90405 0x196c386410b92ee 0xd862b685f08407) (w 0x1762030c39100c1 0x2e8401b437786ea 0xde62d88b7e806f 0x2b02059c65b0165)) (q (w 0x3340e1422f845e 0x70e17e81ca819b 0x620c6c18d04ed 0x19b40d940198ace) (w 0x72e0c182ea8367 0x1062000c16f0001 0xc1c08042778c7e 0xb6e16d801e8203))) (q (q (w 0x7a175c593003d 0x1e400f437b8b32 0xb26164801e80f3 0x7a0f2c1e5003d) (w 0x7d40f9401f85a2 0x73e0fa81ce83e7 0x16aa142c1f50509 0x7d403d42d183ea)) (q (w 0x7d60fa82dc80f7 0x1542128c2510519 0x8f40e7428d8ada 0x195c3688543047b) (w 0x150c11e853c85bb 0x2da416e82da847b 0xe0603c83b285bb 0x97c04e84850edd))))) (q (q (q (q (w 0x276240879d035e 0xd8c17789db0485 0xdb4240879d013a 0x2744278900813b) (w 0x18bc3478536813b 0x2cc20d7c2ad0562 0x24bc46642438876 0x13ec16c88df119e)) (q (w 0xc416c88d484bf 0x1e40d883b486c7 0x236277808c86db 0x2b20f0c5ef03c1) (w 0x73a023c0b1008e 0x15141fb823b005a 0x2b63b28926805b 0x2d4a058c48b100d))) (q (q (w 0x8dc1c68257080e 0x1e4495845503ca 0x16042b48c0f05aa 0x27211dc6070ac2) (w 0x95c20380fb16a6 0x19a422a858b0a5a 0x99446840fb871a 0xb5619782578676)) (q (w 0x7621c1c33b1171 0x11a43d7852b0852 0x286c42e886d08ee 0x764336838283b3) (w 0x17fa0ecc157056a 0x29e423b84690a56 0xcec45c866d01ee 0xe0e42e81570b3a)))) (q (q (q (w 0x5421c3c33b1059 0xe4617682fd13a2 0xb6a093c127053d 0xa7e018867905a2) (w 0x115a168c77b1261 0xeae17d80cb097a 0xe1a157c36b055d 0xb640f3436b862e)) (q (w 0x28bc1bd41e791a2 0x19342958555022e 0x2a40788929132e 0x19a4416898501f6) (w 0x217416a812f071a 0x19c43de86e10522 0x24c416681e70476 0xee646882d91266))) (q (q (w 0x20b407887b100ad 0xee449585ed0676 0x8ec33887b313ba 0xb64499893103ce) (w 0x996468826511a2 0x11ca1dcc2c511a1 0x31463342238446 0x261402b830f0777)) (q (w 0x2344166892903b2 0xc1dc88b904ca 0x3d40f3838f08e6 0x20b44de831683b3) (w 0x1a413283830b3a 0x3d40f3838f08e6 0x7642c8892a8707 0x1a41c783831692))))))) (q (q (q (q (w 0x7660f382650006 0x2d4c07886671539 0x19a42c8882d013a 0x99416a812f071a) (w 0x137a16ac1d903ce 0xcec1c1c82d130a 0x1c41d98033077f 0x79c1dc88b911a2)) (q (w 0x24a41b4846a8067 0x26f41ac83af00b6 0x20b402b83170862 0x21b431a864104ae) (w 0xcc50d87af08e6 0xb341dc88b904ca 0x24ac0ec81e711a2 0xeec1df403385aa))) (q (q (w 0x6f416381fd00b6 0x6c42ce81db1252 0xee445c82650ac2 0x24ac0f388d1059a) (w 0x2be424f425785aa 0x18d423a836b13c6 0x15c41668265047a 0x15c0ed82d91266)) (q (w 0x234419d882d01e2 0xee445c82d51256 0x95c01983a700b6 0x79c03887af08a2) (w 0x2aec0e7436b83b2 0x199c4a7849f075f 0x2174038836b0c82 0xcc16a8265059a)))) (q (q (w 0x20b4078805704ae 0x79c1dc88b90676 0x74430e436b91a2 0x222c01085d704f2) (w 0x31456e880b05f2 0xb3442e836b0706 0x95c01981d904ca 0x22e419d80570ae2)) (w 0xb5449581e70772 0xce46882d91266 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,262469282262962351943117225988),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,139103322169537),(12,3800484175735572308009),(13,1121528813736173783),(15,426024),(16,9335137994714801250492),(20,36573843258872979710517265),(22,40546241087151246336802813209815195689),(24,2040039),(25,1031447474399346752),(26,9445746393866841620625),(27,77380587521269540593410208),(31,16912449588),(32,139104865665144),(33,1013427576855535702),(34,1139543211977056444),(35,7674638256168252833927),(36,626459623230327427493937692812),(41,16980385985),(42,309519165702297758803371040788),(43,1581096),(44,9335065932723051700289),(46,309519165886913829323621703721),(48,1080990919061856388),(49,1013431976714674321),(51,7564070381167729320071),(54,923348437818286213),(55,38386022452822519503342351345656242229),(57,68177841881135),(58,614076294640225619794312962101),(60,13490004008),(61,7379346223155702169641),(62,386578382959305066761281567924922548912145),(63,1711473419906539573),(64,262466260059102798556430442500),(65,990895282651799685),(68,71334740861516989435453573),(70,9150598493086072537208),(71,66800826099900788803485832),(72,936836143399403655),(75,999919524471087254),(78,9798992004),(80,136351723749440),(82,11806281034482084618249),(84,118211393142943),(85,8191250673024489341063),(86,76170222387180121214337084),(87,42540184500305487750577539494706733216),(88,109961632751644),(89,76473081517822177854128181),(90,1072164286016540534145626316841),(92,896314743211597958),(93,13208422760010325221414),(94,9335137992516649533505),(95,54168515562012549769638566638069022726),(96,9445818459157327061168),(97,9039850436711890976915),(99,4989982850318530796942535959953552),(102,3837377684773578096645),(104,10000425012),(105,968361341596360756),(107,10537312308),(108,1491011),(109,702643465285042229),(111,14647106643980540108804),(112,71947000835518941093781409164471451652),(113,6287809446716918126604960038952978),(114,11363464594522804396052),(116,100615448461398),(118,1116980128896811128),(121,1612345848116322351),(124,7748456757111532191891),(125,8855477612803018793106),(126,1950091627691679773),(127,609134205742094089682930106433),(128,4612100386980863844381),(130,968374537145409671),(132,111225344864159681416273961),(133,8302030241950000717958),(134,8560302679977648242821),(141,9150584977883774517320),(142,37783101322570959992520752),(147,7748474770410060284051),(148,8080498149338322731155),(150,1153060607929049303),(151,127008023060627),(153,15237519568823500128294),(154,9076811512392852299977),(156,13208765033582005379110),(160,117659958689857),(161,9039940546092196282568),(162,3992252637190523769439517654388392242075475988),(166,117659958976566),(169,1139547610023682263),(172,77380587570808036982833302),(174,136350046027831),(181,8855477612803018834121),(183,67),(187,106389641527148872808505361),(195,14020520860264572559389),(198,4462645154196358469107155039518856),(199,8302034753246813479057),(200,8892344071655152689311),(204,3911137627376896540703),(208,1085491220019945617),(209,139102583390224),(210,13909408043659810168880),(211,34155954874767764374192136),(212,309521583996848027255427629122),(213,1031444175261311109),(214,136903896260767),(215,7221300427746963705813745826824212),(216,132506789158952),(217,557139516531424126707732455557),(220,123158725075040),(223,136351656640543),(224,34156213151735781605679149),(225,15385147566805177770004),(226,111225344864161882050388047),(227,9335097462319832735945),(228,9335083923479846879284),(229,633899355712766038406354690205),(230,2535581007550171806211996372992020),(231,774709854475821097),(234,596756922703639254939204354112),(239,8560329705973458854023),(240,111225344855152483705151561),(241,69122147955574957693191731052022145056),(242,127004801294376),(244,76472675477760281395994678),(245,9445872500154502996125),(247,334875736591895255613013113984414292959364),(248,33249260523574189116170278),(249,1035923583015108649),(250,1116998272918396969),(251,113945723119710775861354537),(252,419245490406791950403391823703690264518660),(257,9335137995816192155848),(258,37783101291044110716018729),(259,4888635184552671176412663670440000),(260,89464532510094128935411720),(261,131954348261448),(262,37480611406061045184503836),(264,4169450606049742061616),(265,1787965339506745350),(266,123709689569481),(267,864795044049289269),(268,32038969482763569033428996),(269,1067465825119158408),(270,8302030241949530955840),(271,102266259734690),(272,633898146602654646518383493313),(273,69521425950593786372677782),(274,1121520016971981000),(275,16710942774),(276,14020912673427523215380),(277,100066162606108),(279,64987142393719795766599721),(280,563016480854548509),(282,76473782561672966145056988),(283,8523364146483743998084),(284,9335151509363181977757),(285,67707778903660982029852768),(286,604184865318429929678664278057),(287,136351656640577),(288,139102583488540),(289,72846340961486832418758792),(290,9445746393866841956512),(291,5192920848324933043271188274725020),(292,1080987620459790493),(293,8412616103307057635356),(294,1117010915222388856),(295,945862663575195233759448121438),(296,4868332969419031669536101363744904),(302,936859236565573641),(303,9187037056639573753920),(305,123624471449220305413021728),(308,1121520016971980998),(313,9335174023513431007433),(314,277330607695589446404865884176),(315,5192918373956085552022920720212168),(316,9335137994714264248482),(317,1085469776657268881),(318,1013422626704695429),(319,77380144830927622167339181),(320,9445746390018416697501),(321,8892267498363100954760),(322,7084346957107567919145),(323,15033376855),(324,9335047910076594757686),(325,109963377582134),(326,170159960956100155111438615839153993261076),(331,37783101291040263431970857),(332,12013690932),(333,136353804124257),(335,77380440041904639397626056),(336,126457260597391),(337,1387141674270367773),(339,1866112920293351043608965686657036),(340,139102583504926),(343,4612140922125483843613),(345,138003139313814),(346,123160269267102),(347,9002857882567748780084),(349,208915598319645),(350,2535581002713029497046704324870164),(351,70126220946838673094656133),(352,1499188),(353,933444573017660715312148398109),(355,10957829906074121445417),(356,1499176),(358,1581108),(359,16711688244),(360,4868332938587844150601661620232224),(361,1139542661952815261),(362,1040454673654087744),(363,72544072541029185182908548),(365,2039848),(366,9187523509730156249220),(367,108206203155103788065808425),(368,3800484182882397888553),(370,8892371100951109099721),(371,118211392823431),(372,15385134050509878386741),(373,132506789404712),(375,7932829615108083712054),(376,9445818456958303740061),(379,11400596800941553279017),(383,8412724213887370338400),(384,11806479192864413949969),(385,11363433064927097757716),(388,623995533130310267332200112324),(389,262462633392378466706752110620),(390,11363649248705133256724),(391,968384431541878919),(392,1085494519158989007),(393,139100906020916),(394,1139514621251829917),(395,1004420928095117408),(396,309521886228302928163606331430),(397,37783101295548812673810509),(399,11806767449630455439392),(401,1139530566855147724),(402,9298023808194401632309),(408,136353804320784),(410,567611759503734256304188129306130849841196),(411,633900261816934025358023565432),(415,15053020597939398524959),(417,9335137999664482885833),(418,11363748327896935309332),(420,3800484172986658979881),(422,8781690632659889864870),(423,134705074331846),(424,8855477605105967636676),(425,932333094467485846),(426,9003096602489420095684),(427,1013430876397371487),(428,9003096601389707141321),(429,8302034745000006516893),(430,1612420614974136387),(431,1139543210634780829),(432,13208377720165357707305),(433,16710942784),(434,950348591616016516),(435,13023910279427993821225),(438,1085481872896081960),(443,8892362087702929145989),(444,33853944789819433645621292),(445,128108608430120),(446,125358017388676),(448,1044945627757707304),(449,67707778867647029961293854),(451,123155906297911),(456,544741073306250971324034293813),(458,122060220784775),(460,8412728730129971986462),(461,1035941177416278150),(462,8892344071105665376389),(465,968387732828618887),(466,68723168157725),(469,4612231011161266888733),(471,4888635188179079686844482884902953),(476,123157584019520),(477,5497593660256094167081),(480,923326994590113926),(481,117655865049152),(483,93091014645392451370721300),(484,126035128835757662777286697),(486,9335137992517053128864),(487,986377388634980484),(488,4612194981816908365865),(489,626471413245720453038384349341),(492,20771479608898944531284343423091736617),(510,13577312604388730724400),(512,8191322758108935544991),(513,1139537164662710374),(516,8302025738897511932054),(517,7932964723096904826934),(518,131406069620886),(522,72846562295392469364818062),(528,111225344864159680946511889),(543,279808000370424893023302664236),(544,11806353092076122742801),(545,68010305569533958764396599),(549,8302003219252859027591),(550,886396201694690895436865437737),(553,1139547611433074913),(554,1071983720276877513),(563,136352327729183),(564,74357203016031898994720918),(566,5192923323600253524790751226568840),(569,122060220711062),(572,1013428127551529110),(577,6247608628430823146992894694826004),(585,1878069770399211546),(586,1153045214363517088),(587,968384431474770065),(589,2535563672459985595237813312790574),(590,8892375602350102446216),(591,1085493418036633764),(592,9224385467181551575197),(595,1010196854899879905402200621122),(598,594280740504145394597708202038),(603,1711436584387518493),(616,1008928926910218396),(636,126456722931767),(637,131948912115776),(638,13208364209366676987945),(645,626472622134718654160500687036),(656,76473450434700800018735264),(661,950370033166598281),(663,15436906723),(666,123709488226439),(672,1062977070777794724),(675,126037785563227643982553129),(685,549710363957796167558068674705),(686,1035953266741813289),(687,11363757328498919055401),(690,8486529200182671515712),(693,968374535534575763),(695,8486403093895547002934),(710,76472860120872193237770402),(714,118211393167519),(715,67103315993876210384027793),(720,77380144799411770892738717),(723,76473450290566917963137184),(726,1391681012521934877),(727,9335137994716411928752),(729,7181353014),(730,11437445226701668032534),(732,5132068668962635871980456785469597),(733,262474118076966323544475885574),(734,131954818097264),(735,3984960646211910934569),(738,105563719991351),(742,127008023134343),(743,122060220809399),(744,67798335410198960808309684846675378220),(745,13429788193594314162220),(746,37480722248663321169739820),(750,77380587593335930254500013),(753,229256563433501),(754,8486484173537817460935),(756,9187564039927376830671),(768,1015895),(769,1139543211977195725),(770,131407076245678),(772,1139547611097530583),(774,136903559659584),(775,905311496099233927),(779,1108007568553853107),(780,115154353777909426801123369),(781,1387177408398270493),(793,14362280022),(795,1130533264211607716),(805,8302025738900263403679),(812,8523427196882553733255),(814,2072663),(815,16443547700),(816,1135043461982748725),(817,1135012671898640437),(819,1108005919286091926),(825,9482761497892474323009),(826,12215107649),(829,33067081976156728010422052470540075049),(832,85771907293237),(834,4103505915361082502196378114310708401317216300),(837,138555311210682),(843,4612235516959112183837),(844,109964048670784),(845,563017027322028061),(846,9335065932723589333078),(847,8458398706495535807934369781587988),(854,614079015092353718873641615413),(859,5111711971772292256281481385705525),(869,8191075032089131925651),(870,126034501659974902867107860),(871,279807698323486957053413761044),(873,1751958533056086060),(874,51343966918200530299349478621498015797),(875,262474421489161483201370275844),(876,8560226109437798129797),(878,72846267165503337654722613),(879,3514653),(880,3547445),(881,15237506058024618049606),(882,1008926177124515936),(883,886430054643320494547834560610),(884,1013423726283374737),(886,3318043),(887,1387141674538803220),(888,136352865108022),(889,4295393320),(890,3547421),(891,3318049),(892,122060220588179),(894,11363649242107862130708),(895,15975335260535250034708),(899,1711436586065436741),(900,3547433),(901,1769972931565568044),(903,1783483730447679532),(905,1819512527466643500),(906,1842030525603495980),(911,123158725075016),(912,208915598639164),(916,3383607),(918,11474383777786751598630),(919,3547447),(921,123705862897680),(925,4464580475937112850464),(928,3547457),(932,3318097),(933,968374537145335958),(934,89464347903048400192700433),(935,11363487112520941248532),(936,1387190602873348132),(939,72845898136035275568423069),(942,3416405),(943,75566055071188231870718099),(944,3514709),(945,8523395679379461947524),(946,563016481123401788),(947,1085493419378811013),(954,3514721),(955,115465624150917801633890374),(960,3416421),(961,3449189),(962,3481957),(963,1607835650009628692),(965,13245325257006199382081),(967,3449191),(968,122056462278803),(978,3481969),(983,1008886589873487968),(991,1387163114612752404),(992,881506399244266231986032812052),(995,107598382910851808959569961),(998,15790975927630359339028),(1001,4612194981816907989030),(1008,881451091072486303439392251945),(1010,1080969473349263401),(1011,32039854985043497655394348),(1020,126034354072493372836585513),(1022,13423386765),(1026,1085494518890438791),(1032,7084369465202650300469),(1037,1035942826683719814),(1042,107601666449312979251273769),(1043,1108009218089869462),(1054,9445872508951535780027),(1056,13208377720165559099433),(1057,37783433282871452972195881),(1058,1139543211977023645),(1060,31133566403654604560826376),(1062,1134992872366907445),(1064,1026930674324283433),(1066,15237519568273140015145),(1069,4612194975767178092576),(1071,9445872500153832145056),(1072,1607818055877165076),(1073,136353804714048),(1075,1153054010859307153),(1076,1116979029250982008),(1077,88517128732700),(1079,15053020599040051101762),(1080,968374537145335967),(1082,633898146602654646517913485486),(1086,51177427936563469212387987541813526534),(1093,1157564208629153856),(1098,8892371093253386739845),(1100,1117012568181407864),(1102,9003042556542897651817),(1104,8892375591354986168456),(1105,72542965488657643831722130),(1106,1085491220154228929),(1107,108202919607636518030991401),(1109,117658214146076),(1110,77380144799410672321093833),(1132,9482765964655509372982),(1136,126458199482470),(1137,4611978781543446609949),(1139,4612194980714644938793),(1141,6247586343998958740120056403238932),(1142,1040455223410811063),(1143,125358687854692),(1145,36573843258872980180303901),(1147,9003096602489420095689),(1149,13134545706772720951337),(1152,1116972980930379896),(1153,981897982156128310),(1154,1026930674324349033),(1159,279807698323495988993156718633),(1160,1117003218305491064),(1175,1139547611097391305),(1180,8301953676905360367766),(1189,8302034753246812422172),(1191,8043748802220925706402),(1192,1031448024156020871),(1196,8855473083358559150134),(1197,15034138745),(1198,279807698323500494243930701892),(1199,3416445),(1200,544759509646406076895413289100),(1202,3383679),(1204,139104663568484),(1205,4612194981816908087344),(1207,981885336094474395),(1208,105561169854504),(1209,1085491219952902337),(1210,1157562001754161216),(1212,13577348635934461657136),(1214,1080990367828746281),(1217,8053588008),(1220,1080989268317249641),(1224,1040457422434017446),(1225,2629941),(1226,15827743316089871400992),(1227,1040449725517078678),(1228,210015110414430),(1230,1108009217821393055),(1231,2109620683221846651329439890481184),(1233,77380587570812985120686244),(1234,8892375602350102446225),(1235,9445818456959310438560),(1236,1720437186975457367),(1237,210014103650355),(1240,9445872508951536042172),(1242,7933005284632488460420),(1244,8412616117600708796470),(1245,8855337975369738035254),(1246,1044947826982305928),(1247,3416373),(1249,8412616123098266935360),(1251,594282856124500891624589729940),(1252,13208765030283403345958),(1253,279804976653788186213557207060),(1254,563016481123401820),(1255,9076766467048917483670),(1256,88521222914112),(1258,1153060607592603709),(1259,3449209),(1260,118209782366374),(1261,123709488152735),(1262,3383655),(1263,9445746393866707402911),(1267,720662262109593736),(1268,9187577559522687508681),(1269,8486403099393105141824),(1271,1035937873579024425),(1273,37783433282875301464145940),(1275,905311496099233937),(1276,16711860310),(1280,136902620020790),(1281,136902620225601),(1284,16711745633),(1286,1387141674270367780),(1287,76473782561670216627486877),(1289,13134568225872583925796),(1290,13614165527149926465572),(1291,1139531116677685405),(1295,8855473088856117289024),(1299,1153027619291398205),(1300,8855464076159572877366),(1302,2109625644955272838257960854781960),(1304,1026930678417629238),(1306,11363649245956354228265),(1307,126457259958374),(1309,89464680070542517336350758),(1311,563016480854868028),(1312,4949482415780776796520441406890021),(1313,8302025743298779676831),(1314,819740900598718518),(1316,131951999451191),(1318,62870636653085369849487502),(1319,1153045214564819104),(1320,11474338740137988890665),(1321,7674566190327676371077),(1325,14020088513050473570349),(1326,500916249433740747871159991840370332123180),(1327,113260906021007),(1328,1153045214430683343),(1330,36876406948852788856479785),(1331,8302025743298712887456),(1332,8302025743298712567953),(1333,9445818456959444811983),(1335,1720442135448969310),(1340,118210789040275),(1341,138555176222785),(1342,33551491928950896100589612),(1343,208915598376989),(1345,279807698323500495343442247728),(1346,16913473660),(1348,544994385696464934),(1349,13577312604388663361577),(1351,9445872500153832251552),(1352,309519165997544756919495245870),(1354,9445746393866908729503),(1355,9445818456958974943392),(1357,9445746396066401747101),(1363,122060220711071),(1365,905311496569012357),(1366,5030552625516973389041000359534712),(1370,1080943079768596521),(1371,1157564208629350464),(1374,1153045214095073481),(1375,9297978754048064987190),(1376,1080973869852729385),(1378,9298185943824139755625),(1379,500916249433740747871160036878566971506754),(1381,999917325514866823),(1382,123314603042287727034376258),(1385,11806425149670160670752),(1386,7932901679850289528979),(1387,1117018059497611305),(1388,1040455223679312073),(1389,108202698242202934377373737),(1390,1008892638194090080),(1391,9150589481488032718968),(1392,1612350795918647366),(1393,7261716721353962852075719434764389),(1395,1040449725517078711),(1396,62871559003799854209179781),(1397,999917328266420359),(1399,9335178535360133824573),(1402,1711436585461653596),(1403,74961333834901890245099640),(1405,123705863176220),(1407,8560316192426267582662),(1409,1013428127148531847),(1411,37480832969660160073408558),(1414,14020088513049668231213),(1416,1040432131183337622),(1417,2535581008456939921856172757729324),(1418,262472003526792244406432153644),(1419,4564091872093458728512109260570781),(1420,138551887888505),(1422,33249260523575288963399721),(1423,118203875909655),(1426,981902380337037398),(1427,968389382095954055),(1428,9335169515514481582200),(1429,1720497661390233703),(1431,138549069316161),(1432,8560329699926614810760),(1433,8892371093253386739848),(1434,9150670547930928717944),(1435,1153054010859290769),(1436,136352864600161),(1437,14942340134597927993410),(1440,1135007168165814326),(1441,206716307120169),(1443,1040453574143320214),(1444,8560316181430479683716),(1447,1157557610485874752),(1449,1044949476249747589),(1451,89464348038150891925479460),(1452,1720442134777831503),(1453,999917328266616967),(1454,8486529194685113376822),(1457,66498484090639526938181777),(1458,72845344585069535083765900),(1460,2039860),(1462,14020088513050138124341),(1464,981886983952621719),(1468,9445872513900143747292),(1472,8892375604549394137252),(1473,995364245246640188),(1476,111225344855152483302383633),(1480,549707643542606596470253682822),(1485,75264081699513687138377782),(1490,4612194980714980483113),(1492,2941237),(1494,8449631216137508806790),(1495,9445872513899338244253),(1498,11363649243207575085076),(1501,9076883578784056991945),(1504,13909394532861196697679),(1505,1067476821644779680),(1506,8302025743298712903840),(1509,1387144422915194909),(1510,14362935417),(1512,487301963811353665401371977905545115148292),(1516,8117414157133615906949),(1521,8301958181607116439685),(1523,136350046027841),(1526,1108003719927685270),(1528,905310946343420049),(1529,36875853429412795251048468),(1532,136904499298368),(1536,14130701413602044952646),(1537,13134545706773056495657),(1539,1013431976714641553),(1541,15089914069593136472110),(1543,8855464099249048592480),(1544,9150598491985956544632),(1549,1387141674270367764),(1550,11363487112521276694548),(1551,8560257636834548449415),(1554,9150598490336890331256),(1555,58336574457153459776979076),(1557,138003609215111),(1559,1711436585126060123),(1561,1720443784716410974),(1562,13577312605488242360365),(1565,113945870734198511432958029),(1566,222108462882860),(1567,9150598493085333971064),(1568,8302021209459294126227),(1569,9335178533710396661980),(1570,77380587539282836839481501),(1572,2535563672460207005706293258600492),(1575,1153058410315161801),(1578,309517049787010571166598676524),(1582,109964048392256),(1583,9335169517714511872120),(1585,9187564039927510933664),(1587,3800484172986658922516),(1590,9187527987482803634230),(1592,51177427936563469212387985891740778502),(1595,604184865318429932429323190405),(1599,9335151509363719110844),(1605,42540427911505465924779328036943560866),(1607,9335065932723052347456),(1609,1153045213558153375),(1610,125356540198977),(1612,7748182557097831983063236356874284),(1613,136905304703030),(1615,136905304703041),(1616,136902620020801),(1618,100066161860662),(1620,1153045214430625949),(1621,1387144423049437213),(1622,136904633532481),(1623,9335083938325132976273),(1628,123157516910657),(1629,136904230830145),(1636,1029999361982862476944028876841),(1637,136901411995702),(1639,136902620020800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeec0fe805b0705 0xcc49481bd058e 0xcec02b857103b6 0xee445c82d51256) (w 0x234416c8933059a 0x234416c893312b6 0x24a42bd82c88067 0x766197886a83a3)) (q (w 0x2b7401c836f0431 0x1efc14a880b0a72 0x3143a786fd078e 0x1ef4370892d11d2) (w 0xcc33887b50f02 0x76401941e7837a 0x86406583c68433 0x3dc16481e7022e))) (q (q (w 0x74433887bd0dc2 0xcc49482871232 0xcbc41641d18582 0x6ac44e41e78066) (w 0x1ed43d780b90ce2 0x2fb40af89bf00a2 0xa744b78c1d08ee 0xa3c31e864f0ca2)) (q (w 0x31433686670066 0xddc11b40b9826e 0x1614495890903da 0x19c410cc9310ae2) (w 0x74439c87b515a6 0x8ec16842578066 0x1654372849f1262 0xac40da848b1212)))) (q (q (q (w 0x3140e88257137e 0x24aa12bc03305f6 0xd441d8823b1392 0xdc424f84331262) (w 0x122c48485950dca 0x3074158862f036a 0x8ee01982fb018a 0x1ed433885810431)) (q (w 0x5d43f5823b137e 0x2e443881d304ae 0x444019866d0cce 0x79c4ee81d10592) (w 0x16e461989348173 0x4141ac83e71262 0x19341d884d51256 0x1964324863b0ca2))) (q (q (w 0xdc4593838f15d6 0xb9c24586e51212 0x217405c880b15ba 0x19b40f3866703a2) (w 0x2ccc21886e48173 0x24c449589090622 0x4162c085710b0a 0x8661b8859d1141)) (q (w 0x45c0b488f310d5 0x24c413682c10172 0xcc2ca86e50432 0x199c164810502ae) (w 0x6e40e8866d03ce 0x199c08282c88173 0x19c40f3866d03a2 0x2e605c87b3020b))))) (q (q (q (q (w 0x2e43eb89d70209 0x3ea05cc95b01ee 0x2e465c4105825e 0xcac01940b98066) (w 0x2e465d89328373 0x32ec01940b98066 0x79e165893283a3 0x7fa0e8c1d11265)) (q (w 0x2184601423b8e02 0x122c0e84257837a 0x2e403482659212 0x7fc0e980fe850f) (w 0xcbc3de882d0e12 0x9ac02d85710ce2 0xcc03c80770fd6 0xa74336812f1256))) (q (q (w 0x1c43d781b91172 0x79c14380b904ca 0x8ea019c1b91172 0x74205cc56d0266) (w 0x1b5207fc03312b6 0xbd437741b98bda 0x26c4010820283a3 0x9e42c385d71916)) (q (w 0x3c009809c83cf 0x131c26080098012 0x7fe2778a6a8027 0x276c1a682550135) (w 0xe4c20a8867072a 0xa14310409b89de 0x22d2101c6050bba 0x254404e423b858a)))) (q (q (q (w 0x177c31042658ece 0xcec41d4287886a 0x2a5c00442d1918e 0x2a6c178800885ab) (w 0x22173c19f152e 0x91424a852507e2 0x208414481e8848b 0x3e2144c7ff0fc6)) (q (w 0x100c40742f188a2 0x1c006809c85f3 0x85452140078022 0x7441bc81c2801b) (w 0xe041ba82368023 0x7941c6837b00f2 0x85429241c39322 0xd3621a800883cb))) (q (q (w 0x29721b5cc031175 0x9540f9436f887e 0xdde0c98b6283e7 0x71a1c0c2d30d55) (w 0x10921c1c52d0b16 0xda41a843b987fa 0x13e02781f28777 0x2aac2c581df0139)) (q (w 0xb3445741f38a5a 0x601d8000877f 0xac201dc2910abd 0xb3446943c588be) (w 0xf241e287f88797 0x73a1e2c2fd037a 0x2ac1cd40898112 0x7a43f140ab8542)))))) (q (q (q (q (q (w 0xcac2d941e9918e 0xd161a286b08793 0x221eec28f0e95 0x57c27b814b16ca) (w 0xc5419080930ab6 0x1c50b81810206 0x25427b81648127 0x1d2a081c1810206)) (q (w 0x59412a82a10c2e 0xf020afc0f70cda 0x21c21c83770122 0x285c08180930012) (w 0x13340044091800e 0x24650b81030122 0x169c004812306a5 0x60c18e8a1706be))) (q (q (w 0x8341564093800e 0x30d41b741038556 0x60631d86aa8247 0x8fa106c06710d1) (w 0x231212ac2c905b6 0xd7e19583538592 0xdbe2f08c7f038d 0xf060de886111f5)) (q (w 0xdc424f87570111 0x1e943a786848113 0x9b439c873d137e 0x1fc43d08b8887cf) (w 0x271c3e381930f02 0x254c2bb85310b82 0x15dc4cf82ed0a16 0x254c13685010682)))) (q (q (q (w 0x3ec49e43e982e6 0x5fc07888a287d7 0x31422f83e91072 0xfac259881704aa) (w 0x12c44ab8b39025e 0xca40f143e98946 0x170428541e382e6 0x272c17681e30d9a)) (q (w 0x2534280834102e6 0x251c09783eb0aee 0x14ac10d417392a6 0x1b244cb81590012) (w 0x20e450b80f10b2a 0x4bc1c683e902e6 0x14041a084a31672 0x205c258895704aa))) (q (q (w 0x5ce00389470966 0x2720f1c321039d 0x2cca194c30f1556 0x3c459a89970a56) (w 0x4bc1978839142e 0x12c44ab81731672 0x1c4a384b3102e 0x64e0c989f682e7)) (q (w 0x3c445182f10d59 0x314197883902fe 0x2ce425988170682 0x1e942f7810887d3) (w 0xfae2b6873d07ce 0x1e342e08ae302b1 0x268a1f6c69f0d9e 0xdc42f0820f039e))))) (q (q (q (q (w 0x17b41f6893d188a 0x16543648aab0012 0x20e450b817f01e2 0x15b459c83e9065e) (w 0xd04251895304da 0x12c44ab82550a02 0x1c0b984b3102e 0x1e5414786fe841f)) (q (w 0x7c40e986e713b2 0x98a147c5290ace 0x29f4437830d1326 0xa3c25784a50bee) (w 0x1fc40bd826b064e 0x24f463388c50122 0x2cd400485db0112 0x20e450b80f10b2a))) (q (q (w 0x116c2438915065e 0x23fc4a682550946 0x12cc40b84b112ae 0x22f2044c20f02e6) (w 0xc465640918656 0x1bf2107c08902e7 0x1e7c37089651356 0x2cec56681090f52)) (q (w 0x75c389871502de 0x15b419381c103e2 0x2b4a131c26d0bda 0x71c1f5864715de) (w 0x240bd84230bc2 0x20842ca8a1703d2 0xb2c45d88b518da 0x98c19784a3090e)))) (q (q (q (w 0x116c231832b0b66 0x29ec32a84a5095e 0xcac46141e982de 0x7a60f48c9e851f) (w 0x7a419582cb1489 0x83c04484b104aa 0x83e4978a0283d3 0x83c165832b1681)) (q (w 0x24aa044c08903d2 0x22b411241e98806 0x32a41a6820f8d7e 0x2aa12ac5e90d7e) (w 0x14742048473042a 0x2421a8ca8861b 0x1acc01985e902a6 0xfa60448032869b))) (q (q (w 0x1ea43538741063d 0x105c10a810904ee 0x9de28f851b02d2 0xf9442f81e30c6d) (w 0xa7c13e85e1175e 0x32a453082150012 0x54c32a8665032e 0xfa416d86b503d6)) (q (w 0x78e04484a3069a 0xa7e21684370011 0xb741958a310959 0x105c00183e50cee) (w 0x2c5c533839b0bca 0x6b428f851d0c9a 0xc4278899d13b6 0x9540cb82cb0cca))))))) (q (q (q (q (q (q (w 0xb2c33a8255800e 0xfa40f18a850946 0x181413d828683c7 0x85c1018689043e) (w 0x176c21a8045046a 0x195401885e90012 0x11600381530d6a 0x1492101c32b0ffd)) (q (w 0x2a1421a84bd03b2 0x1afc10780450012 0xcc1a084a30bd2 0x9dc2788ca4808b) (w 0x158419588c30bda 0x1ad40a984530596 0x76633280310caa 0x12f4101c2cb0405))) (q (q (w 0xcc25181d9150a 0xb6c0188cad008a 0x22019c08903c6 0x13c40c285a10a42) (w 0x10ec52140458d72 0x209c31f84a083c7 0x2c440af420f889e 0x194436286ab062a)) (q (w 0x3c42e786490c76 0x1bc055415f800e 0x2421a8bc302be 0x1474533820f042a) (w 0x13c44ed80f10a3e 0x1be00381970682 0x224499823597ce 0x2213bc0330946)))) (q (q (q (w 0x1ae4301812d03fe 0x9ee25e895683ff 0x2f9a143c0f7047d 0x7fe0ff831589e2) (w 0xf9c3d285f30841 0x2b4c4e585830e7a 0x309448a87f10592 0x62c28e800d082e)) (q (w 0xcac4628be711fe 0x2314336882705f6 0x206a18fc9530656 0x173c33480750d02) (w 0x10f4612844f104e 0x5a40ba851d0fe2 0x12ec1438473063e 0x7fc06583150956))) (q (q (w 0x205c1a084a30d1a 0x224019893304ee 0xcc13b881704f6 0x234425888de8067) (w 0x1c0c183d280eb 0x16fc4ea80188113 0x6dc50a8a8a8307 0x15b40ed87e704ce)) (q (w 0xce4199812284cf 0x48e2f687230f4a 0x222072c30501c9 0x226003831d0396) (w 0x24f20e5c2c51189 0x315213bc30711ce 0x51434781e114ca 0x1e3c3d280e503a2))))) (q (q (q (q (w 0x1f6c3eb87d90dc2 0x3962b6867d14de 0x2a0a0a2c5f51625 0x15042a185c10a4e) (w 0x2d4c1db837f004e 0xdfc371402786ea 0x184413485270f3e 0x9c20b82150612)) (q (w 0x9e32b859f06ea 0xb20e8c0331305 0x191c159823d0752 0x22641b885e10d56) (w 0x128c5ec8b390b2a 0xcc46e8195063a 0x255c50b80f10cb6 0x24cc0e884b3102e))) (q (q (w 0x78616281be805b 0x237401682699072 0x4424402d8066 0x16d4064845f0b8e) (w 0x319c2df8a51019a 0x14a416288c50522 0x253401988dd08c6 0xacc0c04001837a)) (q (w 0xe344cb852b0436 0x2b7c2438915025e 0x128c0788bd900c2 0x12cc40b8195063a) (w 0x336003803311ba 0x1820c0c4871265 0x354434810703de 0x2dc2083c38d0cd2)))) (q (q (q (w 0x228c35582390d12 0xc740838151138e 0x942083c12f032a 0x20c0388155005e) (w 0x11dc2e6824d10d2 0xe34083863b069e 0x19a40668181122a 0x24f456b8001128e)) (q (w 0x205c18e8195005a 0x128c4a981d10966 0x255c499803311ba 0xb60df88388003) (w 0x12cc40b808904d1 0x128c4ab8001156e 0x12c4499803311ba 0x5413d40019266))) (q (q (w 0xbe000803311ba 0x20e2041c6c305cd 0xcec1ca84730156 0x5bc4a380e509aa) (w 0x544ab819f129a 0x21a406282c5118a 0x254c48a80d5049a 0x401788170106)) (q (w 0x2260e8803311ba 0x2241cb89db02b9 0xb14462893d12a2 0x21a401988dd0002) (w 0xd42044c02f102e 0x46c1b483370a1e 0x17402a8947122a 0x314434808918ce)))))) (q (q (q (q (q (w 0x544ab819f129a 0xb14462829103a2 0xbc40b808312a6 0x15601988dd0002) (w 0x276c28e8acb1035 0x128c19d883909e2 0x15416288c5033e 0x15601988dd0002)) (q (w 0x20e4078820f0019 0x67c25180550676 0xbc40b82c5118a 0x15601988dd0002) (w 0x18428f834b17b1 0x20c0cf84f101e2 0x231402a815d00bb 0x40178817058a))) (q (q (w 0x601984a311ba 0xcc46884b31001 0x22ba017c00105b2 0x140c09940558596) (w 0x319c081871d0246 0xa440ed833908b6 0x236c2b682cb115e 0x4dc46b836302de)) (q (w 0xb6425784a50d1a 0x22bc0c188d28113 0x2adc30482cb0b36 0x74401780750112) (w 0xd8c16c84a311a2 0x1712017c0330002 0x17843518649133a 0x22bc004818311a6)))) (q (q (q (w 0x19540a982cb14c2 0x199425e8a8512ea 0xb64251850106c6 0x1d616c880105b6) (w 0x6b45338b170155 0xcec41184f113b6 0x1d44e882cb115e 0xc416c802f0a02)) (q (w 0x1c25180330002 0xbe59c89328003 0xce17a83050e1d 0x1f203ac6670011) (w 0x170c0e6407d8be6 0x13c3a54089837a 0x13e15084010ca2 0x2ae23c820f1131))) (q (q (w 0x33623c88270011 0xd92072c007043d 0x1c1e74107800e 0x48e003894e8237) (w 0x632099c0070ec5 0x1c2954153800e 0x60e00382ee8303 0x2c5a0c6c00704f1)) (q (w 0x1c2c641cd800e 0x7be003859683a3 0x79a10fc0071369 0x2b5c0444007800e) (w 0xf7c0404089927a 0x4f409f82e3003a 0x1f3413882610dbe 0x254c42d88e30202))))) (q (q (q (q (w 0x764ab82fb129a 0x592040c38d057d 0x2ea437e404f809e 0x23141488841027f) (w 0xf8c30541e7858a 0x1bd43cf813b158e 0x464453879513ba 0x136c553816306fe)) (q (w 0x17b42b684d509ae 0xd9c284411981e2 0x126435541198232 0x2b7c00481630d0e) (w 0xbb42e085d507aa 0x1e7c15583030c16 0x46428288550e3a 0xccc07881890b2a))) (q (q (w 0xa4419d88390672 0xb140f388c512d2 0x32c34688ff0002 0x4662f6856d102e) (w 0x4ee07b80f10059 0x1f9c11681b7054d 0xb7a116c29104ce 0xdc43eb83b10f1e)) (q (w 0x135c34188990d62 0x141c17b4239891e 0x8e43f3822d0606 0x24f419d88390b2a) (w 0x1dc16281e7118a 0x106c20e84230fe2 0x42f68119082e 0x205c06588ff129a)))) (q (q (q (w 0x260c4a989470ada 0x46649988dd005e 0x135426e8aa71071 0x309c036889883cf) (w 0x66c07885950cce 0x5dc3f8815d00ee 0xa4437e87250eea 0x205c00082c5118a)) (q (w 0x254c082893d03ce 0x24cc46e89830196 0x4bc1c68669102e 0x2312036c02f0232) (w 0x79c1bf82c5114e 0x1f0c4ee89651866 0x260c2b684b70bda 0x254c46e8817128e))) (q (q (w 0x254c08282768233 0x1b44ab81191306 0x1b64998817005e 0x18bc5e5411986be) (w 0x277407b85ed0dce 0xd1c39b8739137e 0x231408c826d0ada 0x5e44a989470656)) (q (w 0x24cc036881705f6 0x20e456f8aa68233 0x1e41bd89bd065e 0x26fc6554177871a) (w 0xbec0bc8ad30e72 0x118420b83ba8337 0x111c26a80cb0a12 0x2b9c3ae8775168e)))))))) (q (q (q (q (q (q (q (w 0x231439c873f01ee 0x4640bb819b15a6 0x1b40bc82fb005e 0x254c40b80011266) (w 0x1b8430d81ca80db 0xc1c33e86950f9e 0x446e801512ae 0x205c036832b0233)) (q (w 0x7d20cdc35302ef 0x1b408c819b0682 0x62c027422d902e 0xc545f3804f81ee) (w 0x205c03681190336 0x6ac4754239845a 0x1ce449e89bf0bc2 0x1fc40ba83471396))) (q (q (w 0x184031863b0c9a 0xbec18a8c5f0b9e 0x23b4004895304da 0x32c33680f7104e) (w 0x5b44ef883880c3 0x184362801d02d2 0x241a080010196 0x19b407b882711da)) (q (w 0x66c1168239003b 0x18603688170232 0x317c28e818b17cd 0x62c5274169862a) (w 0x29bc19784d51072 0xaec33e87c312ca 0x254c0b489570d8a 0x11e408c89470682)))) (q (q (q (w 0x19b407b80cd085e 0x5a400e82c882d3 0x18408c8177118a 0xa8a00ec81700da) (w 0x205c18388c50b5a 0xbc00a89570cfa 0x18646e82c511ba 0x4661a9806d8656)) (q (w 0xa120b4cc5f03fd 0x19243528233042e 0x10ac5f688670c42 0x131c62f808d081a) (w 0x1ae44b485d703fe 0x3dc0178341003a 0x32c12b893d0cda 0x46440b806105f6))) (q (q (w 0x251c48a806d118a 0xe845e88bca80db 0x6dc0dd86e113ba 0x27cc3e787c30202) (w 0x15cc17d867d0e42 0x1b44ab808d8196 0x253447f8001128e 0x18408c8817122a)) (q (w 0x317c2fd809a80db 0x18400e86b903fe 0x2e0204dc06d005e 0x24f41b481b50b0e) (w 0x32c157810113e6 0x3dc47688271132 0x4195867d118a 0x205c17d8915003a))))) (q (q (q (q (w 0x19a40308119005e 0x18604d895700da 0xcec06e81671071 0x1ca424c84d10b6a) (w 0xa8c343871d16f2 0x3041768b3504b2 0x84312861d10ea 0x24f42ce818d0bae)) (q (w 0x205c35d80cb18ce 0x251c46e8061003a 0x1f3a010c983118a 0x255c18384b701fa) (w 0x24cc40b88c50042 0xeba010c8dd058a 0x167410c849f00e2 0xb8c3908b0680db))) (q (q (w 0x3cc509813d068e 0x1e1436f87390f9e 0x1c944df86e113ba 0x159c1e3871d0e46) (w 0x32c036893d037a 0x199c44c83d50592 0x165419588c50cda 0x4197883901e2)) (q (w 0x251c030801d0c0e 0x8440b817905f6 0x60459940219266 0x3c43338997166a) (w 0xb404dc12f0cd2 0x30600e80610042 0x2b9c234864d1775 0x3ce1c6866901ee)))) (q (q (q (w 0x184010809b0182 0x319c0e54021803a 0x226402b86dd127a 0x67c4b986c3152e) (w 0x18401080cb003a 0x72060c947102e 0x84143847902d2 0xda408040fd80c2)) (q (w 0x40d88079093a 0x1840108817003a 0x24f208cc0fd12ae 0x4641e380cd0dba) (w 0x1f3c46286e10cda 0x3f44ab87210656 0x30446e82fb050e 0x205c065801d0002))) (q (q (w 0x2402060c0610042 0x3040978805112a 0x7403080210876 0x79c3c8821e803b) (w 0x21c0a9402189aa 0x105c21187f100ee 0x117447d85d480c3 0x40c0308c350c16)) (q (w 0x215438e877f0f3e 0x2ca444c83d50042 0x4dc4a68957142e 0x65409d8aab0522) (w 0x17b42b683390666 0x260c19d88390b2a 0x7446e82c5118a 0x47418d8b3a8043)))))) (q (q (q (q (q (w 0x15b42f6826f0846 0x2fc41068ade80c3 0x1c4c03087f103de 0xce4010867d1086) (w 0x4ec19d88390666 0xb1446282911306 0x253447f800111ba 0x562010c953003a)) (q (w 0x2264067821f0436 0x285c08b8aab1652 0x1860bf80f10b2a 0x1a408982f11201) (w 0xaf40bd87f0810f 0x31443482fd00ce 0x21c030811712ae 0x16543338aab1132))) (q (q (w 0x231441c866d02fe 0xd7c195813b065e 0x401083410d92 0x251c4a98933003a) (w 0x1b449e4021805e 0x33c10f8c6715ee 0x20e40788aab018a 0xb1446280210676)) (q (w 0x23740ca89471306 0x28b2060c02f003a 0xd6449e81bd0ace 0x58c31e864f15be) (w 0x240402d812115aa 0x2aac060830f022e 0x8419d883901e2 0xb1446281db032a)))) (q (q (q (w 0xbc4c1801d11ba 0xe241b640c1928e 0xae40fa40fd8852 0x1e1c47d41038682) (w 0x2c9c1d8844706d2 0x3140678869043e 0x1b4043893d022e 0x199c5558b351132)) (q (w 0x74000817f0b2a 0x40c462866d01ee 0xbc01080c106be 0x860608be7128e) (w 0x88a043c35f1305 0x20e407880c189e2 0x65c16288c50676 0x2a52081c01d0042))) (q (q (w 0x3c411141198d8a 0x237411a8c1109de 0x7401081970206 0x40e08188dd17ce) (w 0x3c4278835b0155 0x78446e40ab832e 0x40c0558839023b 0x2f9a09dc01d0042)) (q (w 0x4ec00e81030156 0xe4c60840218042 0x4ee4ed805d0207 0x74037810313b5) (w 0x4ec016406f8042 0xbc01088dd058a 0x19444ec402d803a 0x33c43482d703da))))) (q (q (q (q (w 0xbc0378be68207 0xc741c0402d805a 0x31410d808912ae 0x2264082863b0302) (w 0x199c4cb82b31146 0x19a400080f10b2a 0x254c010838d025e 0x21c016801d032a)) (q (w 0x6044cb402f84d2 0x2f9c09780f100c2 0x1b2449e8ba512ae 0x84016801d020a) (w 0xbc46e808712a6 0x12408181f480c3 0x2f1444c827d07de 0x21c09786c50996))) (q (q (w 0x740cb83370156 0x18456c821506a2 0x76017802d0042 0x26c41c80f3037d) (w 0xbe0168021003a 0x2b64402810d1201 0xe3400e8591005e 0x76010802d025e)) (q (w 0x32ec468402185b6 0x88a016c2d9090e 0xbe07884f10316 0xc402a833b1046) (w 0x277c2f2404985b2 0x1860c589db152a 0x1be00e832b0091 0xb2c35a80611949)))) (q (q (q (w 0x30f204dc2250062 0x10842e5817d0dee 0x1d043d28ad31516 0x23439087cf0f96) (w 0x26c542832f05fa 0xc44be816f0bda 0x118c2d9826d0a02 0xb4024806f044e)) (q (w 0x86000801d0042 0xb64016c32b11b5 0x740108c9b003a 0xb6465088cc8043) (w 0x13f2010c01d0042 0x1b62024c291027e 0xdd401387e5087a 0x2fa013c59f0ada))) (q (q (w 0x2cec13183bd0d06 0x1c3c38987450426 0x1be0eb81dd0e16 0x7ec1db84330fc9) (w 0x1e540d3870900b6 0x149c2a0854d036a 0x17b42b681c70bc2 0x193416e408d86e2)) (q (w 0x2343638027133a 0x16540d6800906e2 0x22bc0ed833b1046 0x19941658c4f0b3e) (w 0xe7c27d82d90bda 0x125c411402786c6 0x1243f2833b018a 0xe7c27d85ed163a))))))) (q (q (q (q (q (q (w 0xd8c01388d300aa 0x242013c2d905b6 0x12616580270062 0x2b4c22081790511) (w 0xdfc2a587950e82 0x71c326852708ee 0x3c42ca81ad0012 0xcac5cd832f1042)) (q (w 0x15b4332859f0596 0x24169836e811b 0xcbc4108595035a 0x234176832b1022) (w 0xb2c16c85010d8e 0x195c2cf8665189e 0x2a141398cb8811b 0xb2c14782cb011a))) (q (q (w 0x9542ca8248811b 0x140433982cb0cea 0x23434682d90d8e 0xb6c0248665189e) (w 0x23600e8021004e 0x704193806f03e1 0x5bc1cf88bb0bda 0xcac23185b304da)) (q (w 0x6b400482cb07aa 0x9c16d80490b2a 0x26e1658ca480df 0x1be013832b00de) (w 0x1ad455e805903b1 0x22ec45c8ba5150a 0xb6c01380490656 0x74010808d00de)))) (q (q (q (w 0x9c64f801d0596 0x152010c01d0042 0x234400d88d305c2 0xb6401888cd11aa) (w 0x67401a8012804f 0x1c243a687e3166e 0x22ec0de8c030f12 0x5cc19588b9116a)) (q (w 0x182416585610b36 0x6c1b540358d66 0x89c16588b9116a 0x1c843e4832b0f06) (w 0x9c01a8a8505fa 0x2652013c2db1412 0x28c05387931676 0x9d40fe844d0e26))) (q (q (w 0x641a482c705ea 0x1b446981bd0ace 0x16540d6800907aa 0x76c19c88431046) (w 0xb6c0b782910676 0x19f446b803111aa 0x118c303825f05b2 0xb644578027073e)) (q (w 0xd619580198596 0x22ec24b81bd0ea1 0x24220806d0fc6 0x16540d687410dc2) (w 0xbf434a88210f9e 0xd4463867d065e 0xc416d82cb0032 0x22ba00cc027125e))))) (q (q (q (q (w 0x18ec165899d0b8a 0xb6433288d113d2 0x9c00c832b006b 0x18ec4ce8ca48093) (w 0xb2c02488b913d2 0x9c3328019006a 0x6000801d0042 0xf841ed83d712b9)) (q (w 0x402089568033 0x8661f818e803b 0x4020402780ce 0x126000829a806b) (w 0x156032806b020d 0x2454000847f1249 0x24941d2860080b3 0x205c46280658002))) (q (q (w 0x23625e810080df 0x21a40a4809902c1 0x2934023809e8133 0x1adc3318233010a) (w 0x19440b404782aa 0x255c02988dc80cb 0xb1402086c4810b 0x40c5851f013f)) (q (w 0x2662051c0491266 0x1f343ea86df00fa 0x32c25e85e3067a 0x23fc0298957060e) (w 0x13940248933129a 0x20e42338001124a 0x19446280a300fb 0x28e40b87f112a6)))) (q (q (q (w 0x30fc217809f0a49 0x24cc02c80010316 0x194462807d0092 0x205c3f889530146) (w 0x1d0418080a080cb 0xe9434a88c50f9e 0x1044ab83070cfa 0x440b80650946)) (q (w 0x25a032c7f1010e 0x54203ec0d501da 0x854092807d0696 0x1f60cb851f0a3a) (w 0x306c50680c901c5 0x1a543e7872f0dc2 0x3b404c40978cfa 0x1b2c451409981aa))) (q (q (w 0xe2c1ec8946813f 0x28e4a688ff06fe 0x2bd406480e10f9d 0xdd449e8089037a) (w 0x244400b80a30762 0x27c06e80e701da 0x128c12484270132 0x2534029895700fa)) (q (w 0x44928059010e 0x124499819712a6 0x5e462808703ea 0xdc442a8659128d) (w 0x239c60d893d0e3a 0x1f602c8069010e 0x19641d8867b128d 0x27e4a688ff06e2)))))) (q (q (q (q (q (w 0x2242e181450d9d 0xbd4182809f127a 0x314434806900fa 0x4492894d11fe) (w 0x24cc02c842f010e 0x18ec061407d8092 0x2444076823d0242 0x162c29683b700e2)) (q (w 0x2e2044c059010e 0x251c0ed83d904ba 0x253447f83710112 0x10bc0438001124a) (w 0x1f4024893300b2 0x4840ad88a28113 0x22449e88e70722 0x135461f84c900fa))) (q (q (w 0x7419d8839002e 0x254c02c8087118a 0x5e0248933032e 0x147c292842f187d) (w 0x19743628c930492 0x28200ec197058a 0x7441c807d865e 0x254c1378065002e)) (q (w 0x1640438001124a 0x1963f880491266 0x167424f827f039d 0x1d842308533127a) (w 0x186c34b8bf30e4a 0xe7425184490196 0x22943618c3f134e 0x21c148832b11ba)))) (q (q (q (w 0x205c183892500b2 0x62c02089570cfa 0x4024893300ca 0xd1c2f187388113) (w 0xb1446e826b02ea 0x255c1838089118a 0x1fc404380010082 0x22942334089902e)) (q (w 0x25cc3618246813f 0xd419788dd033e 0x1640448839013e 0x19400080491266) (w 0x45c36589108113 0xcac04c88c501de 0x22944a588dd1822 0x24cc0cb81370876))) (q (q (w 0x2660ab80590092 0x6f41e0845913e5 0x20144a3806d127a 0x19f404380c510d2) (w 0xa0436188dd05fa 0x255c21d8099187e 0x1244998089108a 0xc9204fc06500b2)) (q (w 0x544321808b018e 0x244409080f9029e 0xcac462809f022e 0xa0407686c311ba) (w 0x30fc279839d0992 0x65c21d80010132 0x1244998089108a 0x472032c06500b2))))) (q (q (q (q (w 0x194044c839065e 0x162c146894680cb 0xda41d883b706fe 0x12f43e6876108c2) (w 0x239c49e84490196 0x205c01a8957060e 0x2494043894d11fe 0x124499843d0002)) (q (w 0x254c02c806500ee 0x2ab407689e6806b 0x7400b825b15d2 0x1dc21e8001124a) (w 0x24cc032819d00b2 0x231200bc0350092 0x5c044401d80fa 0xa0c1f98c3e802f))) (q (q (w 0x1dc21e88a50342 0xda42ce89a4806b 0x27cc0de808d127a 0x45c062867d0946) (w 0x2374197883901de 0x1044ab8307058a 0x40438817002e 0x67402c807700de)) (q (w 0x1f6024893300ca 0x24f40de84bd13e5 0x31403e80210432 0xcbc41c80ef022e) (w 0xc1c03782c511ba 0x1dc21e8087102e 0x1044ab867d00b2 0x24cc032819d002e)))) (q (q (q (w 0x21a2010c0010092 0x1ba408b8c11004e 0x21c01a81f501de 0x67402c8077087a) (w 0x5c024893300ca 0x740ae80178042 0x18ca00bc0171072 0xb6446b401d8002)) (q (w 0x9e23e801c8043 0x4542865d13f1 0x138c5484035802e 0x26a419986930083) (w 0x1b844b287cf1866 0xa4419c82ab0e3a 0xb6446d40498cfa 0x18cc16c8c5c80b3))) (q (q (w 0x1832032c0170002 0x332a037c0170002 0x5c1658017074a 0xb6c00b4077806a) (w 0x11943ea834480fb 0x238c2f6828d0372 0x22fc06584bd0bc6 0x36418380910656)) (q (w 0x5c018801d04da 0x1f403b8035051e 0x5a00ec0170596 0x80c400407785b2) (w 0x7600b801d00ee 0x1cb203bc2d91045 0xda42da84611892 0x149c0dd8a4101be))))))))) (q (q (q (q (q (q (q (q (w 0x26fc3ae82e9055a 0x12418280331992 0xce40ed82910892 0x15b42f683330cfa) (w 0xe1458a82968093 0xcc34882130b92 0x332404b884312be 0xce4199804908b6)) (q (w 0x195c2cf867d0bda 0x22bc148820517f2 0x15b4010816f05b2 0x19403782cb06c6) (w 0x8601a80171306 0x32640dd86d71801 0xac43178295162a 0x19f40dc82ab0e9e))) (q (q (w 0xc9c19685ed0ada 0x2c54249403385fa 0x47c2e4878d0066 0xe14376890f0a96) (w 0x18bc14a887d187a 0x17b42b682ab0e9e 0x6e4193832d065e 0x104545403385fa)) (q (w 0x25943d28c331352 0xca020c7c30f96 0x104390807f08b6 0xd040b9832d064e) (w 0x18cc0b7826d05fa 0x5c000802100fa 0x7601a801d026e 0x5c00e8c9f00b1)))) (q (q (q (w 0x86196887c803b 0x2bc004806d15fd 0x62c63189a7092a 0x1afc01880011926) (w 0x7421d80170b46 0x7419d8076803b 0x11fc66782cb115e 0x18cc4c1802701fe)) (q (w 0x9e00b82d90002 0x7404d40338656 0x9c23f807d1402 0x4319847d01fe) (w 0x3fa000c033002e 0x12240004017891a 0x249c02988ce803b 0xce2458000804f))) (q (q (w 0x401ac4891255 0x11650b80448083 0x1742003c6bb000d 0xee430940498bee) (w 0x7a440740598baa 0xbcc15540659292 0x9c48c406f8526 0x1f610a8b3080ef)) (q (w 0x2ec358407f95b2 0x272043c5f903ae 0x12d4253406780ce 0x1ef437082288113) (w 0x73204bc7b512be 0x8ec4664099841e 0xd740cc8a6e8137 0x257c4ee896514b6))))) (q (q (q (q (w 0x19c43da87b31876 0x430385ed0ad2 0x10c467409f8cfa 0x15ec0ea88d48087) (w 0xbf401040a18ae2 0x1ed404b80108147 0x2008c7bd0dc2 0x1b841e240978902)) (q (w 0x15ec33887bd0f6a 0x114409a40a78002 0x2ae334816b01f6 0x21542da8b1f114d) (w 0x241c2bc891a815f 0x22dc19580428173 0x405fc0ff0177 0x30c12180fe8187))) (q (q (w 0x31e16480790ac2 0x3fc49380bd00ed 0x2b640868b48817b 0x31c4918931071a) (w 0x270a063c56100f2 0x92c04180c98656 0x26e44c4867d0d36 0x5406440dd8002)) (q (w 0xb244dc80dd158a 0xbfc00080c70172 0x13e205cc001018e 0x2e4063c8bd00ae) (w 0x70c05f40b98592 0xcc45a40bf8002 0x37619586988193 0x2fc064800100ae)))) (q (q (q (w 0x1d7a05cc2c90172 0x2e406340bf8216 0x1e403f40b98592 0x15844828c0f1236) (w 0x1fe00085750c0e 0x26ea061c2c90185 0x40e186070656 0x31c02b88cc818f)) (q (w 0xb2403f80c30386 0x1fe00080b90afe 0x1fc048c2c90121 0x31c02b8a1e818f) (w 0x405c860700fe 0x2e6164814080ff 0x31e17580790485 0x31c164832b0515))) (q (q (w 0x15c34c40df8002 0x31e06380e18002 0x38e4638015115d 0x1f2063c0df018d) (w 0xa3a03ec07906f6 0x15c46d40df8592 0x30e06180c701be 0x31e048805711a9)) (q (w 0x10a061c0ff0186 0x433e85c316da 0x37c05c807681bf 0x3fc33887b512be) (w 0x30c03f891b0002 0x1f656c807c80ef 0x24403e82c90191 0x122c414409180ee)))))) (q (q (q (q (q (w 0x246195809081bf 0x382073c6990001 0x5458c407d80fa 0x1dc048807c81c3) (w 0xc142fa833480fb 0x6a43da8bc105ea 0x40b786710eca 0x25242e1867d1282)) (q (w 0x1f449b88d5002a 0x1dc061807f0122 0x10c000407781fe 0x70c064407d8172) (w 0x39a03fc32b0592 0x1dc03e807f0386 0x1de07f80c700ae 0x152424480010902))) (q (q (w 0x165403a407d8002 0xcac1e1407581e2 0x22da03fc001012e 0x1fe04b807f0592) (w 0x236420b827112f1 0x301c01b851d0fc6 0x276c0c584f103a2 0x1eec3d2832f1042)) (q (w 0x118c03b80010ce2 0x208201bc07f1172 0x22e401b832f005e 0x7403e832b118e) (w 0x2b84469402f80fe 0x236c31a864118ee 0x2dc413811b0752 0x58c0068a43079a)))) (q (q (q (w 0x19bc58181d10d5a 0x13c40c580f10002 0x208c34c89db06fe 0x22bc46888df0676) (w 0x19c43d989dd005e 0x118c00e80770002 0x83c186400d80fe 0x21ac3ff80f109e2)) (q (w 0xcbc1d584a31042 0xcac17e88b9147e 0xbe03f800100fa 0x13c410781cd0d31) (w 0x208c01bc9db01e2 0x178c4008afb0676 0x7401788af11a2 0x1fc33887b5001a))) (q (q (w 0x2364096400d8002 0x3f4481801d1172 0x25642b480790432 0x22f4463856f16ba) (w 0x1fc03e80010656 0x222c096402f801a 0x864004801d11a2 0x27ac50f807901fa)) (q (w 0x1f401788df0aca 0xbe006800100fe 0x23431f80bf0ffd 0x3ac1b6836908ea) (w 0x254421d849d09d6 0x122422788b904ca 0x1e410c80fd1206 0xcac2b78b5d12b2))))) (q (q (q (q (w 0x1584000807d00fe 0x147203bc02f001a 0x274421d84eb043a 0x81c400801d11a2) (w 0x1e407e82190d36 0x22bc2b289eb143e 0x4017867d00ee 0x342b0807f00fa)) (q (w 0x202c00a8818801b 0xb2402b800c805f 0x1de00e80fe801b 0x1e629786610ca5) (w 0x2aac18782f10305 0x1f607b82b902fe 0x343a7816f0041 0x3433781f48043))) (q (q (w 0xcbc1cc407f8002 0x302c3cd85d30f82 0x21c3bb81cf0a82 0x554032808b07ea) (w 0x4dc28082ed05fa 0x27743da8781032e 0x1b843a787b312ca 0x400686710f7a)) (q (w 0x19626a84c907aa 0xcbc0e9854f1061 0x194155862f07ba 0x4bc1bf83a7075a) (w 0x2aac1ad840b14f2 0x16cc33680cd00d2 0x3dc08b84630572 0x1b8403b819700fe)))) (q (q (q (w 0x19c43d989dd0f7a 0xddc00440658002 0x37a043c19714d2 0x4032808b865e) (w 0x2ad442287f280cb 0xbf4152820104d6 0x1b403c4091801a 0x433786c50d16)) (q (w 0x5c43f74079801a 0x2ad43bb873b106e 0x24403c884505f2 0xa74228812706fe) (w 0x149426a8a79025e 0x8541ad84c90816 0x3340c980691556 0x16c41382b9026e))) (q (q (w 0x1ef43848197022e 0x19c43d9896513ba 0x19b407b8001001a 0x194045807700fe) (w 0x10d436240658002 0x299c28f851d0012 0x13c44ed80010cde 0x24426489388123)) (q (w 0x3dc3368827032e 0x1a840af409793b6 0x132c02281eb17b2 0x13437c809d012e) (w 0x1944ed84f100fa 0x3dc08b80010cde 0x11603b819700fe 0x2c9c31d8a0f165d))))))) (q (q (q (q (q (q (w 0x112c0fa82b30436 0x343378069043e 0x19604e80f50002 0xbb4032808b0001) (w 0x1d3c1e480a30042 0x5bc33887bd0dc2 0x3142318001001a 0x35404e80770072)) (q (w 0x283a010c045019e 0x2c9c159821b0c76 0x242032c09d043e 0x13245e18147141e) (w 0x30ac0a1800f02c2 0x83c581839700a2 0x3d401089db09e2 0x33c06a809d0a6a))) (q (q (w 0x8603b8197008a 0xcbc3fa85e31075 0x433887b50042 0x13bc5d68652808b) (w 0x29e437c829d08a2 0xa400040518cda 0x1a240984029801a 0x1ac04e856b00a2)) (q (w 0xe432d811713ee 0x32c1e38c71105e 0x19b4413800d02de 0xe63fa82fb01ee) (w 0x18c4188b2b106d 0xdc4059849f0026 0x6d406f8479019a 0x3074158882f0c56)))) (q (q (q (w 0x1f7401c80c5078e 0xbec19680290e66 0x19b407b832f0fea 0x25941e4804500fe) (w 0x19c43de87b30dc2 0x1dc2318001001a 0xe3436e40398042 0x32c1e38b19127e)) (q (w 0x1c844ef88190d8a 0x209c04884a309a6 0x19bc426807f0cda 0x62c07889db0042) (w 0x1ef437080770072 0x3433887b512be 0x2c445c840458002 0x1540c0804f11da))) (q (q (w 0x62c00681171596 0x173c32880f10df2 0x103c52f404f89e2 0x4a028c16510e2) (w 0x6cc14f808f012a 0x13c06d802500a2 0x1be42e788270ca2 0x84022807f0cda)) (q (w 0x13c40c580f113b6 0x273a010c0770072 0x45c336804d0096 0x9607b850113a2) (w 0x8400080710d31 0x42c03c85248073 0x11e40668215025e 0x29e414e8451024e))))) (q (q (q (q (w 0x209c006809d00f6 0x11607b81170cda 0x1be404384ef0439 0x9401c809d008a) (w 0x3dc08b882705da 0x14044e8807f0cda 0x1fa01cc02100ee 0x1560108077004a)) (q (w 0x16002802312c1 0x21c534814b008d 0x274022856b053e 0x1a542518055000a) (w 0x257c46f867d0072 0x209c00086710f6a 0x1fc33680f7022e 0x1dc010850113a2))) (q (q (w 0xe63bb88d48047 0x4bc1bf84d511b6 0x29e437c8845008b 0x94043809d00f6) (w 0x19c43d9896513ba 0x132c0028001001a 0x19b441381170046 0x14044e8807f01ee)) (q (w 0x234a012c02100ee 0x18ec3268a350a8a 0x11dc1ee87fd07ea 0x1340258961001e) (w 0x1b8400585350c1e 0xbb400086710f7a 0x340128321039e 0x45c01184cb000a)))) (q (q (q (w 0x1fc07b866d104e 0x8403b850113a2 0xe9c35083f68017 0x2434c8215151e) (w 0x29e42b58a670296 0x14012800b013a 0x408b80230996 0x1fc07b866d104e)) (q (w 0x1dc010850113a2 0x6f40d78460800b 0xec4469844706d2 0x8541c78951164e) (w 0x1e043ae87bd0dc2 0x3401086710f6a 0x3dc33688270002 0x314000869900ee))) (q (q (w 0x274010807f0226 0x2e00280d5019e 0x1941d8854711a5 0x1ed410a838f12a2) (w 0x44c000800d0ce2 0x19b44138535001e 0x27403b807f01ee 0x237c00280d5019e)) (q (w 0x434c80210016 0x14044e880370042 0x16000802100ee 0x84000860f0d31) (w 0x8c4000400b81ee 0x8e01080051002 0x29e2012c37f0071 0x274445851d008a)))))) (q (q (q (q (q (w 0x33410a8a8f0026 0x2774280847900e2 0x433887b312ca 0x1dc07b866d104e) (w 0xde010802311be 0x3dc08b800b0d32 0x4411833b115e 0x1444236400b8042)) (q (w 0x1a410a8b5b164e 0x14d40078033119a 0x237c07b866d104e 0x3e03b80210046) (w 0x174c24187c111a5 0x1e5c19f877711b6 0x235403986d30e2a 0xdcc5f1837f071a))) (q (q (w 0x1ed43c0850102de 0x1bc3d9896513ba 0x19c43de86e10606 0x237c23c8013001a) (w 0x19b406683d50046 0x200419d88af01ee 0x8446b8001000a 0x310c469403380ee)) (q (w 0x1ddc34f868911b6 0xdfc26a85110262 0x29e437c856b11aa 0x4c019809d046e) (w 0x25944ee87b508f2 0x209c00686710f66 0x3c06580f70cda 0x1dc01188df0016)))) (q (q (q (w 0x2004411833b115e 0x1a640108001000a 0x2c08a80210002 0x2c00286808017) (w 0x236c0128a78801f 0x222c06d823709aa 0x2a3c01980130a3a 0x140423c80cd042a)) (q (w 0x19c43d9896513ba 0x1dc07b866d104e 0xcec457802311be 0x8400080051046) (w 0x4e005800f018a 0x1a62012c02101cd 0x44401080010026 0xdc01240138016))) (q (q (w 0x2c0078013021e 0x84411833b115e 0x294c04a8c8e8017 0x14401581b3053e) (w 0x1a0446f809d0ca2 0x8c37c85cf104e 0x13c403f866d009e 0x2c4ed80f10316)) (q (w 0x1603b8021000a 0x134034804b045d 0xd2005c00d0002 0xed420284690cd2) (w 0x15c42b0838f08e6 0x2c07a800d0002 0xe5c1888468801f 0x2b044f788510cd2))))) (q (q (q (q (w 0x3d4000800d001e 0x4e2448928801f 0x102010c3b306ea 0x15c4038809d025e) (w 0x272011c00d0002 0x8da012c071025e 0x102015c0250102 0x3400080338ae2)) (q (w 0xed42028468806f 0x8c01b838d168e 0x307a007c561001e 0x2512005c5610016) (w 0xac011c55d00da 0x16042b080cd0016 0x19b400680010ae2 0x1604011403781ee))) (q (q (w 0x8e00680010ae2 0x8c012838d1379 0xdc00780750016 0x2e07b866d0ac2) (w 0x2c2c2832f1051 0x1fc002800d0002 0x18ec0d58354801f 0x2424278899d0266)) (q (w 0x3c3338009003a 0x2b044f788510622 0x3400285850016 0x1fc07b866d0002) (w 0x3cc19d88ae8017 0x2842b888d51046 0x1614466858111b6 0x2c000800d000a)))) (q (q (q (w 0x265c31d8358801f 0x19a400780f100ea 0x236c46988d50a5a 0x15ec2b8800b119a) (w 0x400285850b02 0xe1c45c4005801a 0x2ba005c0010912 0x1ecc4ee87bd0e5e)) (q (w 0x17b4000800d0ce2 0xe8c22a837c801f 0x4cc23482b50822 0xe34334800301ea) (w 0x8e24488b88007 0x1b0c4d381870455 0x19c43da895f0106 0x14005819f0002))) (q (q (w 0xe619d8830806f 0x19f401b820b001e 0x14005801505a2 0x27c45e4045873e) (w 0x82c02288bf1042 0xb441cf867d006e 0x116002800b002a 0x229440288950885)) (q (w 0x2b6410a812f000a 0x20bc3f0883a808f 0x4141a883690676 0x1e041cf80470416) (w 0x400686710f6a 0x2b6410a8005002a 0x2092023c00b008a 0x4141a888bb1452)))))))) (q (q (q (w 0x11c071867d006e 0x1ed43c080050682 0x854000800d0ce2 0xb14005804515b2) (w 0x340198037800a 0x9401040338002 0x4bc1c68003013a 0xdc2bd85610066)) (q (w 0xaa001c001001a 0x9141108021900a 0x2294361843b09de 0x16041058003033e) (w 0x400680370ac2 0x58a001c39f000a 0x31dc575809d0256 0x2431a864109ea))) (q (q (w 0x34036859d00ea 0x1654002818901e2 0x2d449440258006 0x9400e88b91256) (w 0x27743da87810f7a 0x400686710f66 0x400780348057 0xce1cf80050416)) (q (w 0xac019801d1171 0x345da80128057 0x31400087bd0dc2 0x162c0028189022e) (w 0x3c44cb8181137a 0x19a403a838d025e 0x19c401580230006 0x138002))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,983093),(1,118210990161973),(2,14429978677),(3,1139543212379906241),(4,14631420108),(5,123157517418549),(6,434216),(7,7932608915634517368885),(8,7646777939440113735230506683187220),(9,8265109729454897037365),(10,139103322169537),(11,15033376841),(12,34156213156239383447969869),(13,1121528813736173783),(14,794677),(15,426024),(16,8892375605650248097993),(18,8892366597350810525749),(19,1013427572224737344),(20,468410098931441681),(22,131954281152567),(23,7932969232193418952732),(24,2040039),(28,126454441230391),(29,11363757329598632009769),(31,16912449588),(32,126458870415413),(33,1013427572023410752),(36,555403963680349888453051686314321176444972),(41,16980385985),(43,1581096),(44,275400985416523380418287081654989506351621560856838160),(46,69823768108488132612317341),(48,77379738971039950930772127),(51,61964864562526038657212548),(57,68177841881135),(58,1108003719524982943),(59,1835061),(65,1085491219684401309),(66,1117016410968490048),(68,123315045764145496264917058),(70,562987341179166749),(73,76473450389648856732377238),(76,4564091871186247845938433579262102),(77,109955995140150),(78,9798992004),(79,4612194983466309689375),(82,11806281034482084618249),(83,563005483121025065),(84,118211393142943),(85,8855477612803689996489),(86,76170222387180121214337084),(88,109961632751644),(90,1072164286016540534145626316841),(93,1013427576117338198),(94,1085485166262747222),(96,69521536631058228629987478),(100,109963377033269),(104,10000425012),(105,968361341596360756),(107,10537312308),(108,1491011),(110,109964048670775),(111,109961766969374),(112,8302003217053298688121),(113,8302003207153063034934),(114,12483674284),(116,100615448461398),(124,7748456757111532191891),(127,1835104),(132,111225344864159681416273961),(140,5111781310923557675550259050447007),(145,981902929958609095),(148,8080498149338322731155),(150,1153060607929049303),(151,127008023060627),(156,13208765033582005379110),(166,117659958976566),(183,67),(192,116011966808201),(198,1139543212245393585),(200,8892344071655152689311),(209,139102583390224),(210,13909408043659810168880),(226,111225344864161882050388047),(228,9335083923479846879284),(232,9335065932723656401095),(239,8560329705973458854023),(241,72846082657524706085961887),(242,9445746396616359223456),(249,571997516569433988858163413138),(251,113945723119710775861354537),(252,419245490406791950403391823703690264518660),(260,89464532510094128935411720),(261,131954348261448),(264,4169450606049742061616),(273,69521425950593786372677782),(287,136351656640577),(288,139102583488540),(292,1080987620459790493),(295,945862663575195233759448121438),(306,8892362091552159899794),(325,109963377582134),(332,12013690932),(337,1387141674270367773),(340,139102583504926),(347,9002857882567748780084),(352,1499188),(353,933444573017660715312148398109),(358,1581108),(359,16711688244),(360,138550680207484),(362,77380144799409572540940448),(365,2039848),(370,8892371100951109099721),(384,11806479192864413949969),(389,262462633392378466706752110620),(393,139100906020916),(395,1004420928095117408),(396,309521886228302928163606331430),(401,1139530566855147724),(404,64987179116066211489808530),(408,136353804320784),(417,9335137999664482885833),(427,1013430876397371487),(429,8302034745000006516893),(432,13208377720165357707305),(433,16710942784),(444,33853944789819433645621292),(449,1139537714687353033),(479,100059853537332),(483,93091014645392451370721300),(485,125351036977204),(488,4612194981816908365865),(589,2535563672459985595237813312790574),(686,1035953266741813289),(727,9335137994716411928752),(733,262474118076966323544475885574),(734,131954818097264),(738,105563719991351),(746,37480722248663321169739820),(753,229256563433501),(768,1015895),(769,1139543211977195725),(780,115154353777909426801123369),(805,8302025738900263403679),(815,16443547700),(819,1108005919286091926),(826,12215107649),(844,109964048670784),(845,563017027322028061),(846,9335065932723589333078),(880,3547445),(884,1013423726283374737),(888,136352865108022),(889,4295393320),(899,1711436586065436741),(900,3547433),(906,1842030525603495980),(911,123158725075016),(928,3547457),(932,3318097),(935,11363487112520941248532),(947,1085493419378811013),(960,3416421),(965,13245325257006199382081),(978,3481969),(1001,4612194981816907989030),(1011,32039854985043497655394348),(1054,9445872508951535780027),(1056,13208377720165559099433),(1064,1026930674324283433),(1073,136353804714048),(1109,117658214146076),(1132,9482765964655509372982),(1136,126458199482470),(1143,125358687854692),(1147,9003096602489420095689),(1199,3416445),(1202,3383679),(1205,4612194981816908087344),(1208,105561169854504),(1227,1040449725517078678),(1228,210015110414430),(1234,8892375602350102446225),(1246,1044947826982305928),(1254,563016481123401820),(1261,123709488152735),(1262,3383655),(1271,1035937873579024425),(1299,1153027619291398205),(1307,126457259958374),(1309,89464680070542517336350758),(1311,563016480854868028),(1313,8302025743298779676831),(1316,131951999451191),(1319,1153045214564819104),(1343,208915598376989),(1348,544994385696464934),(1349,13577312604388663361577),(1352,309519165997544756919495245870),(1365,905311496569012357),(1375,9297978754048064987190),(1376,1080973869852729385),(1388,1040455223679312073),(1389,108202698242202934377373737),(1392,1612350795918647366),(1402,1711436585461653596),(1405,123705863176220),(1409,1013428127148531847),(1414,14020088513049668231213),(1418,262472003526792244406432153644),(1426,981902380337037398),(1441,206716307120169),(1447,1157557610485874752),(1449,1044949476249747589),(1451,89464348038150891925479460),(1452,1720442134777831503),(1460,2039860),(1473,995364245246640188),(1501,9076883578784056991945),(1509,1387144422915194909),(1510,14362935417),(1528,905310946343420049),(1532,136904499298368),(1539,1013431976714641553),(1559,1711436585126060123),(1566,222108462882860),(1568,8302021209459294126227),(1610,125356540198977),(1618,100066161860662),(1623,9335083938325132976273),(1637,136901411995702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x203a011c4f10131 0x38a015c9490bc6 0xac00787ff0bc6 0x6441c6820b0046) (w 0x1ed4009801513b6 0x3c41cf83410ce2 0x400280030312 0x82c012855c8027)) (q (w 0x14000800d0b02 0x6044de4023873e 0x4bc1c6899700ea 0x3c42b080230cd2) (w 0xb1400940038006 0x2a001c0050006 0x2e00282d1002a 0xc00e80c11269))) (q (q (w 0x4e002818901e2 0xbc0c68a270545 0x2d4049801d1252 0x27743da87810dc2) (w 0x540c480f10f66 0x19c43de80130d76 0x1040028001001a 0x2c0028013002a)) (q (w 0xc19d80de8017 0xf541bc40138002 0x13d40448009139a 0xccc111871509ee) (w 0x76c05a8b591512 0x1ed43c0800302de 0xec3d9896513ba 0x3419c86e10002)))) (q (q (q (w 0x624078867d0f7a 0xf540244023800a 0x1c5426a83171332 0x2d454483330446) (w 0x1e04001816f03b6 0x25944ee87b512be 0x1b84000803b0f66 0x3c43de800d0672)) (q (w 0xaa012c0050312 0x74012892b0106 0x1a3430387b5000a 0x4338800b0026) (w 0xae0078a488017 0x255400a801d1261 0x5a017c005001e 0xbc4868949002a))) (q (q (w 0x2c0008003000a 0x2c0158038802b 0x3c01180248017 0x2c51b80010ce2) (w 0x2e0008003002a 0x141a080e3002d 0x2c00188b50002 0x22e404187fe801f)) (q (w 0x1ed4002801d0bc6 0x27c46180010ce2 0x22f445f8821001e 0x30445c400f8016) (w 0x3c40058003003a 0x2e002800f0312 0x3fa007c3930151 0xc002800101c2))))) (q (q (q (q (w 0x5e124805c802b 0x2200ac01d0029 0x3c43348667001e 0x1b0c00b88148013) (w 0x13c40078009149e 0x19c43da85e300ee 0x62400a800b0002 0x2c2004c0050026)) (q (w 0x178c03b800f002e 0x5400980090c0e 0x19c43da8003000a 0xc064800b0002) (w 0x1c7a004c005058a 0x19f434d88070106 0x27bc4288007122e 0x161400180051582))) (q (q (w 0x26c000800d0012 0xd0400180090b0a 0xe000800d000a 0xc002c0bd1245) (w 0x1dc2808481000f 0x2ec03b40098002 0x424080030002 0x419780428017)) (q (w 0x93a007c00300ee 0x4242e0841706ae 0x1ecc4b285ed1516 0x433887bb0f4a) (w 0x132c0cb800d04da 0xe0c62083228027 0x192c077800303e6 0x175200ac4cb032e)))) (q (q (q (w 0xbb420f80a50412 0x2a2c00983270212 0x5447080730bda 0x1ef438487410016) (w 0xc33887bb0f4a 0x3413685010002 0xc5e6865b0a62 0x13b419140138002)) (q (w 0xc6038caf0c96 0x2f3200ac4cb032e 0x5400bc0010006 0x3c15480130346) (w 0x140400380010086 0x1dc00189270482 0x7e403985ba801f 0x17c08b80c50e9e))) (q (q (w 0x65c37082b902de 0xf402d83270482 0x28ec13681bd0402 0x3433887bd0e12) (w 0x23bc19782a901de 0x10c2808007001e 0x249c48f80770002 0xc8a007c00b0006)) (q (w 0x2aac27680cf00ce 0xc6038bf10c96 0x68c5e684cb032e 0xcbc15480ef001e) (w 0x10c493800b0482 0x3e03b80010006 0x16427683d50645 0x1eec3d2839f180e)))))) (q (q (q (q (q (w 0x68c28080010ce2 0x1d2434e8bcd0006 0x68c61e80ef0dd2 0xf1c3a7832d0552) (w 0x32c19780290526 0x1c136800f1796 0x1b8403b85010086 0x3449386710f7a)) (q (w 0xc48f800b0002 0x29c22d8010800f 0xbf451f84b9065a 0x233c003800d0ce2) (w 0xc000800b058a 0x9b40d28a90801f 0x12a41968327001e 0xbf40568a3f0ce2))) (q (q (w 0x340b782c5119e 0x1a34001800b0002 0x1e0008481000e 0x400385810011) (w 0xcbc4314009801a 0xc005866f058a 0x23dc592400f8002 0x33c07c81290c76)) (q (w 0x274074866b1776 0x77c2c089230ece 0x238400b800b0a5a 0x42b8801d01fe) (w 0x20ac0038561001a 0xcc2007c003001e 0x1ce41b48301134a 0x3c45585e3011a)))) (q (q (q (w 0x2400b85611246 0x7407f82c510c6 0x3400385810016 0x1204000866f0006) (w 0x1c2bd88ef0002 0x6000800d0006 0xc4c41e400396d2 0x400f40078002)) (q (w 0x2e55f8b828013 0x8fa006c57116ad 0xb34467400f8912 0xb3446e40118002) (w 0x2da4000800f0912 0x4167400f8002 0x5600082b68027 0xa6200bc00101a1))) (q (q (w 0x432f401d8002 0x8e00086f2803f 0xb02012c00101a5 0x418540298002) (w 0xbe00081c88057 0x35a019c001007d 0x416640358002 0xe600083ca806f)) (q (w 0x392000c001077d 0x94c00e8017005e 0xd0c1328007005f 0xbc132403b8b5e) (w 0x1712017c5af0686 0x1c096802f00c2 0x2f419588d1169e 0xcc2a4800f006e))))) (q (q (q (q (w 0x14c01640078c02 0xcc00780071262 0xbe00780fe800f 0xf601b80250b89) (w 0x187c1da85eb0271 0x340fe825b00b6 0x17041768015036a 0x200425e89cd0d2a)) (q (w 0x2774195867d007a 0x1ed43d9870912be 0x76c2b886710f7a 0x5c00e843b006e) (w 0x5619588dc801b 0x3400a4017806e 0xdc00f859d04ca 0xdc06e400d8006))) (q (q (w 0x560018014803b 0xc006801d002d 0x5e1958862801b 0x34195800310c5) (w 0x240038037005e 0x1c01b802c800f 0x23541728698800f 0xbc01b80070656)) (q (w 0x5401b866f002e 0x2ac2de400d806e 0xc44a984811246 0x1c017800d128a) (w 0x130c0918b52800f 0x2c0c0f1835b013a 0x94278859d0876 0x14c411400d830a)))) (q (q (q (w 0x3465240159076 0x1c00788b91186 0x230c46c803a801b 0x5e00780071172) (w 0x5c0198abf14fd 0x1ed44af800d0ffe 0xb9445e85710ce2 0x24461801b118a)) (q (w 0xa2c00780071172 0x22e4461801b118a 0x1c0008007001e 0x53400188c4801b) (w 0x1e003800d002f 0x276a006c00311b9 0x208c0ed85ed0272 0x277419d803711aa))) (q (q (w 0xcac2c08b430f66 0x6e003802f0012 0x2ac19580371199 0x1c303802f0036) (w 0xdc006401b8916 0x23540098946801b 0xcac00d800c803b 0x7e01b88dc8037)) (q (w 0xcac00d803710c5 0x74408c401b8006 0x20844ed818b1486 0x1e940848417065e) (w 0x19c445e87bb0bda 0xc46285810156 0x41a080070c0e 0x3c00d88b90012))))))) (q (q (q (q (q (w 0x5c001801b0de2 0x122407f40078036 0x1e0148006801f 0x5e46e848911a1) (w 0x3c401280350651 0x3c11f401b82fe 0xc01b8029002e 0x5e01488ba801f)) (q (w 0x96003832b0071 0x5a010c5910041 0xb5200bc007004a 0x62c30186b9025a) (w 0xa4197882109e2 0xa44614025801e 0xcc002832b004a 0x2a002c00f0a02))) (q (q (w 0x1a3421d8a430036 0x2084145800f0316 0xcac01488c3065e 0x5c004857b000a) (w 0xcac014814c800b 0xa44624005800a 0x16002832b0006 0x2b6c46a80210d31)) (q (w 0xcec41189db06fe 0x15ec33887b313ba 0x3c00880170012 0x2e002803711b6) (w 0xdc0058029115d 0x1204002800d000a 0x2e01b88d6800b 0x1401b823f11b9)))) (q (q (q (w 0x276a002c0030052 0x22f4145800d871a 0xdfc3d989dd15c2 0x23142ba89db0ce2) (w 0x19d419588bb116e 0xa40038005001e 0x6e0038c94802f 0x234a00bc003002d)) (q (w 0x86003893f00a6 0x1ecc4ee88410001 0x1400485770ce2 0x8600780170042) (w 0xcec00a800d0d31 0x3c019805311aa 0x840078017004e 0x212000c0170002))) (q (q (w 0x3c00b80010006 0x5c01140018052 0x1c00b80388007 0x2b6457d81e4801b) (w 0x181c00788d50d8a 0x43468037000a 0x1a62007c0170cde 0x2c161800f006e)) (q (w 0x170c0fb80d9002e 0x257c0068af50946 0x40018b430f6a 0x2fe449e4003800a) (w 0x5c4b8400d800e 0x1f9a007c00300ae 0xac3cf84bf038a 0x30bc4ee8af5161a))))) (q (q (q (w 0x186419983190fa6 0x76c1e888410672 0x22bc018801d0bda 0x36433e88d711ba) (w 0x1400685770b86 0x34009801e801b 0x400b8003001e 0x600b80110052)) (q (w 0x120400040038c02 0xd84383849a801b 0x8441e8896b0c32 0x22f42f685290f16) (w 0x3411f400f917e 0x9b406c800e8023 0x430085c30cfa 0xc4004801b000a))) (q (q (w 0x7a004c32b0022 0xb6c007c009001a 0x2c3400c8b148023 0x18643e9833315ea) (w 0x76c1e885290672 0xd8c2bb85c30bda 0x36400080390016 0xc33e80110012)) (q (w 0x6003800f000a 0x240008ccb1189 0x29001a 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h42 h44 h58 h59 h63 h64 h76 h92 h106
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695455 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1015 u28 28),(R u37 Z1970 37),(R Z2853 u127 127)⟩,⟨⟨(R Z270 u5 5),Z4024,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1224,(R u44 (R u42 Z2226 42) 44),(R u57 Z3112 57)⟩,⟨⟨Z556,Z4098,Z556,Z556⟩,Z1516,Z2435,Z3508⟩,⟨Z805,Z1775,Z2665,Z3776⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3965,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1077 21),Z2030,Z2909⟩,⟨⟨Z368,Z4042,Z368,Z368⟩,Z1282,Z2325,Z3199⟩,⟨⟨Z645,Z4128,Z645,Z645⟩,Z1546,Z2485,Z3566⟩,⟨Z823,(R u44 Z1820 44),Z2689,Z3827⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3983,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),Z2057,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z450 65),Z4060,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 (R u76 Z1423 76) 92),Z2358,Z3309⟩,⟨⟨Z698,Z4148,Z698,Z698⟩,Z1606,Z2590,Z3619⟩,⟨Z901,(R u101 Z1889 101),Z2753,Z3868⟩⟩,⟨⟨⟨Z160,Z4002,Z160,Z160⟩,Z1191,(R (R u42 Z2142 42) u58 58),(R Z2998 u106 106)⟩,⟨⟨Z531,Z4079,Z531,Z531⟩,(R u31 (R u21 Z1449 21) 31),(R u63 Z2398 63),Z3339⟩,⟨Z772,(R u101 (R u65 Z1692 65) 101),Z2647,Z3713⟩,⟨Z957,(R u37 Z1913 37),Z2796,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3951,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1024 92),(R u101 Z1988 101),Z2863⟩,⟨⟨Z291,Z4028,Z291,Z291⟩,Z1231,(R u44 (R u42 Z2235 42) 44),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z596 76),Z4105,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1520,(R Z2459 u64 64),Z3515⟩,⟨(R u76 Z809 76),Z1796,Z2675,Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3969,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),Z2043,(R u57 Z2924 57)⟩,⟨⟨Z401,Z4046,Z401,Z401⟩,(R (R Z1310 u28 28) u58 58),(R u42 Z2335 42),Z3208⟩,⟨⟨Z651,Z4133,Z651,Z651⟩,(R u31 Z1559 31),(R u57 Z2490 57),Z3572⟩,⟨(R u21 (R u1 Z847 1) 21),Z1850,Z2695,Z3832⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3987,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R u57 (R u42 Z2067 42) 57),(R u121 Z2940 121)⟩,⟨⟨(R u42 Z469 42),Z4065,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u92 (R u76 Z1428 76) 92),Z2370,(R Z3315 u127 127)⟩,⟨⟨Z704,Z4152,Z704,Z704⟩,(R u92 Z1643 92),Z2594,Z3649⟩,⟨Z927,(R u101 Z1894 101),Z2767,Z3876⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4007,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1197,(R u44 Z2179 44),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z541 76),Z4085,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u85 Z1493 85),Z2404,Z3378⟩,⟨Z777,Z1712,Z2652,Z3721⟩,⟨Z980,(R u101 Z1934 101),Z2804,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),(R u101 Z1998 101),(R Z2884 u64 64)⟩,⟨⟨Z331,Z4032,Z331,Z331⟩,(R u57 Z1239 57),(R u37 Z2278 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4109,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1530,Z2471,Z3522⟩,⟨Z813,Z1801,Z2679,Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3974,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),Z2049,(R u57 Z2928 57)⟩,⟨⟨Z405,Z4051,Z405,Z405⟩,(R (R Z1314 u28 28) u58 58),(R u42 Z2341 42),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R Z668 u69 69),Z4137,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u31 Z1565 31),Z2541,Z3598⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1866 u108 108),(R u37 (R u21 Z2710 21) 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1156 85),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z488 76),Z4070,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 (R u76 Z1434 76) 92),(R Z2377 u106 106),Z3322⟩,⟨⟨Z720,Z4159,Z720,Z720⟩,(R u92 Z1650 92),(R Z2619 u59 59),Z3661⟩,⟨Z933,(R u101 Z1901 101),Z2776,Z3880⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4012,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1202,(R Z2217 u108 108),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u76 Z545 76),Z4089,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1504,Z2415,Z3454⟩,⟨Z785,Z1750,Z2656,Z3758⟩,⟨Z984,(R u101 Z1939 101),Z2813,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3959,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1068 85),Z2017,Z2903⟩,⟨⟨Z344,Z4037,Z344,Z344⟩,(R u121 Z1271 121),(R u101 Z2311 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,Z1540,Z2481,Z3545⟩,⟨Z818,Z1813,Z2683,Z3816⟩⟩,⟨⟨⟨Z88,Z3978,Z88,Z88⟩,(R u85 Z1107 85),Z2053,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z440 65),Z4056,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,(R u42 Z2346 42),Z3304⟩,⟨⟨Z684,Z4143,Z684,Z684⟩,(R u63 (R u31 Z1571 31) 63),(R Z2565 u58 58),Z3615⟩,⟨Z896,(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101),Z3861⟩⟩,⟨⟨⟨Z139,Z3998,Z139,Z139⟩,(R u85 Z1171 85),(R u44 (R u42 Z2128 42) 44),(R u121 Z2976 121)⟩,⟨⟨(R u76 Z499 76),Z4074,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u92 (R u76 Z1439 76) 92),(R u63 Z2388 63),Z3328⟩,⟨Z751,(R u37 (R u1 Z1666 1) 37),Z2643,Z3670⟩,⟨Z944,(R u37 Z1908 37),Z2791,Z3884⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4019,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1217,(R Z2221 u108 108),(R Z3099 u108 108)⟩,⟨⟨Z550,Z4094,Z550,Z550⟩,Z1511,(R Z2431 u127 127),Z3495⟩,⟨Z793,(R Z1760 u106 106),Z2661,Z3769⟩,⟨Z992,Z1958,(R u63 Z2824 63),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1020 92),(R u101 Z1985 101),(R Z2856 u127 127)⟩,⟨⟨Z284,Z4025,Z284,Z284⟩,Z1228,(R u44 Z2229 44),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z557,Z4099,Z557,Z557⟩,Z1517,Z2437,Z3509⟩,⟨Z806,Z1782,Z2666,Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3966,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1078 21),Z2031,Z2910⟩,⟨⟨Z370,Z4043,Z370,Z370⟩,Z1288,Z2329,Z3205⟩,⟨⟨Z647,Z4129,Z647,Z647⟩,Z1547,(R Z2486 u108 108),Z3568⟩,⟨Z830,Z1841,Z2690,Z3828⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3984,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),Z2060,(R u121 Z2937 121)⟩,⟨⟨Z455,Z4061,Z455,Z455⟩,(R u92 Z1424 92),Z2359,Z3310⟩,⟨⟨Z700,Z4149,Z700,Z700⟩,(R u31 Z1608 31),Z2591,Z3620⟩,⟨Z903,(R u101 Z1890 101),Z2764,Z3873⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4003,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1193,Z2170,(R u121 Z3027 121)⟩,⟨⟨Z532,Z4080,Z532,Z532⟩,(R u31 (R u21 Z1461 21) 31),(R u63 Z2399 63),Z3341⟩,⟨(R Z773 u95 95),(R u101 (R u65 Z1698 65) 101),Z2648,Z3715⟩,⟨Z962,(R u37 Z1915 37),Z2797,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3952,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1033 92),(R u101 Z1995 101),(R Z2880 u64 64)⟩,⟨⟨Z293,Z4029,Z293,Z293⟩,Z1233,(R u44 (R u42 Z2237 42) 44),(R Z3155 u127 127)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4106,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1521,Z2463,Z3517⟩,⟨(R u76 Z810 76),Z1797,Z2676,Z3784⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3971,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1085 21),Z2045,(R u57 Z2925 57)⟩,⟨⟨Z402,Z4047,Z402,Z402⟩,(R (R Z1311 u28 28) u58 58),(R u42 Z2336 42),Z3209⟩,⟨⟨Z657,Z4134,Z657,Z657⟩,(R u63 (R u31 Z1560 31) 63),Z2511,Z3574⟩,⟨(R u21 (R u1 Z849 1) 21),Z1851,Z2696,Z3833⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3988,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u31 (R u21 Z1131 21) 31),(R u57 (R u42 Z2070 42) 57),(R u121 Z2941 121)⟩,⟨⟨(R u42 Z478 42),Z4066,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u92 (R u76 Z1430 76) 92),Z2371,Z3317⟩,⟨⟨Z705,Z4155,Z705,Z705⟩,(R u92 Z1645 92),(R Z2615 u59 59),Z3652⟩,⟨Z928,(R u101 Z1895 101),Z2768,Z3877⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4008,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1199,(R Z2196 u59 59),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z542 76),Z4086,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1496 u95 95),Z2409,Z3427⟩,⟨Z779,(R u42 Z1726 42),Z2653,Z3735⟩,⟨Z981,(R u101 Z1936 101),Z2806,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3956,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),(R u101 Z1999 101),(R Z2885 u64 64)⟩,⟨⟨Z334,Z4034,Z334,Z334⟩,(R u57 Z1242 57),Z2299,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4110,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1533,Z2475,Z3524⟩,⟨(R u76 Z814 76),Z1808,Z2680,Z3791⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3975,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1104 85),Z2050,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z406,Z4052,Z406,Z406⟩,(R u92 Z1325 92),(R u42 Z2342 42),Z3301⟩,⟨⟨(R Z669 u69 69),Z4138,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u63 (R u31 Z1566 31) 63),Z2547,Z3602⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1868 u108 108),(R u37 (R u21 Z2716 21) 37),Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3993,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),(R u121 Z2109 121),(R u121 Z2945 121)⟩,⟨⟨Z491,Z4071,Z491,Z491⟩,(R u92 (R u76 Z1436 76) 92),(R Z2380 u106 106),Z3323⟩,⟨⟨Z721,Z4162,Z721,Z721⟩,(R u92 Z1651 92),Z2639,Z3663⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),Z2777,Z3881⟩⟩,⟨⟨⟨Z183,Z4014,Z183,Z183⟩,Z1203,(R Z2218 u108 108),(R u92 Z3085 92)⟩,⟨⟨(R u76 Z546 76),Z4090,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1506,Z2417,Z3456⟩,⟨Z787,Z1751,Z2657,Z3759⟩,⟨Z985,(R u101 Z1940 101),(R u63 Z2814 63),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3962,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1069 85),Z2019,Z2906⟩,⟨⟨(R Z347 u69 69),Z4038,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u121 Z1274 121),(R u101 Z2313 101),Z3187⟩,⟨⟨Z621,Z4125,Z621,Z621⟩,Z1541,(R Z2482 u108 108),Z3546⟩,⟨(R u76 Z820 76),Z1814,Z2684,Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3979,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),Z2054,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z441 65),Z4057,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u31 Z1352 31),(R u42 Z2347 42),Z3305⟩,⟨⟨Z693,Z4144,Z693,Z693⟩,(R u63 (R u31 Z1572 31) 63),(R Z2567 u58 58),Z3616⟩,⟨Z897,(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101),Z3862⟩⟩,⟨⟨⟨Z141,Z3999,Z141,Z141⟩,Z1182,(R u44 (R u42 Z2130 42) 44),(R u121 Z2977 121)⟩,⟨⟨(R Z510 u106 106),Z4075,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u92 (R u76 Z1440 76) 92),(R u63 Z2390 63),Z3331⟩,⟨Z763,(R u37 (R u1 Z1672 1) 37),Z2644,Z3694⟩,⟨Z945,(R u37 Z1910 37),Z2793,Z3886⟩⟩,⟨⟨⟨Z190,Z4020,Z190,Z190⟩,Z1218,Z2222,Z3105⟩,⟨⟨Z551,Z4095,Z551,Z551⟩,Z1512,(R Z2432 u127 127),Z3500⟩,⟨Z797,(R Z1762 u106 106),Z2662,Z3773⟩,⟨(R Z1011 u28 28),(R u37 Z1960 37),Z2838,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1022,(R u101 Z1986 101),(R Z2858 u127 127)⟩,⟨⟨Z287,Z4026,Z287,Z287⟩,Z1229,(R u44 Z2231 44),(R u57 Z3124 57)⟩,⟨⟨Z558,Z4100,Z558,Z558⟩,Z1518,(R u44 Z2442 44),Z3510⟩,⟨Z807,Z1785,Z2667,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3967,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),Z2033,Z2911⟩,⟨⟨Z371,Z4044,Z371,Z371⟩,Z1305,(R u42 Z2330 42),Z3206⟩,⟨⟨Z648,Z4130,Z648,Z648⟩,Z1548,(R Z2487 u108 108),Z3569⟩,⟨(R u21 (R u1 Z836 1) 21),Z1845,Z2692,Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3985,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1128,Z2061,(R u121 Z2938 121)⟩,⟨⟨Z459,Z4062,Z459,Z459⟩,(R u92 (R u76 Z1426 76) 92),Z2365,(R Z3312 u127 127)⟩,⟨⟨Z702,Z4150,Z702,Z702⟩,(R u31 Z1609 31),Z2592,Z3644⟩,⟨Z906,(R u101 Z1891 101),Z2765,Z3874⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4004,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1194,(R u44 Z2175 44),(R u121 Z3028 121)⟩,⟨⟨(R Z534 u12 12),Z4083,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1481 85),(R u63 Z2401 63),Z3351⟩,⟨(R Z775 u95 95),(R u101 (R u65 Z1703 65) 101),Z2649,Z3716⟩,⟨Z972,(R u101 Z1932 101),Z2802,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3953,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R Z2881 u64 64)⟩,⟨⟨(R Z296 u69 69),Z4030,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1234,(R u44 Z2240 44),Z3158⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4107,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1524,Z2464,Z3519⟩,⟨Z811,Z1799,Z2677,Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3972,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1086 21),Z2046,(R u57 Z2926 57)⟩,⟨⟨Z403,Z4048,Z403,Z403⟩,(R (R Z1312 u28 28) u58 58),Z2339,Z3210⟩,⟨⟨(R Z665 u69 69),Z4135,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u63 (R u31 Z1562 31) 63),(R u121 Z2516 121),Z3577⟩,⟨(R u85 (R u65 Z862 65) 85),Z1854,Z2699,Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3990,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u31 (R u21 Z1140 21) 31),(R u57 (R u42 Z2074 42) 57),(R u121 Z2942 121)⟩,⟨⟨(R u42 Z479 42),Z4067,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u92 (R u76 Z1432 76) 92),Z2375,Z3318⟩,⟨⟨Z715,Z4156,Z715,Z715⟩,Z1646,(R Z2616 u59 59),Z3653⟩,⟨Z929,(R u101 Z1896 101),Z2770,Z3878⟩⟩,⟨⟨⟨Z180,Z4010,Z180,Z180⟩,Z1200,Z2207,(R u121 Z3041 121)⟩,⟨⟨(R u76 Z543 76),Z4087,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1500,Z2412,Z3447⟩,⟨Z780,(R u42 Z1729 42),Z2654,Z3752⟩,⟨Z982,(R u101 Z1937 101),(R u63 Z2811 63),Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3957,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),Z2009,Z2887⟩,⟨⟨Z335,Z4035,Z335,Z335⟩,(R u57 Z1245 57),(R u101 Z2304 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4111,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,Z1536,Z2476,Z3525⟩,⟨(R u76 Z815 76),Z1809,Z2681,Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3976,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1105 85),Z2051,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z408 1),Z4053,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1326 92),Z2343,Z3302⟩,⟨⟨(R Z670 u69 69),Z4139,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u63 (R u31 Z1569 31) 63),(R Z2562 u58 58),Z3608⟩,⟨Z883,(R Z1869 u108 108),(R u37 (R u21 Z2719 21) 37),Z3859⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1167 85),(R Z2112 u106 106),(R u121 Z2973 121)⟩,⟨⟨(R u76 Z496 76),Z4072,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 (R u76 Z1437 76) 92),Z2382,Z3325⟩,⟨⟨Z723,Z4163,Z723,Z723⟩,(R Z1656 u95 95),Z2641,Z3665⟩,⟨Z941,Z1905,Z2778,Z3882⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4017,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1206,(R Z2219 u108 108),(R u92 Z3091 92)⟩,⟨⟨(R u76 Z547 76),Z4092,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1507,Z2421,Z3458⟩,⟨Z791,Z1754,Z2658,Z3762⟩,⟨Z989,(R u101 Z1941 101),(R u63 Z2815 63),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3963,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1073 85),Z2025,Z2907⟩,⟨⟨(R Z349 u69 69),Z4040,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1277 121),(R u101 Z2317 101),Z3195⟩,⟨⟨Z622,Z4126,Z622,Z622⟩,Z1542,(R Z2483 u108 108),Z3563⟩,⟨(R u76 Z821 76),Z1817,Z2685,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3981,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),Z2055,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z443 65),Z4058,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1365 u28 28) u59 59),(R u42 Z2348 42),Z3306⟩,⟨⟨Z694,Z4145,Z694,Z694⟩,(R u63 (R u31 Z1573 31) 63),Z2588,Z3617⟩,⟨Z898,(R u37 Z1879 37),(R u101 (R u85 Z2745 85) 101),Z3864⟩⟩,⟨⟨⟨Z151,Z4000,Z151,Z151⟩,Z1188,(R u44 (R u42 Z2132 42) 44),(R u121 Z2979 121)⟩,⟨⟨Z512,Z4076,Z512,Z512⟩,(R u92 Z1442 92),(R u63 Z2392 63),Z3333⟩,⟨Z765,(R u37 (R u1 Z1677 1) 37),Z2645,Z3708⟩,⟨Z946,(R u37 Z1911 37),Z2794,Z3897⟩⟩,⟨⟨⟨Z261,Z4021,Z261,Z261⟩,Z1222,(R u44 (R u42 Z2224 42) 44),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z554,Z4096,Z554,Z554⟩,Z1513,(R Z2433 u127 127),Z3501⟩,⟨(R Z799 u12 12),(R Z1763 u106 106),Z2663,Z3774⟩,⟨(R Z1013 u28 28),(R u37 Z1961 37),Z2839,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3949,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1023 92),(R u101 Z1987 101),Z2859⟩,⟨⟨Z288,Z4027,Z288,Z288⟩,Z1230,(R u44 (R u42 Z2234 42) 44),(R u121 Z3137 121)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4104,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1519,Z2444,Z3512⟩,⟨(R u76 Z808 76),Z1787,Z2674,Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3968,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),Z2042,(R u57 Z2923 57)⟩,⟨⟨Z372,Z4045,Z372,Z372⟩,(R Z1309 u28 28),Z2332,Z3207⟩,⟨⟨Z650,Z4131,Z650,Z650⟩,(R u63 (R u31 Z1557 31) 63),Z2488,Z3570⟩,⟨(R u21 (R u1 Z842 1) 21),Z1848,Z2693,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3986,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,Z2064,(R u121 Z2939 121)⟩,⟨⟨Z465,Z4063,Z465,Z465⟩,(R u92 Z1427 92),Z2369,(R Z3314 u127 127)⟩,⟨⟨Z703,Z4151,Z703,Z703⟩,(R (R Z1632 u28 28) u64 64),Z2593,Z3645⟩,⟨Z925,(R u101 Z1892 101),Z2766,Z3875⟩⟩,⟨⟨⟨Z174,Z4006,Z174,Z174⟩,Z1195,(R u44 Z2177 44),(R u121 Z3029 121)⟩,⟨⟨(R u76 Z539 76),Z4084,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u85 Z1490 85),(R u63 Z2402 63),Z3357⟩,⟨(R Z776 u95 95),(R u101 (R u65 Z1704 65) 101),Z2651,Z3718⟩,⟨Z979,(R u101 Z1933 101),Z2803,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3954,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R u101 Z1997 101),Z2882⟩,⟨⟨(R Z298 u69 69),Z4031,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1235,Z2276,Z3178⟩,⟨⟨(R u76 Z602 76),Z4108,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1529,Z2469,Z3521⟩,⟨Z812,Z1800,Z2678,Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3973,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1102,Z2048,(R u57 Z2927 57)⟩,⟨⟨Z404,Z4050,Z404,Z404⟩,(R Z1313 u58 58),(R u42 Z2340 42),(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R Z666 u69 69),Z4136,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u63 (R u31 Z1563 31) 63),Z2537,Z3579⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1865 u108 108),Z2700,Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3991,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u31 (R u21 Z1144 21) 31),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z486 76),Z4069,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u92 Z1433 92),(R Z2376 u106 106),Z3321⟩,⟨⟨Z719,Z4157,Z719,Z719⟩,(R u92 Z1649 92),(R Z2618 u59 59),Z3660⟩,⟨Z930,(R u101 Z1898 101),Z2771,Z3879⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4011,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1201,Z2214,Z3052⟩,⟨⟨(R u76 Z544 76),Z4088,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1501,Z2413,Z3452⟩,⟨Z781,(R u42 Z1732 42),Z2655,Z3756⟩,⟨Z983,(R u101 Z1938 101),Z2812,Z3914⟩⟩⟩,⟨⟨⟨⟨Z35,Z3958,Z35,Z35⟩,(R u85 Z1066 85),Z2011,Z2897⟩,⟨⟨Z343,Z4036,Z343,Z343⟩,(R u121 Z1265 121),(R u101 Z2307 101),(R Z3183 u58 58)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4112,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1539,Z2477,Z3531⟩,⟨(R u76 Z816 76),Z1811,Z2682,Z3810⟩⟩,⟨⟨⟨Z87,Z3977,Z87,Z87⟩,(R u85 Z1106 85),Z2052,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z437 65),Z4055,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1339,Z2345,Z3303⟩,⟨⟨Z671,Z4141,Z671,Z671⟩,(R u31 Z1570 31),(R Z2563 u58 58),Z3614⟩,⟨Z894,(R Z1870 u108 108),(R u37 (R u21 Z2720 21) 37),Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3997,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),(R u44 (R u42 Z2118 42) 44),(R u121 Z2974 121)⟩,⟨⟨(R u76 Z497 76),Z4073,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u92 Z1438 92),(R u63 Z2385 63),Z3327⟩,⟨⟨Z724,Z4165,Z724,Z724⟩,Z1659,Z2642,Z3668⟩,⟨Z943,(R u37 Z1907 37),Z2790,Z3883⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4018,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1216,(R Z2220 u108 108),(R u92 Z3096 92)⟩,⟨⟨(R u76 Z548 76),Z4093,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1510,Z2426,Z3473⟩,⟨Z792,Z1757,Z2660,Z3763⟩,⟨Z990,Z1957,(R u63 Z2823 63),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3964,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2027,Z2908⟩,⟨⟨(R Z352 u69 69),Z4041,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1280 121),(R u101 Z2320 101),Z3196⟩,⟨⟨(R Z639 u5 5),Z4127,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1544,(R Z2484 u108 108),Z3564⟩,⟨(R u76 Z822 76),Z1818,Z2687,Z3826⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3982,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),Z2056,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z449 65),Z4059,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1393 u95 95),Z2349,Z3307⟩,⟨⟨Z697,Z4146,Z697,Z697⟩,(R u31 Z1574 31),Z2589,Z3618⟩,⟨Z899,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101),Z3866⟩⟩,⟨⟨⟨Z153,Z4001,Z153,Z153⟩,Z1189,(R u42 Z2135 42),(R u121 Z2981 121)⟩,⟨⟨Z528,Z4077,Z528,Z528⟩,Z1447,(R u63 Z2394 63),Z3337⟩,⟨(R Z771 u95 95),(R u37 (R u1 Z1678 1) 37),Z2646,Z3712⟩,⟨Z956,(R u37 Z1912 37),Z2795,Z3900⟩⟩,⟨⟨⟨Z262,Z4022,Z262,Z262⟩,Z1223,(R u44 (R u42 Z2225 42) 44),(R u57 Z3111 57)⟩,⟨⟨Z555,Z4097,Z555,Z555⟩,Z1515,(R Z2434 u127 127),Z3505⟩,⟨(R u76 Z804 76),Z1765,Z2664,Z3775⟩,⟨(R Z1014 u28 28),(R u37 Z1969 37),Z2842,Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
