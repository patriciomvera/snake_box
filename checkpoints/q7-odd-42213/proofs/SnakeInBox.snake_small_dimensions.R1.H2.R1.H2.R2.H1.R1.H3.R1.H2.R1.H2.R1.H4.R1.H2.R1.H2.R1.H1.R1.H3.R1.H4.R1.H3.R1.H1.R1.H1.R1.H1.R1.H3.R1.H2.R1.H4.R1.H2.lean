import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2601695 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 846777897163571364) (lf 909419) (lf 17046986878)) (node (lf 10134659219) (lf 140200551833775) (lf 17249067233) (lf 16912449608)) (node (lf 101715094462613) (lf 16040730831) (lf 3539287) (lf 101715094462613)) (node (lf 1368103) (lf 139103322218709) (lf 123155503644696) (lf 1368103))) (node (node (lf 13221568645) (lf 855784546461073558) (lf 69826572574799) (lf 12080144436)) (node (lf 99516071190675) (lf 46734412161093) (lf 3375385) (lf 15033221216)) (node (lf 4093878293) (lf 123709085556881) (lf 3408241) (lf 4093878293)) (node (lf 1433773) (lf 53332690001951) (lf 116558702215196) (lf 1433773))) (node (node (lf 13355901063) (lf 4094074925) (lf 2105529) (lf 117659958689846)) (node (lf 7822122132367603810436) (lf 12101424440460528091144) (lf 3375413) (lf 16912449648)) (node (lf 999903581552459926) (lf 1761367) (lf 3506559) (lf 999903581552459926)) (node (lf 12684992677) (lf 123710025097375) (lf 116558836432926) (lf 12684992677))) (node (node (lf 112709673787525) (lf 1135011022027194524) (lf 1153060608667254972) (lf 835651)) (node (lf 118208171548823) (lf 6241787981) (lf 3424585) (lf 118208171548823)) (node (lf 794641) (lf 16846151899) (lf 15771762704) (lf 794641)) (node (lf 7583703081) (lf 123709958095056) (lf 589859) (lf 7583703081)))) (node (node (node (lf 1597573) (lf 846777897163456660) (lf 2056427) (lf 1597480)) (node (lf 12013756563) (lf 1144019321196232862) (lf 3187075) (lf 14227914836)) (node (lf 101165338640532) (lf 13893165199) (lf 3375457) (lf 101165338640532)) (node (lf 56628540203047) (lf 139103322218653) (lf 10201464856) (lf 56628540203047))) (node (node (lf 13221798021) (lf 12416622745) (lf 1657386792662171728) (lf 117659824472116)) (node (lf 117110136283283) (lf 13758931077) (lf 3227943) (lf 138553498501216)) (node (lf 121508719730829) (lf 14698586323) (lf 3539313) (lf 121508719730829)) (node (lf 1433763) (lf 69825364451359) (lf 15771861020) (lf 1433763))) (node (node (lf 40133852209157) (lf 8389107757) (lf 16980598971) (lf 15772074038)) (node (lf 47830836387863) (lf 12175328519692063703106) (lf 3424567) (lf 47830836387863)) (node (lf 253977) (lf 1540282755446259734) (lf 86871082516496) (lf 253977)) (node (lf 11879702695) (lf 140202699612319) (lf 15771877406) (lf 11879702695))) (node (node (lf 113809185431687) (lf 4228309039) (lf 210015244501054) (lf 917571)) (node (lf 100615985488019) (lf 14832771277) (lf 3195211) (lf 100615985488019)) (node (lf 1368227) (lf 9224371956933029675162) (lf 85772107743256) (lf 1368227)) (node (lf 12282405043) (lf 140752589652176) (lf 14362001443) (lf 12282405043)))) (node (node (node (lf 1335443) (lf 170427993604118) (lf 13429788191944845393964) (lf 15033172008)) (node (lf 29139004497941) (lf 1597507) (lf 3350935) (lf 138552693194836)) (node (lf 87421711769747) (lf 62127843434569) (lf 3424615) (lf 87421711769747)) (node (lf 100067236438178) (lf 139103053652125) (lf 10469269532) (lf 100067236438178))) (node (node (lf 4765048839) (lf 12685107355) (lf 2056419) (lf 15772057652)) (node (lf 99516071190661) (lf 47834058006599) (lf 3457321) (lf 917606)) (node (lf 990895282651873420) (lf 1744981) (lf 3219847) (lf 990895282651873420)) (node (lf 1925307) (lf 105784551419033653416149022) (lf 10603487262) (lf 1925307))) (node (node (lf 40134926016521) (lf 139100906021021) (lf 2072701) (lf 589891)) (node (lf 47832447049751) (lf 1925325) (lf 3375425) (lf 47832447049751)) (node (lf 794655) (lf 122060220809366) (lf 100065222246416) (lf 794655)) (node (lf 16040452263) (lf 140202699514015) (lf 327715) (lf 16040452263))) (node (node (lf 113810124955783) (lf 8523341855) (lf 141304358756543) (lf 17046683715)) (node (lf 118208171532423) (lf 8707854109071898083468) (lf 3342667) (lf 118208171532423)) (node (lf 29140078370853) (lf 105181121531399715726917660) (lf 10200875032) (lf 29140078370853)) (node (lf 12282388627) (lf 129757540286628) (lf 835619) (lf 12282388627)))) (node (node (node (lf 4630814725) (lf 855785096552530086) (lf 1957999) (lf 917544)) (node (lf 46732801187861) (lf 1630403) (lf 3547567) (lf 15772336214)) (node (lf 981871590655615122) (lf 53331750363153) (lf 3309933) (lf 981871590655615122)) (node (lf 1333088032240467976) (lf 9298154428528259072156) (lf 100066027552796) (lf 1333088032240467976))) (node (node (lf 10134610055) (lf 16845856923) (lf 137454121795762) (lf 12214362166)) (node (lf 117108525670533) (lf 113263053914246) (lf 3195179) (lf 16912449643)) (node (lf 105014032031895) (lf 120960574963860) (lf 3383707) (lf 105014032031895)) (node (lf 4094009381) (lf 123710025162959) (lf 100066161770526) (lf 4094009381))) (node (node (lf 79174032212100) (lf 139100905906333) (lf 1153060609606910172) (lf 14362001475)) (node (lf 100615582834835) (lf 1794243) (lf 3178821) (lf 100615582834835)) (node (lf 6509797393) (lf 6376104027) (lf 116557896908816) (lf 6509797393)) (node (lf 7583703087) (lf 1585320401457348688) (lf 12214255651) (lf 7583703087))) (node (node (lf 936845489248256140) (lf 105015911309471) (lf 1153061708313116862) (lf 15033172040)) (node (lf 7896026205551422750854) (lf 7449862223) (lf 3359063) (lf 7896026205551422750854)) (node (lf 12148121765) (lf 139103053766869) (lf 13087473688) (lf 12148121765)) (node (lf 1387141674136010772) (lf 196819494158374) (lf 1335408) (lf 1387141674136010772))))) (node (node (node (node (lf 1106053) (lf 846777897163571348) (lf 1941739) (lf 12080021544)) (node (lf 10403094675) (lf 140200551833759) (lf 17249050849) (lf 17046683720)) (node (lf 101715094462601) (lf 14027448463) (lf 3277149) (lf 101715094462601)) (node (lf 30239321546759) (lf 123709890928797) (lf 10201382936) (lf 30239321546759))) (node (node (lf 13221601413) (lf 101717107974297) (lf 69826572574767) (lf 13087703092)) (node (lf 117108257235091) (lf 46734143692805) (lf 3522841) (lf 15033262176)) (node (lf 6241624093) (lf 123159329751244) (lf 3441009) (lf 6241624093)) (node (lf 1417379) (lf 69825498701903) (lf 117658213859356) (lf 1417379))) (node (node (lf 13356032135) (lf 4094074909) (lf 2097336) (lf 123157516910646)) (node (lf 1237015) (lf 1477220814650114056) (lf 3391797) (lf 17046683760)) (node (lf 999903581552459918) (lf 188022797295686) (lf 3539327) (lf 999903581552459918)) (node (lf 11611185293) (lf 140202833862815) (lf 117658348077086) (lf 11611185293))) (node (node (lf 95118293082253) (lf 1564735) (lf 2089087) (lf 1597542)) (node (lf 100615582834823) (lf 7315529805) (lf 3457353) (lf 100615582834823)) (node (lf 303139) (lf 14967070875) (lf 9664593936) (lf 303139)) (node (lf 62125695639569) (lf 140752589668572) (lf 1335368) (lf 62125695639569)))) (node (node (node (lf 1204359) (lf 1499191) (lf 1941613) (lf 589864)) (node (lf 14161240211) (lf 516157) (lf 3293443) (lf 14227955796)) (node (lf 828746454143238280) (lf 16040845519) (lf 3514795) (lf 828746454143238280)) (node (lf 56628540137479) (lf 139103053717709) (lf 138548666662936) (lf 56628540137479))) (node (node (lf 7231862348606289805445) (lf 101717040857240) (lf 1657386792662171696) (lf 123157382692916)) (node (lf 86321931657349) (lf 14295801989) (lf 3375401) (lf 139653010145376)) (node (lf 846763051944411276) (lf 14295916691) (lf 3252619) (lf 846763051944411276)) (node (lf 1532079) (lf 69825364418639) (lf 10469900316) (lf 1532079))) (node (node (lf 40134925950981) (lf 8389107741) (lf 17114816731) (lf 12214730806)) (node (lf 47830433718279) (lf 1695949) (lf 3473719) (lf 47830433718279)) (node (lf 6509813785) (lf 1540282755446259734) (lf 10939924496) (lf 6509813785)) (node (lf 12819243183) (lf 140202699579599) (lf 10604118046) (lf 12819243183))) (node (node (lf 96217938927759) (lf 4228309023) (lf 1720444884026638398) (lf 1597552)) (node (lf 118208171532435) (lf 15906513101) (lf 3244363) (lf 118208171532435)) (node (lf 1466531) (lf 1810525) (lf 86871619387416) (lf 1466531)) (node (lf 12550840499) (lf 1941701) (lf 14362632278) (lf 12550840499)))) (node (node (node (lf 1597587) (lf 1396149973036613654) (lf 16980484301) (lf 835624)) (node (lf 46731190542357) (lf 565315) (lf 3449251) (lf 139652204838996)) (node (lf 102815008792731) (lf 62127843418185) (lf 3457383) (lf 102815008792731)) (node (lf 95668720124038) (lf 9298167940976811344076) (lf 10940022812) (lf 95668720124038))) (node (node (lf 10134560903) (lf 12819325083) (lf 2056403) (lf 12080513076)) (node (lf 117108257235077) (lf 56630687899719) (lf 3506473) (lf 16912449638)) (node (lf 990895282651824268) (lf 1531274456545656852) (lf 3391869) (lf 990895282651824268)) (node (lf 1053944579064430754) (lf 123710025195735) (lf 10940039198) (lf 1053944579064430754))) (node (node (lf 40134926082057) (lf 103915996946589) (lf 68726792364093) (lf 1597512)) (node (lf 47832446984199) (lf 1695939) (lf 3473729) (lf 47832446984199)) (node (lf 237593) (lf 118211594469526) (lf 9664225296) (lf 237593)) (node (lf 16040583343) (lf 8265145767599913156766) (lf 1335336) (lf 16040583343))) (node (node (lf 114908697059465) (lf 69823216705591) (lf 1153061709118554334) (lf 17047249022)) (node (lf 118209782210711) (lf 1695823) (lf 3359055) (lf 118209782210711)) (node (lf 29139809902597) (lf 123709890978005) (lf 98966247473176) (lf 29139809902597)) (node (lf 6863008549520194945170) (lf 61029808136231) (lf 1335398) (lf 6863008549520194945170)))) (node (node (node (lf 9463472261) (lf 855785096552530070) (lf 69826572574823) (lf 16912449576)) (node (lf 83417800140907063963435012) (lf 1728707) (lf 3383707) (lf 14362214486)) (node (lf 981886983818403986) (lf 62127843385361) (lf 3342701) (lf 981886983818403986)) (node (lf 1333091880732508168) (lf 1826911) (lf 10469531676) (lf 1333091880732508168))) (node (node (lf 11208351879) (lf 9224227824150620029082) (lf 1024085) (lf 13087719478)) (node (lf 117110136348821) (lf 44535120453641) (lf 3244331) (lf 16913358972)) (node (lf 105014031999119) (lf 117112082825364) (lf 3408255) (lf 105014031999119)) (node (lf 7315365933) (lf 140202833862871) (lf 10603749406) (lf 7315365933))) (node (node (lf 83572078723204) (lf 851282596235411612) (lf 1153060609606910140) (lf 14362894422)) (node (lf 118207768879251) (lf 1053962173398220994) (lf 3227973) (lf 118207768879251)) (node (lf 794653) (lf 14967087323) (lf 117657408552976) (lf 794653)) (node (lf 3288703017) (lf 123710025212113) (lf 12215148598) (lf 3288703017))) (node (node (lf 936845489248256136) (lf 140200551866551) (lf 1148555359906676926) (lf 835656)) (node (lf 1253401) (lf 100949364644900102929432590) (lf 3424599) (lf 1253401)) (node (lf 11611185285) (lf 121510733455517) (lf 10201137176) (lf 11611185285)) (node (lf 103916265447589) (lf 1612349146650951718) (lf 16912449571) (lf 103916265447589))))) (node (node (node (node (lf 1204357) (lf 828761849185206420) (lf 1958123) (lf 12214255656)) (node (lf 10403111059) (lf 140200551768223) (lf 141304291885280) (lf 117661971955796)) (node (lf 828746454143238280) (lf 14966972615) (lf 3211615) (lf 828746454143238280)) (node (lf 56628540153895) (lf 139103322218701) (lf 10201423896) (lf 56628540153895))) (node (node (lf 11074183301) (lf 12416639157) (lf 140203773255855) (lf 12080185396)) (node (lf 99516339626131) (lf 11953868503918561476612) (lf 3178789) (lf 15772418144)) (node (lf 121506572230797) (lf 114912791199888) (lf 3457393) (lf 121506572230797)) (node (lf 1532077) (lf 69825498701855) (lf 123155772080156) (lf 1532077))) (node (node (lf 7305658333200028598407) (lf 8389107765) (lf 17114833147) (lf 12214648886)) (node (lf 47830433718291) (lf 1477224663142154248) (lf 3473717) (lf 139654889193596)) (node (lf 999903581552427150) (lf 188022797295638) (lf 83572547584016) (lf 999903581552427150)) (node (lf 15906218149) (lf 140202699612375) (lf 123155906297886) (lf 15906218149))) (node (node (lf 112710479126669) (lf 4228341815) (lf 210015244632158) (lf 1925187)) (node (lf 118207768879239) (lf 7315628109) (lf 3490121) (lf 118207768879239)) (node (lf 319523) (lf 14698569883) (lf 138548129792016) (lf 319523)) (node (lf 7583703057) (lf 1153045214564942032) (lf 14227767331) (lf 7583703057)))) (node (node (node (lf 1335431) (lf 170428463505446) (lf 68727060930637) (lf 14227767336)) (node (lf 7748434236364146507923) (lf 499761) (lf 3318163) (lf 15772319828)) (node (lf 101165338640520) (lf 16040714383) (lf 3359079) (lf 101165338640520)) (node (lf 88858040197222780681601030) (lf 121510330736797) (lf 139648178307096) (lf 88858040197222780681601030))) (node (node (lf 2617434119) (lf 1531963) (lf 1657386792661942320) (lf 12080431156)) (node (lf 99516339658901) (lf 954875284410613892) (lf 3408169) (lf 876646)) (node (lf 990878240020267148) (lf 14698602707) (lf 3449251) (lf 990878240020267148)) (node (lf 1925295) (lf 69825364418591) (lf 138548935098396) (lf 1925295))) (node (node (lf 22541666230281) (lf 103916399665309) (lf 17114816699) (lf 138550679928886)) (node (lf 47832447000599) (lf 1679555) (lf 3506487) (lf 47832447000599)) (node (lf 253969) (lf 118211661586583) (lf 9664004112) (lf 253969)) (node (lf 12819226791) (lf 122609976598687) (lf 138549069316126) (lf 12819226791))) (node (node (lf 113810124972175) (lf 8523341879) (lf 1720444884026638398) (lf 16912449603)) (node (lf 118209782145171) (lf 14832738501) (lf 3260747) (lf 118209782145171)) (node (lf 1859747) (lf 53332555767885) (lf 10200834072) (lf 1859747)) (node (lf 12148170899) (lf 1941669) (lf 15033172003) (lf 12148170899)))) (node (node (node (lf 873787397950718084) (lf 105015777091735) (lf 16980484269) (lf 876584)) (node (lf 29138736029701) (lf 581699) (lf 3482023) (lf 123159664394326)) (node (lf 120407194837147) (lf 62128917192781) (lf 3506535) (lf 120407194837147)) (node (lf 10920688686960707141640) (lf 8265136760400524181660) (lf 10469310492) (lf 10920688686960707141640))) (node (node (lf 11208302727) (lf 16845889723) (lf 2056371) (lf 138550545711156)) (node (lf 117110136316053) (lf 56630687883271) (lf 3522857) (lf 17046683750)) (node (lf 1302559) (lf 117112149942421) (lf 3416479) (lf 1302559)) (node (lf 1417261) (lf 140202833862875) (lf 10603528222) (lf 1417261))) (node (node (lf 84122371432583) (lf 139100905971885) (lf 1711436585126035516) (lf 14227767363)) (node (lf 84023517438318590189256710) (lf 1794255) (lf 3522881) (lf 84023517438318590189256710)) (node (lf 6509797401) (lf 122060220711062) (lf 13087408144) (lf 6509797401)) (node (lf 16040452239) (lf 9371950412022486253726) (lf 12080021539) (lf 16040452239))) (node (node (lf 792713258540826760) (lf 69823216672815) (lf 1153061709118554302) (lf 14227767368)) (node (lf 118209782145159) (lf 6376005711) (lf 3391829) (lf 118209782145159)) (node (lf 10773096719422698307588) (lf 139103322218715) (lf 100065759117336) (lf 10773096719422698307588)) (node (lf 1482805) (lf 196819964190790) (lf 1925283) (lf 1482805)))) (node (node (node (lf 10000343173) (lf 828762948696850582) (lf 62129856897103) (lf 17046683688)) (node (lf 83418980732527781374738436) (lf 1859779) (lf 3178773) (lf 138552827412566)) (node (lf 981886983952621714) (lf 62128917192721) (lf 3285391) (lf 981886983952621714)) (node (lf 1333091880732491784) (lf 69825498701915) (lf 13087506460) (lf 1333091880732491784))) (node (node (lf 13355835527) (lf 1548349) (lf 1024053) (lf 12214403126)) (node (lf 117110136283269) (lf 1477224663142154308) (lf 3309867) (lf 17046683755)) (node (lf 122608365592727) (lf 990909030104334484) (lf 3441023) (lf 122608365592727)) (node (lf 11879686309) (lf 123710025162911) (lf 13087522846) (lf 11879686309))) (node (node (lf 86321394720901) (lf 1135011022429913244) (lf 1153060609606779068) (lf 15033172035)) (node (lf 87421443301511) (lf 1679437) (lf 3375433) (lf 87421443301511)) (node (lf 204817) (lf 14832853147) (lf 123154966773776) (lf 204817)) (node (lf 7583703085) (lf 141302345490641) (lf 1335363) (lf 7583703085))) (node (node (lf 936845489248239752) (lf 140200551866527) (lf 17249067261) (lf 1925192)) (node (lf 1261021641035644936) (lf 14027448519) (lf 3473751) (lf 1261021641035644936)) (node (lf 12148056197) (lf 139103053766813) (lf 116558433779736) (lf 12148056197)) (node (lf 103916265447573) (lf 1925227) (lf 16912769148) (lf 103916265447573))))) (node (node (node (node (lf 1335429) (lf 846776247694688404) (lf 1925347) (lf 548904)) (node (lf 12013723795) (lf 860289795624386718) (lf 3162371) (lf 123159530176596)) (node (lf 84122707067016) (lf 16040714439) (lf 3318163) (lf 84122707067016)) (node (lf 56627600613383) (lf 123709890863261) (lf 15771828248) (lf 56627600613383))) (node (node (lf 13221666949) (lf 12416639129) (lf 131407344681134) (lf 116560312827956)) (node (lf 117108525670547) (lf 14295867589) (lf 3227941) (lf 15033303136)) (node (lf 121508719730843) (lf 14430150867) (lf 3482023) (lf 121508719730843)) (node (lf 1925293) (lf 69825364451415) (lf 10469818396) (lf 1925293))) (node (node (lf 1122313) (lf 4094009373) (lf 16980599003) (lf 12214689846)) (node (lf 30238650343447) (lf 1477224663142137864) (lf 3359031) (lf 30238650343447)) (node (lf 253981) (lf 188022327394326) (lf 85771570872336) (lf 253981)) (node (lf 15906349229) (lf 122610245099679) (lf 10604036126) (lf 15906349229))) (node (node (lf 87420906365063) (lf 8523341883) (lf 210015244632126) (lf 1925315)) (node (lf 118209782161559) (lf 14027432133) (lf 3539273) (lf 118209782161559)) (node (lf 1351843) (lf 16846119067) (lf 139647641436176) (lf 1351843)) (node (lf 11879694508) (lf 140752589668560) (lf 14228414548) (lf 11879694508)))) (node (node (node (lf 1597575) (lf 170428463505430) (lf 68727060930605) (lf 14362001448)) (node (lf 1220629) (lf 175926021685296) (lf 3326211) (lf 14227996756)) (node (lf 101165338624136) (lf 1712209) (lf 3408231) (lf 101165338624136)) (node (lf 100617059360903) (lf 139103053717661) (lf 86871887822876) (lf 100617059360903))) (node (node (lf 4764917767) (lf 12819341499) (lf 1657386792527724592) (lf 12080472116)) (node (lf 117108525703317) (lf 1630279) (lf 3424553) (lf 1925222)) (node (lf 990895282651873428) (lf 14430134419) (lf 3187075) (lf 990895282651873428)) (node (lf 1532067) (lf 69825364353055) (lf 139648446742556) (lf 1532067))) (node (node (lf 40133852274697) (lf 139100906021045) (lf 9372081034554964132026) (lf 139650191573046)) (node (lf 47832446984211) (lf 1794253) (lf 3522871) (lf 47832446984211)) (node (lf 6509813777) (lf 122060220809414) (lf 98965710602256) (lf 6509813777)) (node (lf 11745419407) (lf 140202699579551) (lf 139648580960286) (lf 11745419407))) (node (node (lf 96217938911367) (lf 8523341871) (lf 141304358985919) (lf 16913031292)) (node (lf 100615985488007) (lf 15906611405) (lf 3293515) (lf 100615985488007)) (node (lf 1351717) (lf 53332555767837) (lf 10939990040) (lf 1351717)) (node (lf 12550856883) (lf 1613989) (lf 15033720928) (lf 12550856883)))) (node (node (node (lf 2483101701) (lf 101717107859607) (lf 15906480301) (lf 1925160)) (node (lf 46732801155093) (lf 1614019) (lf 3514795) (lf 14362132566)) (node (lf 120407194820755) (lf 62128917192777) (lf 3539303) (lf 120407194820755)) (node (lf 1333091880732508196) (lf 9298167940976811278492) (lf 98966515908636) (lf 1333091880732508196))) (node (node (lf 13355786375) (lf 12550824091) (lf 1728691) (lf 139650057355316)) (node (lf 99516339626117) (lf 118211393151111) (lf 3162411) (lf 1925232)) (node (lf 87421577519247) (lf 120960574963908) (lf 3359103) (lf 87421577519247)) (node (lf 7315267629) (lf 123710025195679) (lf 98966650126366) (lf 7315267629))) (node (node (lf 84122371432581) (lf 139100905971869) (lf 141304224522429) (lf 14228676692)) (node (lf 87421443301523) (lf 1925327) (lf 3547567) (lf 87421443301523)) (node (lf 237585) (lf 1794139) (lf 9664266256) (lf 237585)) (node (lf 1450033) (lf 1843297) (lf 12080930868) (lf 1450033))) (node (node (lf 936828446616682632) (lf 69823216672799) (lf 1153061709118423230) (lf 14362001480)) (node (lf 7895918115861830975622) (lf 5302181903) (lf 3473749) (lf 7895918115861830975622)) (node (lf 10773132750418740527108) (lf 123709890977949) (lf 10201096216) (lf 10773132750418740527108)) (node (lf 4094074917) (lf 196819964190758) (lf 917539) (lf 4094074917)))) (node (node (node (lf 11074084997) (lf 855785096552431766) (lf 62129856897071) (lf 100067638165556)) (node (lf 86321931657363) (lf 1613893) (lf 3293463) (lf 139652339056726)) (node (lf 1286173) (lf 123709085573265) (lf 3375473) (lf 1286173)) (node (lf 10994736881380318609442) (lf 69825498701911) (lf 10469572636) (lf 10994736881380318609442))) (node (node (lf 11208417415) (lf 8389107771) (lf 696373) (lf 116560447045686)) (node (lf 6641530511650192507012) (lf 12101424440460528091144) (lf 3326251) (lf 17047576702)) (node (lf 999886538786652302) (lf 120960574849172) (lf 3473791) (lf 999886538786652302)) (node (lf 12685025453) (lf 140202833862863) (lf 10603790366) (lf 12685025453))) (node (node (lf 95117487743109) (lf 1135011022429847708) (lf 1139548160517701820) (lf 15033983072)) (node (lf 100615985504407) (lf 5436448837) (lf 3408201) (lf 100615985504407)) (node (lf 794649) (lf 14967070931) (lf 9664512016) (lf 794649)) (node (lf 3288670225) (lf 1153045214564942032) (lf 1597603) (lf 3288670225))) (node (node (lf 1543675923) (lf 105015642808479) (lf 141304359002337) (lf 917576)) (node (lf 84122774184073) (lf 14966989007) (lf 3490135) (lf 84122774184073)) (node (lf 810742502000967812) (lf 123709890928845) (lf 117657945423896) (lf 810742502000967812)) (node (lf 103915996881045) (lf 893035) (lf 17046683683) (lf 103915996881045))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x86a363c2b30685 0xf2c1a746c983d2 0x1b3629c84f88d97 0x144c1fc46cf89ba) (w 0xd2424ac4fd092a 0x131a368c2b3030a 0x83c25086d38a72 0x14ce29a85328dab)) (q (w 0x11ca36bc41b08cd 0x8c408e46d98866 0x128236dc12d0266 0x14f423446dd8d9a) (w 0xb6a36fc4fb0926 0xce2370c3c1076e 0x1b9622c86e38866 0x1162373c0d1041d))) (q (q (w 0x3841a846e9888a 0x1bb629c85368dd7 0x1bbe06b80dd0029 0xd12378c0d1068d) (w 0x3441d686f38dbe 0x1bde23e86e88deb 0xce237cc6350c6e 0x14c427446fb816a)) (q (w 0x1bf6222845c89d3 0x13f2284c5390a11 0x87a37fc5130a4e 0xa0c10d47018506) (w 0x1c1629a84f48e07 0xd4227cc50909f1 0x8a43014509877a 0x1c26222845a8e0f)))) (q (q (q (w 0x1342385c26d08d1 0x11fc37e470d8a72 0x1c4636984d08e1f 0x1c4e2cb80b50b41) (w 0x180a38ac4c70419 0x147a38bc60d016a 0x1c6e28687198a72 0x116a246c48d093d)) (q (w 0x2d431a449f886a 0x2d4349471d8d22 0x141c277471f8c6e 0x1c860cf82c9097a) (w 0xd0a391c1ed0405 0x124425f42f785ee 0xc9c19c44bf833e 0x1c9e12b845c8e4b))) (q (q (w 0x189a375c3cf0dd5 0x1c4e38980ad015e 0x6ca394c38f0671 0x14d4261472b837a) (w 0x1cbe12b82028e5b 0x14da398c27b0365 0xe041f1470d8e1a 0x1cd61de83548e67)) (q (w 0x87239bc5390a19 0x12f40cf4739886e 0x1cee1e183e6897b 0xf8a29bc7190a6d) (w 0xe24393471986ba 0x16cc2de80148e7b 0x38407280db0b7b 0x196c37785c28e7f))))) (q (q (q (q (w 0x176a377c73f0bd6 0x1cfe0b4816b043a 0x52397c1e90e5d 0x19cc32780e301b2) (w 0x15f411486268e83 0x15cc11285748e87 0x89c114861e8e8b 0x10f42c547458e8a)) (q (w 0x1c5624d87148e8f 0x15a23a4c26d0419 0x14d4256474b82b6 0x126428044c38986) (w 0x15aa3a6c4cf0696 0x13fc1a1474f82a2 0xe7c10684cd092e 0x14b427d475184da))) (q (q (w 0xd0c3aac53d0ea7 0x1d6629684e08eaf 0x13223adc44508e5 0x834264c53d0a5a) (w 0x1442a2475d88d2 0x1d8612a81b28ebf 0x1d82257c52d095d 0x131c1084761849e)) (q (w 0x7a4102449b8936 0x1d961cf83428ec7 0x137e27a853509bd 0x94612882590365) (w 0x23212cc491091d 0x7040d9448f83da 0x1b24102820304f2 0x142c27f449183d2)))) (q (q (q (w 0x14d6052872289eb 0x15f2391c0b70e5d 0x10f43134767887e 0x125c27f83468ed3) (w 0x8423b5c213099a 0x13fe27f8497099a 0x66a226c44d0365 0x139424b84b303c2)) (q (w 0x139224bc317058a 0x12ce259876d8a16 0x128a3b7c19b058a 0x24c2cb44a38932) (w 0xccc26f82be8ee3 0x1dce089814089bf 0x12d23bac1e90401 0x126426744b58932))) (q (q (w 0x133e13184668933 0x1dde02983170589 0x1d8a3bcc1790ee9 0xc5c15e4763844a) (w 0x12ee25d819e8ef7 0xb223bec0530585 0x9340d944eb89d6 0x149c292424d84a6)) (q (w 0x1b0c23e86c08a4b 0xf2408a83688eff 0x24c2cf43698896 0x1e0e01282028f03) (w 0x138a3c2c1c10405 0x25c3b844e38a4e 0x1dc604481f2812f 0xc7618b831d0aad)))))) (q (q (q (q (q (w 0x15323c3c2250ee9 0x1b223c4c053009e 0x24c26f478b844a 0x1224243800089bf) (w 0x122621f8634890f 0x12c23c6c4ff068d 0x102422644b18a4e 0x1e3e1358212889b)) (q (w 0x16e23c8c44508e9 0xc9c1a847938192 0x124c29e870a8f2b 0xe7c1a4849389f6) (w 0x13ee21e864c8693 0x2323cbc2ab067d 0x5542cb47998222 0x1e760ad85968f37))) (q (q (w 0x1da3cfc43f0d21 0x14e425547a180ae 0x1bd2263c4c70f47 0x10fc34946f584ee) (w 0x1e9e21f86848f4b 0x8323d4c15b0b59 0x9c423447ab84d6 0x1eb621d863e88d3)) (q (w 0xf623d7c0c30f19 0x13a428243d989f2 0x73c03a44e98592 0x1e8602e87a089f3) (w 0x97a3d8c43b0c4d 0x69413047b38382 0x14dc215425d84ba 0x1ed61cf870a84c3)))) (q (q (q (w 0x1aa23dbc43f0d0d 0x10f436247b9887a 0x1ef6193833a8f77 0x86a234c3ad08d1) (w 0x66a3dfc22701be 0x24c2cc47c180a6 0x1f1620d84648f87 0x119429bc5370859)) (q (w 0x1f26296853c8f8f 0x72c14481a503cd 0x6840d282888f97 0x1400180f68f9b) (w 0x7a43c1878681ef 0xcb41d9834e8f07 0x14c02685568f9f 0x142e2858514809b))) (q (q (w 0xd1a3e8c3c308ed 0x13923e9c3fb0dfe 0x10c10e44e58a16 0xe641ef450b8082) (w 0x10ac38d83f48fab 0x1f6629685228faf 0x1ce410d81cd0325 0xe9c39047db886e)) (q (w 0xb8c207827304ea 0x10ac233846505ea 0x14b428f853d085a 0xfec28685110a72) (w 0x10b2139c41b030a 0xd408642758a3e 0x43c00f82048fbb 0x14f423647df8162))))) (q (q (q (q (w 0x10b2236c5110a5a 0x1f2428842bb8576 0x18c437085b68f93 0x149c28946e18c46) (w 0x149e1de83e68a27 0xecc3f0c37707c5 0x14363d1850c8fc7 0x5a40e480e30325)) (q (w 0x4223d1c2190436 0x1eca3f2c10d003a 0x1ece1028203045e 0x13823f3c0ad0411) (w 0xb1c21784e18fb2 0x8ea3ecc0510636 0x1d541a2423b8226 0x7400f82088fd3))) (q (q (w 0x1fb622d86ba8fd7 0x1fbe347841b0d11 0xcea395c1cb0e55 0x96400047f1816a) (w 0x1fce159876a84b3 0x1fd632580d10b95 0xa223fbc06b0289 0xa0439847f9845e)) (q (w 0x1fee0d5825e8e63 0x8623fec17d0409 0x1114140847503a2 0x1b240e6821c83a3) (w 0x138416241cd83d2 0x1ffe18d841b085a 0x1fe636481cd0ff1 0xd423c2c7850409)))) (q (q (q (w 0xc07c48018776 0x106c21540f9800a 0x7840ef85629007 0x135626b84d4900b) (w 0x11a226bc7310d91 0x79a403c3ad0fd2 0x12443fc41bd837a 0x12460f48203039a)) (q (w 0x1f4e20d82b30fa5 0x7460f481d10ec1 0x1fe601a803b00e9 0xfea404c03f0431) (w 0x202e159841b08da 0xce2288c52d0a21 0x8419d452d8702 0x203e06f8108901b))) (q (q (w 0x1662408c3eb08b1 0x1c0a409c64d0496 0xfc240ac1e901be 0x9f423b44318862) (w 0x64240bc44d0366 0x5ac0f9419182d2 0x113e204844e83e7 0xae2213c405084d)) (q (w 0xa5c15642b98532 0x64e0b48192855b 0x1dc20bfc16702fd 0x88c40a4771846e) (w 0x1cae0b3872a902b 0x632208c3ff0821 0xa4c152418d82ca 0x5d60b18174854b))))))) (q (q (q (q (q (q (w 0x1d020bbc16302ed 0x8943c147418c02 0x1e3e068878e8f07 0x1f6217bc3ab05ed) (w 0x122c00047d983c6 0x122e25b819e8003 0xb220cfc4b9033d 0x13bc16444b789da)) (q (w 0xb2627882c88973 0xbee29c84f305f5 0x67a245c52f0915 0x14ac253419f8a62) (w 0x12a629584a8894f 0x12da26dc52b09b5 0x141c00044b78a3a 0x12e628384b88003))) (q (q (w 0x52276c6670029 0xa6c00a42d385a6 0xa5e14b80148537 0x52148c2910029) (w 0xa7400a42998532 0xb361668014853b 0x5216cc2d90029 0x194c00a44ef8c12)) (q (w 0x13ce32b801489e3 0x52283c66f0029 0x19ac00a451d8ce6 0x14be32d80148a57) (w 0x52298c63b0029 0x15e400a45398cc6 0x182632f80148af3 0x52311c6230029)))) (q (q (q (w 0x167400a45558aaa 0x4e00982da802b 0xb6a2cec5df05b5 0x3c16d40098012) (w 0xb6e2fa859c801f 0x1dc2276c5f509d9 0x1774148459d82d6 0xa760b6829c8523)) (q (w 0x13c2277c5d309dd 0x179c27945df8bc6 0x141e2fe850689e7 0x14aa28ec6010a39) (w 0x17ac297452b8bf2 0x14c62ed85308a5f 0x15e229cc5f30a71 0x17bc30445798ade))) (q (q (w 0x188e2eb86228c13 0x522a5c54b0aa9 0x9142d640158b26 0x36414b45558486) (w 0x9ac373463b81c6 0x150c24c820e8ca7 0xed41df800e8caf 0x197e0e3845c8cb7)) (q (w 0x86a331c2770dcd 0x2cc27746678e62 0xacc316466b8146 0x74c143466f8c4a) (w 0x19ce222875b08ee 0x1dc6319841b0c59 0x2066122824b0b2d 0x118240dc32b052d))))) (q (q (q (q (w 0x94100481d871e 0x20862228476903f 0xfda411c4190855 0x8ea412c41b030a) (w 0x1004215423b83d6 0x58c0cb482787fe 0x128c294482982ca 0xcbc075808c9057)) (q (w 0x236052811103da 0x12e625c85190821 0xfda28cc16f040d 0x2ec19c482d8836) (w 0xfe2418c38f105f 0x2f41484833830a 0xbbc22e48358152 0x60e0c1821085df))) (q (q (w 0x1afc004800f0a39 0x20e61418820906f 0xb6016802f07f1 0x1732017c3cf08ed) (w 0x66241dc6c5079e 0x10d422e419980a6 0x14c162483d840e 0x2106193882e907f)) (q (w 0x210e0b38029052d 0x842422c0f30441 0xbb41cb4847818e 0x3c29748498676) (w 0x212e34c80130012 0x83a426c50d0335 0xabc1aa484f8da6 0x214e112844290a3)))) (q (q (q (w 0x145a42ac26d041d 0x1bb423348578932 0x1c5638a84aa90b3 0x20de35f8013106d) (w 0x216e34183cf0b7d 0x217633883cf0b75 0x208242fc47d0e11 0xbf4191486188fa)) (q (w 0x219621a820490c7 0x219e05d80bd0029 0x219a427c84f09a1 0x1cfc3ed48678152) (w 0x17021a6c20b069a 0x80a434c5cd0876 0x12643a4481f903e 0x20960c288250a2e))) (q (q (w 0x1d6c435c1d3084d 0xbbc42f486d9042 0xdbc393859885df 0xcbc14d486f86d6) (w 0x31e06385c290e3 0x21ce13481890419 0xa5414982bd0ca1 0x1ec00d807890eb)) (q (w 0x21de1e2834e8037 0x113a43cc3070571 0x11d211ac46f046a 0x120c221446f884e) (w 0x21f6240844290f7 0x21fe06b80dd09dd 0x11aa440c381067d 0xacc3ff45418a82)))))) (q (q (q (q (q (w 0x220e01b82b88fff 0x42a442c0e10a11 0xd42443c21d006a 0x15c087488981ce) (w 0x223636686c69117 0x223e073873906a5 0xd44448c3050571 0x225619783531127)) (q (w 0x225e02a80dd0219 0xe9444cc41b08d5 0xcc087489b84e2 0x1c6c1fd489d8212) (w 0x27c05584ee913f 0x106c27a85409143 0x9fc3df45418d8e 0x229614284769147))) (q (q (w 0x229e03581c900e9 0x13ba454c32706a5 0x1e2a455c0bd0152 0x1172404c1e91012) (w 0x22b6222847d03a2 0x87a457c03f0325 0xbdc17d48b18302 0xbde36684210562)) (q (w 0xcda17dc2cb0729 0x13c3ff48b3864e 0x22d63668346809f 0x118245bc4dd0589) (w 0x1f2423348b98702 0x22f612987789177 0x202a45fc0b70ff9 0x22a2405c271075a)))) (q (q (q (w 0x59410648c181ea 0x231606683469187 0xae2463c26d0ce1 0xd941b1834f05aa) (w 0x232e21e866c9193 0x19b4466c43b0ca9 0x234621f8654919f 0x234e19b80270671)) (q (w 0x19b246ac1530b35 0x10fc31048d78876 0x80c0f6884291b3 0x20d419c48438412) (w 0xf8c24088c6906b 0x12640af865d041e 0xd8c14a88c50a02 0x231e32c80cd06ba))) (q (q (w 0xd2e1d686df0695 0xce436fc0830521 0xd961ae836511a6 0x19a2249c39f0925) (w 0xa5446dc2bd062e 0x194427e84e30526 0x19c445285ba91bb 0x23741a3876501a2)) (q (w 0x11740e382310366 0x19942ee829508b2 0xd9e1ae836306ce 0x8a4452c43d0c41) (w 0xd9c336844311bb 0x232432c88c70aee 0xf8c32e43678c72 0xd9e1ae836306ce))))) (q (q (q (q (w 0x1d92463c48311ad 0x19b423e86710926 0xd9c463865d0876 0xd9432a8659052a) (w 0xf8a1b2c6391192 0x7540a243678906 0x2cc36f48c788f2 0x7b40be82908dbf)) (q (w 0x1dea464c2030412 0x1bc23bdc293052a 0x5f410346f1852a 0x238619386ea91bf) (w 0x238e0558057020d 0xd2e06882950695 0xa42472c295068d 0x512473c0130012))) (q (q (w 0x166a474c3e70606 0xa5441948eb8222 0x23be1e1847891db 0x23c604180b90521) (w 0xfd2479c4450e79 0x16ea45dc41b1176 0x57c32e48eb91d6 0x23c4155888091eb)) (q (w 0x10cc22e82310236 0xa44241838111a6 0x2cc1c7879691ef 0x23ee0ad859a91f3) (w 0x19740af857711f2 0x117a47bc29111ee 0x5542bb48f98826 0x10fc310881f0452)))) (q (q (q (w 0x23f62cd811b0462 0x236412b80b711bd 0x23dc32a829111fa 0xa143e848fd86ca) (w 0x2247fc483088a 0x24061f483c105d6 0x46c481c25711b1 0x24041f149058462)) (q (w 0x118422e8449023a 0x241424186650712 0x154c3ec86069203 0xf9c328831f0cd2) (w 0x102c00483c10526 0x8e422e845b070a 0x2414480811b0232 0x195447e865d0906))) (q (q (w 0xa441b2866511ee 0x1cf6241873c8fb3 0x57c2bb82291191 0x1cf432e80b704ae) (w 0x167411b811b086a 0x8de14883650fb2 0xd4a2cec31f07cd 0x4c3ecc351060a)) (q (w 0x2326042808b0cca 0x10fc08482290c41 0x20c47c838b0caa 0xe1447a48f7810a) (w 0x232447b857711f2 0xe4447d865c9193 0x80a47ac8f9070a 0xf4423b48f78452)))))))) (q (q (q (q (q (q (q (w 0x9ac33885bb08fa 0x23aa47cc26304da 0x23f60a888eb82b6 0x16ec2a983c10b39) (w 0xe242cd814702ae 0x240647e865d0906 0x1974338834b11d5 0x240422e848308fa)) (q (w 0x196447a801311f2 0x15da464c6651192 0x10fc31088f702a6 0x23ac296865491d7) (w 0x4441a585ba91d7 0x22404588eb0b36 0x11821a5c26d0106 0xee400983850826))) (q (q (w 0x120c1a5865906a2 0xd2e042808b0cca 0xd2c475c8fd0cb9 0xd2e46484450ce2) (w 0x232604280830211 0x22c041852d11d5 0x2324114862111a2 0x23ae48188d49193)) (q (w 0x195446a81270671 0x15dc045808311d6 0x18e411b834b1192 0xbb419d408386ca) (w 0x212419c42378672 0x166c0aa865c8697 0x8c447b88a49093 0xd2c21b808b0236)))) (q (q (q (w 0x19b442485770dbe 0x15c0b085528dbf 0x212446e810e9093 0xa4447880830cda) (w 0x21240af85769093 0x19741b280830dbe 0x23261e583509093 0x188447b814b0aed)) (q (w 0x16ec19c8127087a 0x212404580890222 0x19b41b286df11e2 0x19b4466865d0106) (w 0x6143d540898106 0x237443e408b8c0e 0x20e04180890cda 0x22ea044c7c907e9))) (q (q (w 0x19a43308127852a 0x18e4041867104da 0x106c04487c48107 0x9b42334089852a) (w 0x1b7e1bf833e86cb 0x23b40c280531099 0x19a4330865103c2 0x20c2bb86070f93)) (q (w 0x1041a840838c72 0x23b43304849869e 0x18e2426c4dd0e6e 0x19a23e4c6070f92) (w 0x46409a885d0112 0x19840078237015e 0xd4c1cd8363056e 0x39446783271092))))) (q (q (q (q (w 0x2c33287c90aee 0xadc1aa41358106 0x3c45dc0f10f93 0x2c1c483850232) (w 0xf7c1878874919f 0x21241968665119e 0x19443bd865d0906 0x22c2dd477b8cd2)) (q (w 0x1d2442e408b877a 0x22c32e818502a2 0x145424c876d0ef6 0x198430388ed0a2e) (w 0x22e0418639026a 0xfd209ac3271091 0x9b4093477b88da 0xb0c36788c4824f))) (q (q (w 0x8a4303857700a6 0x215242ec293052a 0x49c33448558932 0x110a467c4810ce2) (w 0x217632e88cf10ba 0x46c20982311171 0x2bc1e08363001e 0x3442bb85bb06ce)) (q (w 0x145c24c8211019a 0x1994303818511da 0x19741c088cf0016 0xfac44042318cc2) (w 0x233c11883678dca 0x234432e83810cc2 0x8c6330885d0c42 0xaf242ec0dd0289)))) (q (q (q (w 0x13f427183e7061e 0xf041498295118a 0x1c4119885d0aee 0x3c08c811b0782) (w 0x10ec32a837f0706 0x233c005866506ba 0x22433841198cba 0xf8c1cd83c30cd2)) (q (w 0x8e4119846e90bb 0xbfc08e83d50356 0x2c1f183e906c6 0x8c4336811910ba) (w 0x1964330865d119e 0x2261d680888233 0x8c6239886b08ed 0x22c04181190ca1))) (q (q (w 0x6143a840838c72 0x4660c2878c8117 0x23b428a876d11b5 0x19443038293052a) (w 0x20e04186610c72 0xc9c11cc0af0e51 0x1d46219884888df 0x30c07288e50cb1)) (q (w 0x1c661b187188f1b 0x239a42ec32b0671 0x1f22440c665001e 0xf041f047c981ca) (w 0x2356023810691a3 0x236e1d983b91101 0x198e068874d0cc5 0xcdc3a6c43308b1)))))) (q (q (q (q (q (w 0x110a46ec2e705d6 0x233c33048e58452 0x239e1c383e0919f 0x18e43d5873b0b75) (w 0x61447685170932 0x49c33886070c72 0xc6c21641278c72 0x49c330451783ca)) (q (w 0x19c433185ba824f 0xe6c14a83b5076e 0x233c09386688cc7 0x137c2cd41278c72) (w 0xdac1b983770caa 0x229226fc293052a 0x10ec32a8329106a 0x49c187805309be))) (q (q (w 0x166e196884889bf 0x196446286cf057d 0xa5402984df0b36 0x49c18786390526) (w 0x4fc0338324857f 0x1b343c686f10b76 0x21d2041c6390106 0x1964187808309ba)) (q (w 0x20e16a81270b36 0xce426fc0a30521 0x23341b9832911a6 0x194415f85770106) (w 0x14442682c08107 0xc7c3288553057f 0xa5404182c19102 0x49c18786390526)))) (q (q (q (w 0xa541ba82c08107 0x18e41f1830f0526 0x20c3368483024e 0x196433188808107) (w 0x18e404188db05fe 0x21d2041c607024e 0xfd4160c5150eda 0xa4c14a82be8a2b)) (q (w 0x194418786390c0e 0x49c04183210aa6 0x198416088ec8107 0x197432883170c72) (w 0x10b2041c6070106 0x1b3c43a412783c2 0xafe32883170d8e 0xb0614a841b0a29))) (q (q (w 0x19a226fc0b309bd 0xae41a740838106 0x154e05a87248a2b 0x87231cc32d06a1) (w 0xe7c15f465183e2 0x21ec23e865d0ce2 0x1b3e07188868cc7 0x21f432e83a1057d)) (q (w 0x37c2dd80890ce2 0xc9c32c86cf0fb6 0x20c2ee833b086e 0xdc08640898cc2) (w 0x16ee07188c1057f 0x16ec32c86631195 0x2cc05a82910c42 0x20c22180890146))))) (q (q (q (q (w 0x198c46b40898cc2 0xafc15c42918886 0x39c1a98351060a 0x106c3bd42bf8106) (w 0x98c238839b0ce2 0x10dc285821b06aa 0x196407382bf0fb6 0x198404486550522)) (q (w 0x177414a84430cd2 0xd43ed40898106 0x2222ddc10b0e72 0x110a044c083044e) (w 0x10c26f466388fa 0x1bc61c0833689bf 0x8123b6c47f0dd1 0xdc447477b816a))) (q (q (w 0x2d4452478d806a 0x88c45248358212 0x220241ac083106a 0xce411b830506f2) (w 0x19b4193835106a6 0x8e447d484d906a 0x144c1fc866090eb 0x60414a876509fa)) (q (w 0xd4c26f884c852b 0x197414a8659064e 0x19b4331867110f6 0xa560418227106a) (w 0x197414a873910e9 0x19b4041822710f6 0xaac31d4295906a 0x22404185dd052a)))) (q (q (q (w 0x198414886688113 0x1f6a148c0890caa 0x39c15f87390fba 0x20c2ee82910cb2) (w 0xa4411188d88523 0x22604486550106 0x13ca148c2830441 0x1a3400780090026)) (q (w 0x8ee13e823a852b 0xafe05080b109e5 0x137e04f80ab09e5 0x18ee0b081510a91) (w 0xba32cc15f0e9d 0xbe222828508fa 0x2400780130af1 0x8cc08d46618b0e))) (q (q (w 0x8ce39887908237 0x11640e3822f0365 0xcb443b41c788ba 0x19b608d813e8cd3) (w 0x5d2338c0e706a9 0x425380d30306 0x109a0bac4bd0976 0xd120c1c1d5061a)) (q (w 0x143441441d5873e 0x17dc15981e107f2 0x21c2186c1650be2 0x38437588970fca) (w 0x133427a83448d1b 0x1752373c6e701a2 0x12cc163474f887a 0x12c446a8194858f))))))) (q (q (q (q (q (q (w 0x17640f087490996 0x58c0b282270ba2 0x7842e844b38212 0x17dc04784b28ecb) (w 0x20d604781088967 0x17ec41a82290e9d 0x12ce25985ff08fa 0x178241ac4d1051d)) (q (w 0x37c2f485b11016 0x1b5a405c16501ce 0x9b4426c4990a86 0x202c2ec88718e92) (w 0x17dc2ff81650be2 0x12c40ca480b8902 0x176410884cb0ba2 0x30c0b1816501be))) (q (q (w 0x5442f64195808e 0x6542d8880b10eb 0x6543b285f6832b 0x1754114810e832b) (w 0x202e2fd843d0ecb 0x13d40ea85ff08fa 0x21de0b28211099a 0x21dc2f684831015)) (q (w 0x37c07085d90bd2 0x21d2405c1950186 0x16c421e85fb0906 0x12cc0ca87651016) (w 0x7844144195811e 0x202e20d85f08ecb 0x7843e0850d07ed 0x59420d85d10bc2)))) (q (q (q (w 0x17c42fb84810bfe 0x17b2286c2250886 0x1436286887582be 0x15b440a81510b61) (w 0x21f42f648778a1a 0x1efa43bc22510ee 0x11a423385b104c6 0x106c1fb85130a7e)) (q (w 0x133c3c5446982ca 0x17a428980e70a7e 0x17c420d846907ee 0x15b40f481650bee) (w 0x11a643b85ff0a1a 0x6660b181650331 0x21ea267c39f08c9 0x144c1fb450d8452))) (q (q (w 0x10dc10248778996 0x13fe27f83449103 0x106c13187910bfd 0x221e1fb88c30832) (w 0xfda3b2c7650bed 0x1324233446d88da 0x5943a4826d0993 0x17c2447c4690bb2)) (q (w 0x20a4255873707ee 0x17440b285f703c2 0x11ec2198350914b 0x9ac06185b1079e) (w 0x1b4c461821104c6 0x17440f088290956 0x17640b288a50832 0x17da234c5f708d2))))) (q (q (q (q (w 0x11a42ff888f1016 0x16c61cd87c488d3 0x17a4186c30d0bc1 0x20b2234c5d108d2) (w 0x11a43a7480b82ca 0x17fc40585f08e9f 0x202e113887a8bff 0x1642416c38908b9)) (q (w 0x8f4121845d071e 0x75624981d4911f 0x1752186c30d0ba1 0xfa2249c469111e) (w 0x1d3c2fd488f85fe 0x14c1638198914b 0xe0c2f685e1062e 0xcec19c8591053e))) (q (q (w 0x11a42ea808f0122 0xc342f483270bee 0x66624188748123 0x7e424984450bfd) (w 0x1d3c2fd81630122 0x175441484ab0e6e 0x6642fb81e108d2 0x1d92048c74f0bf6)) (q (w 0x174404884c50962 0x39c25984428123 0x15b418685e9044e 0x221c2ec41998122) (w 0x7e40cc85f1032a 0x12c43698737098a 0x78412188290956 0x59411c85910ba2)))) (q (q (q (w 0x17dc23485d502c6 0x15b418685e9064e 0x1792048c8a50122 0x11a42ea8091087e) (w 0x22604485768123 0xafa0b1c2251011 0xc9c4644165816a 0x66617488dc832b)) (q (w 0xbba15fc00b1129 0xffc25c42c7888a 0xc3611288ac85df 0xb1a17bc3ab05ed) (w 0xc4417b42c788fa 0x2ec371872685ef 0x1d7c2bd43ab871e 0x1c540cb404d809a))) (q (q (w 0x124e0c2821088d3 0x12ce223837d0e4d 0xacc07e86dd1189 0xd1a25cc0cd00a6) (w 0xfd22b6c2b3018a 0x33407e45778566 0x39406d851c8b23 0xd1e15983468ba3)) (q (w 0x26a2eac0cf0421 0x26e0488487093a 0x4222ecc0b11115 0x1a7a2f0c0db0142) (w 0x173a2f2c3a50742 0x17962f285c3073e 0x1d6a2f4c88f07c5 0x6dc17745ed88fa)))))) (q (q (q (q (q (w 0xa3a2f8c429085a 0x10c1aa45f7909e 0xdc1aa45fb807e 0x14dc23545ff8066) (w 0x9dc06882128a6f 0x11961d3846484ef 0x1b76190831f0011 0x9ca371c47f1071)) (q (w 0x24424342738122 0x9660488258890f 0x12f2000c0910001 0x24425f44bd8122) (w 0x12ee04884ba897f 0x67a245c0910915 0x244390419f8122 0x24604881748e2b))) (q (q (w 0x6320bac0a709dd 0x14da0c6c4bb0952 0xc5c21644a9862e 0x2400786088e43) (w 0xb22393c6a50026 0xdf4330425984b2 0x3b41a842c98722 0x10d422c474f865e)) (q (w 0x1d9611181cc8ebf 0xd52404c0e70f29 0x6ac12d48298572 0x1fc04d48398342) (w 0x2c411187fc8137 0x9661508258909f 0xab40108027021d 0x21d6257853c855b)))) (q (q (q (w 0x106c0c28467032e 0x222e0868586910f 0x43a447c0d10ed5 0x66a44ac10d0102) (w 0x38c27648a5898e 0x61410648ad81b2 0x23263e0867c9187 0xcd445681f30871)) (q (w 0x43415680b50166 0x23242c3810f112a 0x66c0b7804707e2 0xb440d88409032e) (w 0x6c630b84070806 0x145219ac4a301f9 0xfea251c135064e 0x103c38a485190a2))) (q (q (w 0x23260c98218915b 0x22be10c88af0435 0x232e0b181e91191 0x42237fc6ff0d8d) (w 0x1f72466c0a101ae 0xc9c469403f807e 0x1ce41a847dd8702 0x814056825e8e73)) (q (w 0x6143a442018402 0x110a467c49904bf 0x27c27648d5844e 0x129e25384ba91af) (w 0x11641c481530b51 0x79a25dc4030812 0x1b5a0d3c1ad034e 0x236e28f88d98dda))))) (q (q (q (q (w 0x57c44548dd8e42 0x8f412287ec9117 0x41a3f6c4030812 0x64a441c3531106) (w 0x10c15c48eb806a 0x23c620f871491db 0x20d636981e11069 0x11ca47ac43d0c61)) (q (w 0x23e620284090786 0xe7c06687e9099d 0x1fa605a8202899f 0x1d7247dc7370aed) (w 0x133c1cf834907e6 0x1f4a1a4c0cd04da 0x1ce21f9c185019a 0x10c3ed44cf91da))) (q (q (w 0x1d7639c835106aa 0xe5a47ec71b0aed 0x240619b833b015e 0x125c06180471115) (w 0x1a6415981850da2 0x161c35785f50d1a 0x172430b867d02be 0x1adc0b0856102a2)) (q (w 0x240e01f81929117 0x1c060d680df0e02 0x11ec03d813b0219 0x222c24b839b008e) (w 0xc8c0d384050812 0xb5c1eb86b705a2 0x158434686990566 0x61433e85f502c2)))) (q (q (q (w 0x5442e487010c92 0x1abc30b815f0b0e 0x4243f288d6834f 0x57c2c380e1112e) (w 0x5442e481610ac2 0x147a2d4c15b0b52 0x106c39085f5911a 0x1adc30b81e10d5e)) (q (w 0x16a434c839f0cfa 0x1a920d3c1a70d7e 0x23e22d4c1a710fa 0x195c385468d8902) (w 0x9b4380c0cd0caf 0xef407987389117 0xa7c16182b30d32 0x6140b7864907e2))) (q (q (w 0x1d643e0819d0302 0x100c2a1853d096a 0x23d2446c053080e 0x9b432481ad1196) (w 0x1aec44686d704c6 0x185c35b81e110f6 0x5242e4868d0d7e 0x19f435781a70d4a)) (q (w 0x1d5e3ab87c4911b 0x1d5a270c4e1107d 0x194427647578566 0x1ffc2b088970326) (w 0x37c08687e5008e 0x19243ab83ad0b92 0xff40d682b304e6 0x6c20d6c6af0cca))))))))) (q (q (q (q (q (q (q (q (w 0x1e3427641b1830a 0x39c15f810d0fca 0x150c25a81b10c92 0x185c35b81e10f8a) (w 0x1afc44685870d5e 0xab41f841b18b52 0xb44136888702de 0xab60f084070806)) (q (w 0x192407384cf0ce1 0x6c41cd84a3055a 0x1afc30b86b705ae 0x22342c386af0b52) (w 0x6c40d686988363 0x1adc0f0887b0d76 0x1a9444685870c2e 0x19f42d486bf034e))) (q (q (w 0x1a340a485c8834f 0x6b635f815f0d4a 0x134436988c30d5d 0x7843f681b1851e) (w 0x8a432486170c62 0x1adc0d68587044e 0x102435f847504c6 0x6b60d38441080a)) (q (w 0x11040af84bb0d49 0x1f02156c587034e 0x9b40c286d710ea 0x1c3414742d183c2) (w 0x89447a42d78dae 0x161c33e82d10c92 0xab435d86170d5e 0xab60d681a70d6e)))) (q (q (q (w 0x6c201ec03d0571 0x9b43f686b703c2 0x8a432486170c62 0x11040d682ad044e) (w 0x99c23341a7834e 0x6c60f0842e835b 0xa3a156c1e1051d 0x10ba124c24903ba)) (q (w 0x106c1fd42d185c2 0xfc6010810e85c3 0xfea1fec0b90f2d 0x101610f84038302) (w 0x10b2203c6ed0f89 0x1b8a17ac2f905ea 0x48414742f98786 0xec0e781928243))) (q (q (w 0x10261488283028a 0x169c35988f30d69 0xa442c744bb8d42 0x1022148c5990b5e) (w 0x140c1b844098786 0xbe431b4371896e 0x187c2db86350c56 0x2b4111872e85f3)) (q (w 0x133e111821c896f 0x13b62d784b70c9d 0x7e2267c1e9099d 0x112120c1710482) (w 0xe242cf404580ce 0xec0c945038cf2 0xdc417282d08ac3 0x862168c2f506b2))))) (q (q (q (q (w 0xfea172c16b02d2 0x38c2834359830a 0x6ce0d381b286e3 0x932128c1a704a1) (w 0x69c395424d834e 0x16a60d387308b0f 0x205a2e4c1a70ec1 0x69c2484617834e)) (q (w 0x7460d381d08923 0x199a26bc1a709ad 0x69c0044631834e 0x3e0d3800e8013) (w 0x196a009c1a70025 0x69c1864649834e 0x71e0d381c6861b 0x1b72119c1a70465))) (q (q (w 0x35c28341a7834e 0x196e06183468ca3 0x16ba332c0090c45 0x199e2cc858f102a) (w 0x49a134c2690979 0x4c28344bd8836 0x4c00785388ce3 0x3c332467d8012)) (q (w 0x59c10246658026 0x30c084468d82d6 0x2400984ee8d33 0x1abe14281b28d4b) (w 0x374038866d0289 0x1ade02e802a80e3 0x19c6004800f0ce1 0x15ca35dc285118d)))) (q (q (q (w 0x25e04b85690132 0x1bf204cc6bb0c2d 0x6ca35dc47f04a2 0x15d235fc27f04f2) (w 0x32417c46dd8f86 0x29405b857885f3 0xdc432646e38ad2 0x1bf620f842a86e3)) (q (w 0x1a92386c3210ce1 0xa8c12c46a5801e 0x3a4077860884b3 0xedc1e086648547) (w 0x1afc3b981b28e57 0x101613184048e63 0x1632211c4230855 0x523b0c5af0126))) (q (q (w 0x202c28347c381d2 0x17123f6c0e301b2 0x160240bc58f02b6 0x15aa41fc5a50126) (w 0x30243ac58f0126 0x221e040800301c6 0x223610185c90f65 0x11b2416c4831059)) (q (w 0x113411d48c78836 0x1254462423b8366 0xbdc15888b6889b 0x125612b87e68563) (w 0x14c23f3c4150365 0x93410448c581ae 0x135429448cb815a 0xd1c3aa86d691af)))))) (q (q (q (q (q (w 0xcd619a85008eab 0x1d5a107c263041d 0x62c3b54501873e 0x10ec354418b856a) (w 0x107c0c483f6856b 0x107e20688ac8313 0x4a456c0d70c45 0x15da479c377070e)) (q (w 0x11ea47ac62d0ee2 0xe241f148f9884a 0x30c0e685c8920b 0x1a9c43e86c2920f) (w 0xdd41c286649213 0x243606188069217 0x108a487c0d70a55 0x374328442383b2))) (q (q (w 0x5140c1847a8ca3 0x231606e88c488f7 0x244606e80d70a39 0x244e07480ef0a0d) (w 0x22da373c26b0dcd 0x1b1a45bc2b3116a 0x1dca1ecc31707b2 0x9fc110477384fa)) (q (w 0x245e1e183e2922b 0x1efa2bbc41b0aed 0xc0411849198506 0x9a613282689237) (w 0x1c2235dc3890d75 0x202c3504709882a 0xf4430b491d8c8a 0x117422d82c9082a)))) (q (q (q (w 0xb262b7844504a2 0x111423a830b1041 0x23dc1f6849e923f 0x1404319449f8412) (w 0x248e316862b1243 0xe5416a835b0461 0xb1c22e849f015a 0xd6224fc4450452)) (q (w 0x208420c839b0dfe 0x11d6159844508ea 0xd1a1a2c3350689 0xa4c12c4335866a) (w 0x1bfe02983348527 0x18b430f84b90c49 0x3340c284fe924b 0x17243848616924f))) (q (q (w 0x6ca384c821050a 0x21dc108406f80de 0x2400785de90ef 0xf0447449298026) (w 0x65c35f88b091d3 0x24ae0a985a49163 0x22a357c27d0d5d 0xe24387408b8566)) (q (w 0x247648e85828e1f 0x226646785431131 0x203a467c4270f21 0x11243f3492d844e) (w 0x104c1c884588893 0x24be1e486a48fcf 0xbba498c41b0b05 0x10fc31242e385c6))))) (q (q (q (q (w 0x9ac3e885b69267 0x57c315493584c6 0x11742248460926f 0x247c467444984a2) (w 0x24e6117825a919f 0xf0c39d891b0bd9 0x24ee20581b09237 0x100441388fd0d59)) (q (w 0x6cc0f787be8d5b 0x235c14741ef8d7e 0xbdc210827491af 0x24ec37c42f78622) (w 0xf6427e836b0a4a 0x18b433783170686 0x147c39b83588687 0x106414181270c3e))) (q (q (w 0xe842f688610b6e 0x18b433783430736 0xd0e18b863708a2 0x249419a820b05f1) (w 0x16da17cc62d00a6 0x6143b580d11236 0x108643e8745126a 0x1144316866f05f2)) (q (w 0x18ac31b847d088a 0x10fc30186330686 0xd0c31942f99266 0x23f60a485b68687) (w 0x15cc04b86bb11fe 0x3ec21046bb8bae 0x18ac316866f0d76 0x111423e82f90686)))) (q (q (q (w 0x24cc21f86030c6e 0xd0e1eb892285f3 0x1caa210c3890891 0x120c1f483e7070a) (w 0xb0c27288f48893 0xcd406580c504b2 0x18b4310862f00a6 0x1c6c09342598cde)) (q (w 0x112430f830f06b2 0x138409344e59016 0x25c1c483e5061e 0x16dc272857304b2) (w 0x1d5c1cd83ad074e 0x120c3b8862d0cde 0xbe417b83430c56 0x10fc319860303c2))) (q (q (w 0x107447840979266 0xbe61b1811c84b3 0x137a1a1c1c911d5 0x7a44274363815e) (w 0x137e06f88c4883b 0x8ea04dc0890135 0x2c038423b849a 0x107e1ff841e80e3)) (q (w 0x9620c5c0d30315 0x1a3424842598802 0x1386346888c8803 0xb42158c3110561) (w 0x95c29a42d1904e 0x80c21b833889cb 0x1aee12b80bb071e 0x21f2038c2d500e1))))))) (q (q (q (q (q (q (w 0x57c2c648278452 0x2084369820e909f 0x15c2107c39b0942 0x14c2c8482182be) (w 0x164410783448b23 0x83e23e8053019a 0x30435f80810435 0x1dd43c1820302f2)) (q (w 0x198a060c1e9044a 0x10840604345844a 0x3240e685cf0b92 0x1aac19a84830186) (w 0x18042c6815f00a6 0x5e40f7488d844a 0xf642e485e50eea 0x1aac3a0836f039a))) (q (q (w 0x2234405841d09da 0x180430e86830d86 0x82c11283450d6a 0x7be04b83410662) (w 0x16ba276c15f0d55 0x1ebc082488d82a6 0x16ba3d7c229015a 0x11c3d788c582b6)) (q (w 0xacc0c286ab092e 0x1a0c25c858d0d86 0x12e42c6822910f6 0x1ad430e864f0d06) (w 0x1ebe0af86a08973 0x21dc1cd84190bd9 0x21de0c280cd124e 0xe6c339c7090ce5)))) (q (q (q (w 0x1ebe43b87ae91d7 0x1cf443bc1530b3d 0x1ebe31e84450f5e 0xa1433085c9058d) (w 0x15ea478c3d10792 0x1c242da47af8f5e 0x1ebc30548f58736 0x1ebe04b81ef0972)) (q (w 0x1ebc47fc2290cc5 0x1ebe04b81ef0972 0x190c491c3c30e11 0xcd406485b902be) (w 0x24962ed847d00a6 0x127c12788eb07b1 0x21f4321886f0c96 0x176c49285750e8a))) (q (q (w 0x11140fa83310c8a 0x83e107824f88fa 0x95c2edc15b0b4d 0x8a443e86a1093e) (w 0x21be23e83310b06 0x15bc2b588f10e11 0x56c2c948eb88fa 0x172c1cd83d891e3)) (q (w 0x17240e982850eb6 0x1722478c25711e2 0xdbc2c9858f050a 0x23ac24f825711e2) (w 0x11d4131876b01a2 0xacc23e833107ae 0x223a23ac86f030a 0x248c2b5476b84d6))))) (q (q (q (q (w 0xd62447c56f0b02 0x1e4427e84190a26 0x17241cd82850d8e 0x17bc2e2849f0e12) (w 0x1dac447822910fa 0x21bc0c282b308ea 0x11f4198824f041e 0x1cf42ca420f8972)) (q (w 0x11140af861102a6 0xf640a888f4849f 0x127c12b859506de 0x8a443e86110c32) (w 0x184c2e9824f0ae2 0x12e423e87af041e 0x7be04b833103de 0x12dc107c15b0b3d))) (q (q (w 0x1e2a127c15f0af6 0x1c8c45e82a30d7e 0x171449585ef044a 0xf661f6846086df) (w 0x11d612b83890eea 0x19e21fbc71b07ed 0x25c112824f10f6 0xbac18f8928849f)) (q (w 0x1bcc2ab839b07ca 0x95c259846102ba 0x120c136859f0a06 0x54c06681d50cf2) (w 0xe7c23642eb8c7a 0x23942bd449f8836 0x25c0f7824f05d6 0x19ec0c2849e85d7)))) (q (q (q (w 0x19fc17584830cf2 0x7bc127863d04da 0x17243bc86be849f 0x127e0af861085d7) (w 0x182a25cc1530b29 0x57c321424f849e 0x140c0af836e8a07 0x241c060436f8292)) (q (w 0x1ac42fc85cb066a 0x169a281c22501f6 0x12d43e0471b82a6 0x874161818109ce) (w 0x30c06280cb0526 0xacc3ab8335074e 0x78415886ad0e36 0x8940f484750a06))) (q (q (w 0x120c0a480530662 0x54c2cc436f86de 0xb0c47d84dc89cf 0xe9c06280cb0526) (w 0xacc3ab83350836 0x191c32582b10c8a 0x1642062c05306de 0x31413680cd0daa)) (q (w 0x1a9c0ad85aa818b 0xac628085888197 0x176a19ac5810b06 0xbaa1b7c0cb0a02) (w 0xeb42e287bf1146 0xdbc48e85ef0eae 0x7a419a84b70196 0x32e06281f50e8a)))))) (q (q (q (q (q (w 0xbae1cf87570c89 0x32c19ac64b0c86 0x30c0c087d28197 0x172435f81cd0432) (w 0x21ec065425584aa 0x32e06281f50e8a 0xc5c0f089310a6d 0x9b42c08589073e)) (q (w 0x10ac171842c86df 0x48c19984f70a4a 0x1342091c28f048e 0x48e091824790b2) (w 0xb8e353808b0d61 0x4140be80550a71 0x176c056849509ca 0x7540b080c30abe))) (q (q (w 0xb4419944e58116 0xa4c382851f0246 0xe9c067850f0e6e 0x150420d87d307f6) (w 0x48e0c282b30316 0xbdc35684e50d42 0xdbc11482e303c2 0x9b4062808908a2)) (q (w 0xbdc091418b8196 0x16142c4858303c2 0x120c472826d0112 0x1144065818b07ae) (w 0x1d5c30c40c5818a 0x95430c40cb873e 0x5242da84750182 0x1844241880b0ae2)))) (q (q (q (w 0x8940f486130196 0x3142e983310c0a 0x48e18f86a48183 0x32e06280cb0c25) (w 0x9b406687550c31 0x30606286130182 0x1844060850d0ae1 0x7bc12780c50196)) (q (w 0x54c2cb40c1812e 0x32e21f862c818b 0x62e35f87f70e61 0x8340f7c85707f1) (w 0x57c2b4424f830a 0x1cbc41f825582b6 0x65a149c08f044a 0x160a168c211098e))) (q (q (w 0x15c42c685750116 0xb8e149815f0af6 0x190c35383f30d41 0x160433c86110d56) (w 0x30404b829305c6 0x12540b782d08527 0x54440b42d18452 0x23c20080df096e)) (q (w 0x107430442e3844e 0x100406c80e305c6 0x89c060808f012e 0x61424b42e38526) (w 0x1ad402582b306df 0x7d407d811f0136 0x1874462864f01a6 0xb440c286b48137))))) (q (q (q (q (w 0x78404d88c50c9e 0x26e30e86830d86 0x19ea168c3350c79 0xcd6136867f1132) (w 0xe7c11482d109ca 0x18643ab861285a3 0xe7c16883f38c16 0x614234409b8136)) (q (w 0x8a424a816f0d42 0xb4635381e104da 0xb86159818505c1 0x48426887370d42) (w 0x1a9c0f082d10b4a 0x1844355864304da 0x25c171809b0cf2 0x164a04dc0c10526))) (q (q (w 0x1c22149c56f0126 0x19840a8856b07a2 0x12cc3f3815f0ade 0x25c12a847d088a) (w 0x11f433942d18136 0x25c47f82d085c7 0xa1447c42d18136 0x7ac28c446987a2)) (q (w 0xe6c25882e3032e 0x61410984ff0996 0x1c9c48f82630d42 0x33412b84b30fce) (w 0x11140478581107e 0x784321847d0bde 0x25c1a288ff0d4e 0x26c16886110182)))) (q (q (q (w 0x7ae112887a8137 0x1652168c7810af5 0x20f223ac5710126 0x120c1c4825707b2) (w 0xf640f586dc87b3 0xacc22641eb811e 0xc7c1f2444d830a 0x12de0c287f28967)) (q (w 0x24c06682d10b4e 0xb842c144e584da 0x78409084d10e6e 0x13942b4857b0b12) (w 0xf643b0847504da 0x26c060808f03d6 0x196c0844121812e 0x26c286812083d7))) (q (q (w 0x24c2c14121812e 0x9ac06884b70976 0x1b74168892310ea 0xf5c228829308ea) (w 0x120c222873d08c6 0x25c0908345104e 0xa1a049c09b0182 0x25e41c88cf045e)) (q (w 0x1d2204dc26d1131 0xf8a060c18503de 0x22b2090c375076e 0xcac3cc41ef81ba) (w 0xde41c586a48527 0x29c195872885a3 0xd16012833e85c3 0xf66222865f0dd1)))))))) (q (q (q (q (q (q (q (w 0x5a60b581690439 0x45409b81a700ed 0xf040368144826f 0x12ee0e581b2896f) (w 0x13961c083890b41 0x188a09bc05d026d 0x66433244f7814e 0x4c14b44ff8bd2)) (q (w 0xaac15382db001e 0x20c0b880908a07 0x3343c940838416 0x14361e885ec8123) (w 0x1992287c1490b89 0x52c2db45198716 0x8c01080768297 0x121c24e809c8047))) (q (q (w 0x7942a6409d8112 0x19c03b449d83c2 0x16160ab854e80cf 0x130e0ce84c303f1) (w 0x4340848047011e 0x164e19483368b23 0x28c295464786f2 0x344066856a8cb7)) (q (w 0x9f414181f28cbf 0xa6c05f833c84fb 0xb6c0098009001e 0x71a339c4130a06) (w 0x462142c445050a 0xe2c41b46d58566 0x1ba604080be8dbb 0x1b1a384c4330de1)))) (q (q (q (w 0xe041b3471b8736 0x111c408864686cf 0x11741f58708888f 0x1bc2323c3811172) (w 0xe0428186730e9a 0x3c16d829a8ce7 0xb841fe84330fce 0xe0428186730de2)) (q (w 0xff61df83e685b7 0x19ce2d381550b05 0x79a384c15b0b29 0xe3c38441e7837e) (w 0xcf605a833c8e47 0x2d411180df0921 0x1cbe02a81048e53 0x177a243c48709b1))) (q (q (w 0x2cc32d44d980ae 0x1cc6159877c8cb7 0xda239ec41b11f5 0x54c2d543698652) (w 0x1d5605e85788e9b 0x187236dc3290db5 0x9b430247618eae 0x11c087476b8c3a)) (q (w 0x42402b890e8eeb 0x196e44b865b021e 0x87a3bcc3bb069d 0x2f43fe477d91da) (w 0x1e1c1f6885e8f03 0xc9c1a741d183a2 0x98c1cd846a87db 0x1f5a235c21f0e72))))) (q (q (q (q (w 0x5442e6479383c2 0x17323d7c43d0f33 0x51c2d647bf828e 0x1f5e21e861a8fa7) (w 0xf8a3f9c47f10d9 0x5b421c47f786ea 0x5242a4416d82d6 0x10c110481182ba)) (q (w 0x189c0498628902f 0x1e24026860a9073 0x212c0498294809b 0x1e2621f8622852b) (w 0x20f617e800f0571 0x1fda2cec3b90b39 0xdec1b4483f8766 0x155c06b84d886d3))) (q (q (w 0x43c084889d0b7e 0x140c1bf833689b3 0x1c641c1811a90af 0x10dc11b411b87c6) (w 0xa6414d834e8e33 0x1904049863e90b3 0x12fc28d841090df 0x92c38982028823)) (q (w 0x13ca25fc1f5047a 0x135c28dc0d9083a 0x89c36787850bce 0x146c24844d783d2) (w 0x89c2f386cf09ae 0xfc10e449183d2 0x12440568165110e 0x1da4248c1e9044e)))) (q (q (q (w 0x1d7434244d78d22 0x1d76122828e8a37 0x1042254c4a90ce9 0x49c2158171062a) (w 0x101c255851f032e 0x99c137821f0302 0x78434584a904c6 0xe6c1cf851a862b)) (q (w 0x1a1c34987ef062a 0x179c348880b0cc6 0x1a242488627044e 0x1c8218ac60d0d1e) (w 0x10f418a44a9913e 0x170218ac4910c4e 0xc5618a80df02a2 0x135a248c1e105ad))) (q (q (w 0xc5618a86871016 0x135e1e583c50cc9 0x17f228dc43d0c45 0x68c1004769887a) (w 0x68e0d7816702d6 0x80633185fd0a36 0x132613684c91185 0x3400380110401)) (q (w 0x1fbe43c83548403 0x21d61e780e10bda 0x11f443a8287119d 0x80411381af0352) (w 0xab42fc4287801a 0x9ac3d586d309a2 0x1fbc2394875848a 0x1bbc37583cf0866)))))) (q (q (q (q (q (w 0xd0422088750b66 0x14c4114862309de 0x440068007044e 0x17cc0c282870bfa) (w 0x80411384ef0a62 0x80600680070022 0x4429882270e7d 0x14c4073800d000e)) (q (w 0xa1e00680070022 0x14940cd82bb07f5 0x230c26584b10a26 0x78429c841b030a) (w 0xa1c300826d0bf2 0x44006800709de 0x1c00885df0402 0x137c1444201801a))) (q (q (w 0x14c411382e502d2 0x6a400680070022 0x24c0b24287835e 0x5ac11482050346) (w 0x8042f58167001a 0x13bc42688c282cb 0x34231828704da 0x68e2fc8011000e)) (q (w 0x1d742fe871b0bd9 0x177c15983fb0832 0x1b4c28984f509a2 0x17ac46184cb099a) (w 0x188c0d1851d0402 0x440f0818502ca 0x8062fc800d000e 0x1da4143c47d119d)))) (q (q (q (w 0x14740d4820104c6 0x15bc0b286230346 0x174c00680070022 0x1da411386628403) (w 0x68c28e82010a62 0x1c00681650c46 0x5962f9856f0022 0xf820d1c4e90761)) (q (w 0x22441a942018642 0xa2619380e71012 0x59215dc2fd0571 0x219c10342e582be) (w 0xb5422742078bae 0xc9c0d784a302da 0x9b41438600899b 0xcfa0d4c1a904c6))) (q (q (w 0xecc22744e98706 0xc9c0b681af099a 0x6be17483e282db 0x17f2266c44b0461) (w 0x81a27ac5e70876 0x5ac11e82450496 0x16f20b3c167001a 0x441c189170292)) (q (w 0x13d40b2800d000e 0x5ae17285ef0902 0x5ac00ac1530029 0x34003801102ca) (w 0xe9c20f879282d7 0x99c13782f7040f 0x106c16b82b30eae 0x5ac0b686010bd6))))) (q (q (q (q (w 0x13bc0f084f502ce 0x17bc2ee85fd0bbe 0x1c008853905ca 0x17a416d4167801a) (w 0xe042418225088e 0xd9c0fe864682d7 0x5ac115416d8906 0x21ec0b280fb02da)) (q (w 0x5ae17285ef02ce 0x1c0b587890bcd 0x9820b5c00d0022 0x180436b840b0836) (w 0x95c1c4870f08c2 0x214c29881a90a72 0x5ac27781e10906 0x4417285ef02ce))) (q (q (w 0x59400a800d000e 0x1e00680070022 0x2102008c37307c5 0x3cc0c540158706) (w 0x5ae070873482cf 0x13ca0b6c00710b1 0x21542a141a98876 0x30c07385310e16)) (q (w 0x16f40a4866106a6 0xe6c1dd83bd0a3a 0xb4c14c82d902da 0x5b6003829b059a) (w 0x1c14d829906a5 0x57c0a886610dde 0xb4c16c816d0e4e 0x5b61a08007059a)))) (q (q (q (w 0x141a0d4c1a90a0d 0x1c2784261887a 0x986378826085cb 0x22ba0d4c2950351) (w 0x10e411a844f0356 0x8940f4885310fa 0x13bc14e844d0a62 0x1fc42bc86f10a72)) (q (w 0x212c17282970536 0xb6416682d302da 0x57c3934235800e 0xa5c3f88579046a) (w 0xb6416682d30536 0xb4c0b681a9000e 0x6a600382d9059a 0xa5c13042358f12))) (q (q (w 0x6a431180070536 0x14e211ac23509e6 0x5b4425851d0a02 0xb3416982350e4e) (w 0x986172800705b2 0x15e2172c1a90a35 0x6ac0f988d502be 0x8c41e9827d050e)) (q (w 0x141c222847d0872 0x8d4393826105ca 0x5b414d829d0352 0x1c16c82cd05a6) (w 0x1c61e080708353 0x21220f9c3b91091 0x2cc19d42358766 0x284058852e84c3))))))) (q (q (q (q (q (q (w 0x364071852e84fb 0x15c02a852e853b 0xb96240891685b3 0x8241e9c3ef0675) (w 0xc7c19088368873 0xcfc1f586e4889f 0xcac44e851c89e3 0x24442f286d089e7)) (q (w 0xfbc3f844f58186 0x1c7c114817d09e6 0x16ba279c6370d26 0x146e0a983ef09d2) (w 0x16340ff815f0d56 0x1476226868283ff 0x2342298c4f3109d 0x4bc08a8503089e))) (q (q (w 0x159c1c180bb067e 0x5240ae85af0b9e 0x7fc29886ab02a6 0x1a4c31b84f30b1a) (w 0x9140f084c2825f 0x22e40ffc6c50d86 0x113c24181fe889f 0x940bf81c50382)) (q (w 0x18740fa816f011e 0x1a0c30e80530a36 0x962c684ed0b1a 0x1d20ffc0290689) (w 0x1dfa1a2c07d0606 0x7c087444f887a 0x13d43a044c38166 0x125c22744ed8d3e)))) (q (q (q (w 0x16ec1e9444f830a 0x42c023844f0c9e 0x180434182b309da 0x1a7c30e84c30d6a) (w 0x12141ad86dc889f 0x1e541f78305066e 0x13ce2e8832706a6 0x7842d782430b21)) (q (w 0x113c36184ed015e 0x13cc35a816f0d06 0x110c1eb861d0986 0xb415980d4889f) (w 0xb60fc807f07f2 0x90c362881d0b5d 0x10cc1e9407f848a 0x23c21e86c508b6))) (q (q (w 0x70403f816f03f2 0x1fe0fa817f038a 0x1b0c06ac1e1032d 0x61403f84c50962) (w 0x1fe30e816f0d6a 0x18740c2802d0d05 0xe3c0578132805b 0x123401682430b5e)) (q (w 0x83410887ab04d2 0x12ac39686d30e6e 0x12140f08197095a 0x61407d86bd0d86) (w 0x18e2016c3d70c3a 0xb435a41c5878e 0x6d40e081c300fe 0x193c0fa816f02fe))))) (q (q (q (q (w 0x1ad2016c44f044e 0x1a0c08380c30daa 0x1a7c113864f0c3a 0xa4059833b064e) (w 0xa6227802d003e 0x120c1c081ff00fd 0xb63dd80290d56 0x78426187410b21)) (q (w 0x89c36282450d86 0x18740b7864f1016 0x1d72014c0290d56 0xb4014407f83c2) (w 0x96349812f004a 0xf9c1b9837f1079 0xc2c1aa402987c6 0x214095402d860e))) (q (q (w 0xd7408e40858102 0x5fe16f82a4825f 0x140a0e0c3b30c71 0x2bc2d741c3878e) (w 0x8461bd833883f3 0x13a2152c2ab0d6d 0x89c08442df815e 0xd761c183e08617)) (q (w 0x1aa21fcc3bd1051 0x1b12227c66310fa 0x123622786ab10f6 0x15da1f8c3f10675) (w 0x1592256c53d0a22 0x16b4086805502ae 0x28c28387ed015e 0x1aca274c87b0166)))) (q (q (q (w 0x134436984ed9186 0x13d60ab85ac89e7 0x13d42b288970f7d 0x2cc05785070b5a) (w 0x1b0227ac87b0146 0x13cc147451b90f6 0x8440d44f383c2 0xb7c44e810f0672)) (q (w 0x155427945318706 0x9b4298851b0c36 0x17f41eb848d09ea 0x203c3df448d90f6) (w 0x193427485310b5a 0x123643d85fd091a 0xa5c04383d30ef5 0x21e3f88109113a))) (q (q (w 0x21c195889d0535 0x130c44083f0810f 0x18d438e8087810e 0x21ec2fe8331091a) (w 0x85443c8478852f 0x10cc3a888010ef2 0xfc643e83bb0902 0xa0410a802d084d)) (q (w 0x21f41f8847708e6 0xe5a1f8c3bb0902 0x15ca213c2cb05aa 0xba4332448d82be) (w 0x1b7a17fc35b05fe 0x9b416b44c3854e 0x199418f858489d3 0x1cec1f1837f06e6)))))) (q (q (q (q (q (w 0x78427486370786 0x206422086330c5a 0x13fa279c7070b2e 0x120c1c084490242) (w 0x130c39583e28893 0x1d1427980af0706 0x130e224863501f6 0x21cc11f84a702ed)) (q (w 0x65c22a80170372 0x126425a85330336 0x7840d885290a42 0x62424541b9830a) (w 0x65c00b8177094a 0x147c25a87370336 0x6260c281e10a52 0x1156190831f0cc9))) (q (q (w 0x12ac369828b1185 0x11542a780510336 0x49c12c83570c4a 0x18bc310823f0312) (w 0x626187818503c2 0x98c2db841911dd 0x14a4147814d024e 0x66c25884b509a6)) (q (w 0x1f8212cc1e100a2 0x9642a78455076a 0x62427486370c4a 0xc3c0dc840d081e) (w 0x18b40c281e10c5e 0xefc46386368313 0xe6c370866504d6 0xfa41f3838706ee)))) (q (q (q (w 0x187c31681850312 0x1bf4245418991aa 0x5dc0c484a508a6 0x92400b823f1032) (w 0x13440cd8197051e 0x132c36984b10a4a 0x235430f81850c5e 0x18cc30181e10c5a)) (q (w 0x21e415b8230802f 0xd441aa84330db2 0x84c31480c30776 0x61413580170f1e) (w 0x18b446a861f0c06 0x5de16a84cc802f 0xdac17481890732 0xf0c261873b07c6))) (q (q (w 0x180c43e80170b6e 0x62200bc4510c66 0x20641cd83e306d6 0x18dc13684e9118e) (w 0x180c0c281e1002e 0x18cc31688d50c3e 0x16dc0a38712802f 0x20e4049844906ce)) (q (w 0x62600b86350c52 0x1f241f382bb06a9 0x8f427441b98772 0x199420984610df2) (w 0x229211fc6351216 0x9ac2a7821300a2 0x30c07085b70b3a 0x62441f823f0372))))) (q (q (q (q (w 0x189400b863503c2 0x187c30181850c66 0x180a00bc62d11aa 0x1b5c2a1849904be) (w 0x120431b863304da 0x12b436b4189802e 0x87c06f85b68373 0x6040dc826304e2)) (q (w 0x9bc133841e8373 0x10ac36b84650622 0x144c28f853f024e 0x19bc0dc83fb0e6e) (w 0x784312841b0c42 0x4343c6816c8373 0x18a407382bf0fca 0x187c3a286030372))) (q (q (w 0x18dc31980fb0312 0x5c24186350902 0x36c31140178c5a 0x1464142418981ca) (w 0x17b43c883c907a2 0x12a40a884190b6e 0x1894337818503c2 0x5c221862b0e0e)) (q (w 0x18d423e862d0bae 0x189422686028373 0x6e60dc85730c5a 0x15cc11583f1126d) (w 0x9260a885b6847f 0x5c47082598c56 0x18d423e8443047e 0x18a40dc8632847f)))) (q (q (q (w 0x1e6c31541b9847e 0x8fe2b98381071e 0xed41e4814b0c55 0x16a4430891f0cca) (w 0x8fc37c83d90826 0x6e430f88d50ae6 0x18d423e84630bae 0xf2c21285ec8297)) (q (w 0x1f9c128837d0cca 0x1be442f815b0b2e 0x11f422284630bae 0x6e631a814b1072) (w 0x17b40e986170491 0x104c20a84d710c2 0x52c41c847d0bae 0x8aa0dcc1b90c6a))) (q (q (w 0x18ac00b887b07e2 0x18d40a588390372 0x52c49086368297 0x14da0dcc62d0c4a) (w 0xc5c093423f83c2 0x1ce2142c6330ee2 0xd640c0861f0e8a 0xe6c1aa82af07f6)) (q (w 0x226c2db80e10f8a 0x147c07d87370dda 0x18cc3b88285091a 0x52c31b81b90c52) (w 0x6e631286030c5a 0x153c027c1e5009d 0xe6c3fb83df08aa 0x20e41c086330eae)))))))))) (w 0x18940a586370c52 0x5c2b986350906 0xa5c1b90c56 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(3,1335409),(4,119860593524869),(7,119860593524871),(8,1153045214564933845),(9,119860593524883),(10,1013428127954018461),(11,123707138973748),(13,936845489248256133),(17,936857034120347781),(18,139649050722388),(20,1153045214564884679),(22,131406069620886),(23,1148557007630229663),(30,13826056335),(31,101166278189191),(34,59847953106111429574983815),(38,83572547592201),(39,38387564200843729929707537),(51,7674561686727914750087),(55,6862963503626974257287),(56,8301967165713808564359),(63,11806479219254102499369),(65,421967749017621098016838501415330152333316),(66,846763051743076492),(67,7859141737248380362900),(68,548888),(69,38387195238940657974698025),(70,968373436358566035),(72,819741999438700567),(73,16979255381),(75,633902378470018915052484280476),(76,77380661294707545201696918),(77,4685981958111276490793),(78,25388475337673277540712452),(96,572013782222954537),(98,98966515908633),(99,7895918079571503816727),(101,12080431189),(106,1333127614860410916),(123,963857191877664901),(124,963870386419851397),(140,3800421130838347161622),(141,77379554490085664563093650),(144,1153060607929049247),(145,8302016732800721494056),(147,1657386792661942313),(151,995397782834733202),(154,122060220833927),(155,557121078272726585324201902213),(165,963869284626128948),(177,104465887043719),(178,1335320),(179,549710363957796167558068674705),(180,101167352012950),(181,1013428126947205273),(182,968354193227153521),(186,7859020122464376094760),(187,140754602934491),(191,1459212464192790532),(193,1958031),(196,7932910683750807928884),(197,549700692145365843257385468049),(198,262460819745340580137078677510),(200,12215238823),(201,11678310534),(202,1148536116775346326),(204,1153060607123661005),(207,1769972931565568044),(209,2150173131189928875084353894891550),(211,1013429776952729733),(212,80273342496881),(214,210015244632123),(215,1153045214564851917),(216,1657386792527724585),(217,102266259734690),(220,98964368793652),(222,11879694501),(224,123709756727446),(225,8228216247906159075487),(226,120410952949910),(227,77380587633858430155210914),(230,828762948898250902),(232,77380661434325732129415330),(234,572010484828921878),(243,12685025454),(245,103369946668002033313439817),(247,6641544022998964535348),(249,1013428127752904839),(252,9371905340287721914396),(255,120960574595205),(256,1013431976714674321),(259,11602063196714858899717746501376146798093822967849),(263,10469777480),(264,986405430476644500),(280,1153061709118423246),(281,77380661434355418943291554),(282,1013430327111729287),(283,117112082899092),(284,1139527817807241369),(285,77075699505508196780597405),(287,38387564232372776082063401),(288,1387137825308483604),(291,176480139984958),(292,98966650495028),(294,851279847053607069),(295,463909248687333417),(296,1139514621251829917),(298,10470228065),(300,123157383200820),(302,138551150149788),(303,1396185710385881129),(304,959382182505422981),(308,1819512527802261548),(313,172884213875445638383925584918761343156265),(314,1855545176266244144),(315,11437553330685045162015),(318,7896021699202881994838),(323,140204712640686),(324,968391030155190406),(328,440756830163169145189180882972),(329,64381867651527906635710611),(330,9335034403677772824780),(331,1013427026496004220),(332,896305396087570564),(333,950348591616016516),(334,7896030706402270937174),(337,8264965591174996852832),(338,64381351133681695375556741),(342,1441214007326769193),(344,45943867082274724637122584),(346,138553498271829),(348,13826056326),(349,14027382918),(351,14429634707),(352,572019281995890755),(355,140204712763580),(356,633902378469951348412146450456),(358,923326993851793540),(360,1139532216055480360),(361,932334193106534532),(363,4685981958109129048112),(364,7895895594564756512854),(365,633901772974222061043531022488),(367,1013427027301343385),(368,139102516387987),(369,77078356052835290993565858),(370,140202833838239),(373,55010810774420439721123894),(375,37480722203628425615786028),(378,1657386791655301168),(379,4685981949314176983088),(380,1004404982089474194),(381,8265136760400524206236),(383,1004424226965717044),(389,100615582826644),(390,9408979009256157520034),(394,116560514719828),(398,79172421296209),(410,572008834554847273),(414,8117526774614708363417),(417,11879637129),(418,932341889620869256),(419,1540287703248609302),(420,4685936918815998140441),(421,76170591758968490734878868),(422,7933050320630238863494),(430,1013431976244936861),(433,707149264137011284),(434,210015244632119),(435,1153060607929000084),(436,1148538315798208669),(439,279805582297348170387500113928),(440,76167972019532010070442038),(469,1153060607123431581),(489,117112082571412),(492,1153061709319733421),(502,122060220833990),(505,69825297309736),(507,202867278143526),(508,8302003220349552083078),(510,1153061707440586959),(512,9371774752393350267028),(513,1612380483202375750),(514,886420685468218481171663208511),(515,1860056472676524126),(516,9408852888125290307734),(520,37480722275684918933962796),(526,100617461899397),(527,309519165997544756919495245870),(528,9445872500151751557277),(529,1657394489444892719),(531,1135030266232430748),(536,138004548583588),(540,7859258834688459317396),(547,1153060607593504981),(550,3800421132487614603289),(551,140200081588320),(554,8302016732799110881332),(564,1148555357825917087),(565,945851176566060885467527635054),(566,4685968447312394436646),(567,1139528917520195737),(570,702645110458089493),(573,9408965499557256618134),(579,1463706163987136516),(580,138550545711189),(583,7748447747163028619411),(584,4685981958109129048105),(585,1396172513025007638),(586,9334881263145278742681),(587,34155733401264832295256072),(588,3547447),(589,227052842434582),(590,9664602161),(591,15032713241),(593,122060220833998),(596,279807698139001512914401493030),(599,3449129),(600,3481897),(601,9445746397716005118097),(602,3547433),(603,8301967182756440096913),(604,10469310489),(605,860289795288826018),(606,13577375657532225880105),(607,55617266225352479594938429),(611,2548009),(612,572017632728244265),(615,824258248752439446),(618,3547457),(620,6789090951236795219984),(621,3252549),(623,716156463525953590),(624,57732997103667068974366868),(625,3481929),(626,1139534415614607388),(627,100066027552793),(628,4685981958108994789424),(629,14610298737421724516418),(630,11438116300979901489193),(631,80273342496808),(632,1153060607593455764),(635,64381941429492603098791988),(636,6494042135699504857224),(637,138550679355445),(640,4685981958111478079561),(641,119861063303365),(643,1134987379439861884),(644,1013428127752511638),(645,896317493198864519),(646,1148557009173995679),(647,123155906297881),(648,3449191),(649,3481959),(650,999917328870785158),(651,1657386792661884945),(654,76771438588954121467142169),(658,3481969),(659,1153045214095081631),(661,80273342496880),(662,1139534415078768788),(663,963850593599782998),(664,68009936495049693761577108),(666,846777897163399315),(672,38387564200847579160322110),(677,657604719426961424),(681,990910129817165977),(688,11678310543),(694,12618036865012607426579),(699,13208440776058034905161),(700,684627416702812184),(707,105015844151461),(713,120960977641668),(717,122060489285767),(718,1153045214095073425),(724,1148522920622260386),(728,1720497661725778023),(734,711649014467035166),(740,1139514621721690274),(746,1396163716931960851),(748,828761847507329157),(749,10469818465),(751,80273342496840),(752,968375087102369939),(756,140752589652175),(758,140204713033950),(760,7464233777429770583498205906436162),(762,1661884893657489481),(763,279256165937184790),(765,122060220457095),(767,122060220211335),(772,1008886589873487968),(785,810728206269186100),(792,77075810226508334890238102),(796,122060489285782),(797,10604380257),(803,1153060607929000124),(804,1148541615004549255),(808,9297875169613139968124),(809,170430141227039),(811,572008833883758614),(812,10604445793),(813,7859141725153148412016),(815,711652309847171095),(817,17114833080),(818,981897982156111924),(819,54709649410832983379918876),(820,140202431144134),(821,959350843269759016),(822,549711270947250233615007760526),(823,98961885552692),(824,1135026966690889852),(825,85772108349537),(830,119860593524838),(838,101167217795220),(844,101165338624023),(850,119860593524776),(854,508965587604021296),(855,1148522919883980959),(861,1139527816062607517),(863,860288145685758111),(867,1540287703718486089),(868,855785096552554646),(869,1148536116574019782),(870,3383639),(871,6789226075723727536263),(872,31133308234815862091358230),(873,3383607),(874,3800421132487614603286),(875,1720444884228038718),(876,1153061708313116883),(877,544758000370699454127319171212),(880,8302039248048467902494),(881,6678405983748827086872),(883,51682885427231),(884,6641530511650326749316),(885,1148536116573626521),(886,3383679),(887,689133764974657566),(889,572008835561537558),(890,69824827285535),(891,140204713017564),(893,990909030104211609),(895,31133049917330841174982676),(896,4685896380920115945497),(897,9408668240540568117398),(898,3416405),(899,101715093651496),(900,10469777448),(902,76170628652454438862200956),(904,2629943),(905,689132662241525788),(906,262470492037476332793191841836),(907,689132662241525800),(908,117111747141780),(912,13577312605487772540976),(913,1139532216054587432),(914,120960709206164),(916,76774648682762601346883737),(919,6789090952341408063623),(920,99135717629532080812924953),(921,1153060607929073877),(923,3383655),(924,8191322743814277611670),(925,1153061707440586911),(926,15237582624166085582921),(929,954864831465685016),(930,101708449873944),(931,138548666081304),(932,170432825581606),(933,85772108308504),(934,10469900313),(935,122060220588179),(936,138003609215111),(937,3449175),(938,64381978300462753186365464),(939,4685981958111276752969),(940,3449161),(941,1153061709319880926),(943,1153060608667254963),(944,76770958973612055457243176),(945,100617461989524),(946,824258249356419222),(947,116558433525784),(949,139650191056936),(950,1148557009039925468),(951,24181209932205710035435528),(952,98964570234932),(953,9408839379524156366998),(954,101165338624009),(955,99136086609449551411879961),(956,1148541614467727558),(957,7859141737249454194841),(958,7600954879160136163478),(959,141295700902000),(960,959367887847833733),(961,103366375415941),(962,828761849185280148),(963,103366375415972),(965,104465887043734),(966,7932928714642126086279),(967,1396163716931960863),(968,1153061709319880894),(969,4169459615997910106153),(970,122060220833942),(971,120960574455941),(972,138549069316193),(974,98966516277300),(975,138552693194805),(976,7674552683927042113669),(977,7010591510958326554777),(978,139652204838965),(979,117661971955765),(980,138548935098465),(981,170427993604127),(982,116560447381558),(983,138549069094965),(984,116560313163828),(985,76169374120719644240347284),(986,1720444883154165815),(987,123159530176565),(988,138553498271797),(990,118211795779732),(991,138549069316125),(992,10920801280799883444249),(993,55314223014629288371585052),(994,1720444884228038750),(995,4685981961959567392816),(996,999917328669024391),(997,139650795970718),(998,139650795937950),(999,123709756727494),(1000,9445881521098324426911),(1001,138548935098399),(1002,5192920848324896149781944565596316),(1003,16911867944),(1004,118211594543254),(1005,7785354762053053759622),(1006,1139534415213011077),(1007,828761849185116293),(1009,1153045214363574429),(1010,101165338640517),(1011,1153060609606656157),(1012,7859159753297432559769),(1013,846777897163235461),(1014,8301859076023881072764),(1017,1148557008301703374),(1018,819742001116930071),(1020,792725353370058887),(1021,1135011021691650204),(1022,828761849185075333),(1023,314470925933311835585707646984),(1025,13577375657532561612848),(1026,9664077865),(1027,69824827088918),(1029,139103321907353),(1030,959382179284066437),(1031,828762947421675668),(1032,10604380185),(1033,1135007172124975158),(1034,1148518522441425049),(1035,7342659925882862485639),(1039,846777897163571333),(1040,10201341992),(1041,1657456062096048176),(1042,572019281995685929),(1043,140202833518745),(1045,3023129),(1046,1139548159779242141),(1047,990909030104211613),(1048,1139527817807437981),(1049,1612345296145539113),(1050,1400681610680434729),(1053,9298163434072474353694),(1054,119860794851527),(1055,1153060607929049303),(1057,7268863942938726662278),(1058,7932955736241568268447),(1059,1396146123605008409),(1061,981902380337037398),(1063,139648178307169),(1064,108207052178234428816678950),(1065,17181368501),(1067,8302016735000147902669),(1069,1004420922859913246),(1070,120960574455955),(1071,140204713017532),(1072,140204712902846),(1073,123159329734855),(1074,1130504673687797908),(1076,138552693473310),(1077,16040706239),(1078,1153061709319749838),(1079,1139528367697477686),(1080,572019281995685926),(1081,170431214968879),(1083,10469572633),(1084,16040648838),(1085,16980385976),(1086,17114603704),(1087,716156463525953576),(1088,950360688592978068),(1089,7933045820876821545108),(1090,1013428127752511641),(1092,999917328870596761),(1093,572008835561480217),(1094,139648446742553),(1097,968389381961465990),(1098,101165338615944),(1099,828749752879423623),(1102,101165338624135),(1104,707149264137011240),(1106,1400645875143065608),(1107,6457112614357020278920),(1108,118211795796118),(1109,959366236432547880),(1111,855785096552530094),(1112,49185168260547003370952711881441484836),(1113,120960709206212),(1114,227054990180374),(1115,3800421136337113104392),(1117,999917328669073543),(1118,828762948898234525),(1119,828761849185149061),(1120,968391031162069127),(1121,1396172513494884393),(1124,7010591510958326530182),(1125,55617266207344130883035289),(1126,828761847910047891),(1129,120960574963845),(1130,17181368473),(1131,202864056565808),(1132,1860056472676524094),(1133,1661898089072222270),(1134,314470926191638323407496921136),(1135,846776247694557317),(1136,1148536116774953113),(1137,707149264204210309),(1138,17181352089),(1139,1013431975909367965),(1140,9445746389467654250646),(1142,13826056359),(1145,1013431426018943123),(1147,846776247694598292),(1150,98966650126361),(1152,623989487689469876103349305497),(1153,101166748065945),(1154,1153060607929073821),(1156,101163526389856),(1158,83021651435551),(1161,9297983259302731743356),(1162,6752310067929776644246),(1164,1148518522240098457),(1165,9445881522749269876895),(1167,1153061709319626942),(1169,77380661434348271983411359),(1173,123155772080153),(1174,100615985504404),(1175,9408843893572164116520),(1179,123157382332441),(1180,860291444757594268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601695,get4 s2601695 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601695 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc1a782bb07cd 0xe2406241e58772 0xef42db42858ae6 0x15cc142814907c6) (w 0x18ac00b84830296 0x52e31686350372 0xf8c1f483b308a9 0x16741c386648373)) (q (w 0x153a0dcc1b906ee 0x3140dc828582ba 0x23f20dcc0170ae6 0xa2e00b8573077a) (w 0x199415b84410fb5 0x704188c35106aa 0x16dc07988e707ce 0xc3c0a985970292))) (q (q (w 0x175c04d87c70c3e 0x18b43b880170ae6 0xc421acc60303c2 0x3cc47383e706ae) (w 0x187c206830f0346 0x97c215842d05ea 0x18842eb853f0a4a 0xd040a583d70c5e)) (q (w 0x180c0f0862d0ee2 0x8820d1c5b706b2 0x51421b830911da 0x187c079835106aa) (w 0x68a12fc26304da 0x97c36b85430932 0x15cc06285b70c5a 0x5c2b98149002e)))) (q (q (q (w 0x1d4443c87788347 0x3cc3ca425f8866 0xc4608a814285eb 0x19921acc39f0e01) (w 0x166c15c436b90ae 0x4441cb43f18cd2 0x188c0f7813f022e 0xbfc039805700aa)) (q (w 0x5842a7407385d2 0x1cc12c440d8c56 0xc9c1304259881a 0x7bc09f42618556) (w 0x1b2a092c05d024a 0xdcc3d8440d8db2 0xa12207c62b0296 0x5c2b9840f08aa))) (q (q (w 0xbf4206440f8c56 0xdec3d8440d8602 0x11260708638884b 0x103c0ad84250b2d) (w 0x1b6448044538296 0x19bc13982ab0c6e 0x1c1c0f781d70c5a 0x18cc087810700ea)) (q (w 0x18bc3108073024a 0x1994181830105fe 0xe4c46a861f015e 0x103c1eb8453072e) (w 0x1ce0a5845105d2 0x922092c161081d 0x15cc092854f00e6 0xfb43144073881e))))) (q (q (q (q (w 0xf5c1c982ff00e6 0xbf40a58451081e 0x57c17484530cca 0x10943324073881e) (w 0x103c3ce82e90296 0x964220810e824b 0xe4c0af8573015e 0xba409282d5084e)) (q (w 0x103c1eb814b08a2 0x10ec0a5407380e6 0xb541d984a2824b 0x7be39e863683af) (w 0x92616782d50645 0x1b841f1848103dd 0x19bc15e84dd0292 0xc3c31281d70c52))) (q (q (w 0xa7c00b8573059e 0x189c12480730b26 0x7be1dd87f283af 0x1ce1f3807307c5) (w 0x1ef2124c0b31019 0x3fe0c480ff0042 0x1c943de835b0a05 0x1f6401b86230146)) (q (w 0xc9c3ca824906a6 0xaac3de40ff81fe 0x626130818884b3 0x56c1988713020d) (w 0x3fc0c480170c56 0x15cc0dc893681ff 0x68c319418981fe 0x52c2288189090a)))) (q (q (q (w 0xee41b5426188c6 0xc9c24282610766 0x6240a5845108c6 0x98605c84f68313) (w 0x4d43ca80810531 0x74c3ad408187da 0x74e2228477038e 0xc9c46980810e49)) (q (w 0x6e624081b884e7 0x18dc07f8573126e 0x6fc25d40ff8312 0x13407e4189845e) (w 0xabc2018844809b 0x3cc1a88355086e 0x8be0d4852a837f 0x151a003c0070bf1))) (q (q (w 0x163a14cc15d02a6 0xaf60a9829f8292 0x7a43c286310801 0x15f4049857e85ff) (w 0x1834049860e8647 0x15740a685c486d7 0x100e21e869c8727 0x1a1a207c43f0d1d)) (q (w 0x1204429442582be 0x28c05982d2884f 0xdcc1bf86a488a7 0x2a6054875488cb) (w 0x1cba245c8150e51 0x11fc0e9448d81ba 0xa76073829c8947 0x112217ac3bd05e9)))))) (q (q (q (q (q (w 0x2ec1304449878e 0x2a605a80a884c3 0x191a1b3c48306cd 0xcb411a44a58906) (w 0xcb61e5840c846b 0x742206c379088d 0xffc20841d188fa 0xa9605c82a487ff)) (q (w 0xbfa04cc0070131 0x3ec02642ff8d1a 0x10463ec8882809b 0x8ba04bc09704b9) (w 0x454088825d8012 0x111e0d087fa822b 0xb92251c3bb0945 0x10ec33a42e58706))) (q (q (w 0x178c05a8086894f 0x120c34084a70452 0x189411484430c4a 0x29e053885c810f) (w 0x6be1de81af0a4d 0x5ac086803707f1 0xee41f043f981c2 0x5242c144a7863e)) (q (w 0xedc1af85c70472 0xe242f483e30cfa 0x1a5c04986890906 0x24c34484830332) (w 0xe2424183e90d2e 0x19f40cc83e886bf 0xe242f982730772 0x12b61af8483107e)))) (q (q (q (w 0xee41ef883d069d 0x95c06544bb8cfa 0x130e3a885148197 0x32e25680cb0d11) (w 0x118421984130975 0x120c41f80cb105a 0x130a065c35f0712 0xb0a1afc4330596)) (q (w 0x19320bfc2c502fe 0xb0e06180df0926 0xf8c22582e90ce1 0x1b141e1873b0fa2) (w 0x124e131826d11d2 0x124e24984ed0c35 0x42256c8e50295 0x26c3594011876e))) (q (q (w 0xf0c362809b8d82 0x16225dc3e30736 0x4fc083811b000a 0xc7c474807108a6) (w 0xf6c17486710606 0x19342fe80110976 0x1f4a038c61b11aa 0xb7c3e9411b8706)) (q (w 0x2bc3e9413f85ce 0x17a433883290672 0x173408d813f0b9a 0xb9e0a485cc827f) (w 0x19c4181c32d07cd 0x9cc1bf837307b7 0x114e1dd84810bfa 0x120411884330985))))) (q (q (q (q (w 0xddc1ed44bb8776 0xe621edc3bb0902 0x12ea1edc3db08a6 0x12041f183db05aa) (w 0xba41f343db8776 0xeec1ed82e987c6 0x54c2d643db8902 0x173225dc38308a7)) (q (w 0x130e1cd83c30dce 0x1b141cd809b0c35 0x1134359409b8986 0x1ffc35944c38c36) (w 0x134e11e85f6899b 0x1b040ef80510999 0x233428344cd8c36 0x176437a85cd112e))) (q (q (w 0x21f436284cd0aca 0x106c36044cd8452 0x230c265851307f6 0x186c35981850566) (w 0x133424444d784da 0x12b2261c4c30b16 0xb0c24944cd887e 0x120430d86530b9a)) (q (w 0x1cec17280708587 0x1b62038c4ad0f3e 0xfec155833b0832 0x40426182b30d22) (w 0x35c283887d0d02 0x6141e1807101ba 0xb0c26585130c36 0xed41bf867080e3)))) (q (q (q (w 0x4fc1f383e9077e 0xcc426686908203 0x193403886b28587 0xb0c34888d50202) (w 0x19c2038c3db0d3a 0x11240d7852705fa 0x2354326410182d6 0x1b1434e868109ae)) (q (w 0x406080807180e2 0x19c2161c4d70d01 0xfa41b9837f03ca 0x1c40808327027e) (w 0x110c11486350f3e 0xdc4161869c80e3 0x1b14005800301ca 0x1592080c0710902))) (q (q (w 0x17342ec813f829a 0x1a742f080e10a0e 0x1204362868109ae 0x406114810100e2) (w 0x8a43f681e90fbd 0x40432641e58296 0x40621f814b03ca 0x1aca09fc055027d)) (q (w 0xfc28341e5904a 0xbfc10e80a10162 0x52c114810103d2 0x4fc2e642c3887e) (w 0x1a0426b869d02d6 0x1f940508507006e 0xb0c326810d0212 0x40421f814b0452))))))) (q (q (q (q (q (q (w 0x40603884810d8a 0x4043488441052d 0x79430d407180e2 0x12ec1f141018d82) (w 0xf6c34e84810136 0x1c42c581010d8a 0xf6c08086c48137 0x1a4434084c30d3a)) (q (w 0x131c109409b8136 0xbd417341018f82 0x1cf425587c0827f 0x7960f0821d0302) (w 0xf8439e830f04e9 0x1acc20d87570736 0x186c0f084530706 0x9d6038858b0d02))) (q (q (w 0x9d436282e508a5 0x5fa13ac0710b16 0x9d41734297890e 0x1a7213ac0710b16) (w 0x1c42c58275027e 0xd3209fc09b0c9a 0x19a13ac4370a16 0xef42ff82b70e1a)) (q (w 0x69c220852680cf 0x18c13a80670a0e 0x7041aa874f02ce 0x173407983bd0a12) (w 0x17f40ae81490aca 0x26c32680710b16 0x19e038858b08a6 0x4fc34881e90911)))) (q (q (q (w 0x52a0b3c09b0c9a 0x1acc0f2843f044a 0x1a74340861b0d8a 0x193409f869100ce) (w 0x59c038858b0136 0x26c32681670812 0x19e038858b05ce 0x59e03881490b15)) (q (w 0x8940f488bf08a5 0x59c2e689130912 0x162c09f869100ce 0x1b0404d864d00e2) (w 0x1b1448c85cc80cf 0x19c354850102a2 0x26e38185cc80e3 0x4fe05880a10a0d))) (q (q (w 0x49a0b3c15f0b15 0x57c35441c18a3e 0x2b43d441e580ce 0xade06186d484eb) (w 0x11c15b82750209 0x1a041598229092e 0x1acc0c281e50b16 0x19c354861b0912)) (q (w 0xf2423b41e58d82 0x1c42c542758896 0x186c27e84e30eee 0x1aa436081e50c9a) (w 0x26a038c2b300ce 0xd1c36380c30742 0x193403386a900e2 0x894362868103ca))))) (q (q (q (q (w 0x193421f814b03d2 0x52a038c6b303ca 0x12140f2864d10a6 0x1c6033807108c6) (w 0x26e35985010d01 0x1efa038c43f00e1 0x10dc3ef41e58ca2 0xb0e32882498492)) (q (w 0x43c12486510f31 0x79408442e78212 0x15428341e58b5a 0x36c28342f580ae) (w 0x7fc0f242fd81ca 0x2d42fe85310ef6 0x1aa411486fb086e 0x42208dc6a90236))) (q (q (w 0x8a405a810f0586 0x79408d85cc83cb 0x46c05a82e68237 0x7fe0a8811a83cb) (w 0x237a161c2ab0ca1 0x2d4161833b086e 0xb0e0ff85cd0ca2 0xca40948061072d)) (q (w 0xaac19d833f0056 0xb0c0fd81610aca 0xf5c05a81030ca2 0x7fc2e681e50236) (w 0x45c088834a8057 0x1592030c32b091e 0x18417a811782c2 0x7fc2e6802b020e)))) (q (q (q (w 0xae08d83d7016a 0x1542d681590ac9 0x42408680ad027e 0x18611480670d52) (w 0x17342ec814f0ac9 0x1aa403080e105fa 0x1c434e80670452 0x1c2015c02b0d22)) (q (w 0xf0c2db40618876 0x18b2039c14900e6 0xe0c1f0845503ae 0x1d5c316411b8662) (w 0xe6c17286370c4a 0xf5424083e88253 0x4fe16582cf0642 0xe6c32486f30c6d))) (q (q (w 0x4a409f85b70192 0x1b6a09fc3410706 0x984311833900ba 0xe0c0538129027e) (w 0x46c2a740a7850a 0x29e06280a702ba 0x15cc05381250c4d 0x81c3ab40a7802e)) (q (w 0x78431082b305ee 0x99c137814b0c06 0x18b43b88625014e 0x18dc2408072814f) (w 0x18cc00b8573014e 0x18dc14581a2802f 0x18cc00b86290372 0x1ce07f87b0802f)))))) (q (q (q (q (q (w 0x52a053c017126d 0x1c4c087407380e6 0x18ac092804702b6 0x3160538573002e) (w 0x41c06186d50c59 0x3143a2815b0e26 0x11c31281250c06 0x1cc31480170c56)) (q (w 0xdba062c0a70ae6 0x5c315862d0cde 0x1c1c06280730c52 0x189405387450ae6) (w 0x1b340f540ff8c66 0x31418b82c509ba 0x19bc31680170c56 0x1894039862901fe))) (q (q (w 0x29c2b981250e26 0x5c315815b0c66 0xf6184803c802f 0x1ce1ba83851095) (w 0x29e1da83bf1095 0x31611a81f3001d 0x3fe0f482230ef5 0x5da08dc0d7045d)) (q (w 0x210c3de4125878a 0xd4019821e8253 0x52e015858a827f 0x19320a7c43d002d) (w 0x10fc00b41598f5a 0x6e618a857c8347 0x20fa0ebc43b0d1d 0x10fc30641e58906)))) (q (q (q (w 0x7ee03386a883d7 0x7ea0ffc0930d29 0x10f40334207887a 0xa1621d868484c3) (w 0x8aa145c32107d1 0x24c030422b83ea 0xb0e057853080c3 0x1a92162c43b0c19)) (q (w 0x24c2d142cf8642 0xe3c39242e78b42 0xbf6205885e85eb 0x227406c80570351) (w 0x6a6057830b021e 0x1834184c43b0c35 0x4aa1b7c36b068f 0x10fc33a412f825e))) (q (q (w 0x238c02a829a86e3 0xecc2814107820e 0x46e08d810886e7 0x7ea0ffc1ff0d0d) (w 0x1a1c04983758876 0xa521e4c695072f 0x24007801302da 0x1faa004c3850702)) (q (w 0x1764087880509a6 0x35c06e822f0162 0x23940a740b18186 0x4a400b40dd8902) (w 0x53e19482108253 0x46a108c8f7002d 0x165208dc8970bb2 0x22740b64295815e))))) (q (q (q (q (w 0x8a42f080ad0bb2 0xca647081d682db 0x68a1c2c1510b69 0x11f40e941a382da) (w 0x5b60b6801687ab 0x168a063c0cd018d 0x3c12e43db8496 0xe1c479837704bb)) (q (w 0x4e009825c87f7 0x97614587e30b3a 0x454096805d0649 0x10ec36041158006) (w 0x11741ad8012825b 0x1106222847d058e 0x1bdc0e98413014d 0x4a053c4830bd6))) (q (q (w 0x4a0e9c37d0722 0x4a1bcc3790716 0xa2c1f185e9076a 0x11dc12f84788517) (w 0x7ba12fc3bb0902 0x1f520f7c3bb0606 0x8c423982cb0602 0x10ec344430182ee)) (q (w 0xcbc075835086fb 0xe462418904865f 0x1c5a06ac18501a9 0x5242da444b887a) (w 0x79c1fd813288a7 0x8c03e806b00da 0x8602e80270042 0x18641cd83c30ec1)))) (q (q (q (w 0x9e28183368047 0xa41f6407d88ca 0x79e1da81768053 0x22ca1f6c8e5002d) (w 0x11761bc84558a06 0x1d6a243c5010c39 0xc1e1e586cb060e 0x5a244c3d1125d)) (q (w 0x25407e448f903e 0x6fc2da40498092 0x1ec00d805a812b 0x5d605c817481fb) (w 0xa9c1f0814f0245 0x15c416f8383015e 0x51c0a4854d0b2a 0xaac27742df829a))) (q (q (w 0x3143ec80db0557 0xce419d823708ca 0x124e198844b064e 0x5240a382950ae1) (w 0x5400b42958c1a 0xa5621d8294802b 0xd32256c0bb002d 0x222439c83550086)) (q (w 0x2ec12a404381ce 0x2ee00b83310e2e 0xfbc19f838d0e11 0x15c438387190ef6) (w 0x10f405d801702be 0x183a05dc3470c36 0x2b400b434d80c2 0x186c184844a815b)))))))) (q (q (q (q (q (q (q (w 0x1e2c00b444b9042 0xafc08384108977 0x16542a6857101c2 0x56c0b0815f0b6a) (w 0xfc2208c5d302a2 0x1a921f8c2d5078a 0x131e1ad84c3879a 0x1e5409a80eb0555)) (q (w 0x2ec0a885b5098e 0x112c1a387250f7a 0x3ae0f680168177 0xce419f83ef1101) (w 0xaae11386ce83db 0x1c1c08485d910fd 0x112c1c287d7002e 0x57c2b881610a9a))) (q (q (w 0x50c0c480748673 0x62611380428287 0x5a1a3c783002d 0x8a400b425384a6) (w 0x81610280168453 0x5a1f7c6c9002d 0x89400b42038406 0x2d605a8016844b)) (q (w 0x2fa104c209002d 0x2dc00b40bf83ea 0x2960528016816f 0x5a050c0a1002d) (w 0x2f400b41fd83fa 0x88e1118016817b 0x96a0f4c1e9002d 0x5e400b425b83ea)))) (q (q (q (w 0x5f60be801682f3 0x5a12bc257002d 0x1e1c00b444b8df6 0x9361268016898f) (w 0x5a269c763002d 0x205400b44d78fd6 0x13b63c2801689c7 0x5a279c7b3002d)) (q (w 0x100400b44f58b92 0x7360e680168803 0x5a27bc7df002d 0x20c400b44fd8ffa) (w 0x236046801689ff 0x5a283c8ab002d 0xc3400b416382c6 0x144e45e8016861b))) (q (q (w 0x5a28ac8bf002d 0x176400b45198aa6 0xeae1d580168a37 0x5a290c765002d) (w 0x133c00b441d883a 0x14ae3718016899f 0x5a11dc23b002d 0x14d400b44e189c2)) (q (w 0x14ce33380168a63 0x5a29ac8cb002d 0x1aec00b4495892a 0x14e649180168a6f) (w 0x25a171c2e3002d 0x7d449c409783ea 0xb6e0fa82da8a9f 0x5a25fc4bf002d))))) (q (q (q (q (w 0x7d437441d183a2 0x154e3f4801683eb 0x5a21cc439002d 0x109c00b433d867a) (w 0xbfe17f8016884f 0x5a245c48b002d 0x1e0400b40a98152 0xae01580168aab)) (q (w 0x5a2b2c865002d 0x92400b45739102 0x3fe07f80168493 0x5a0a5c14b002d) (w 0x2c400b427d84fa 0x46e08d80168163 0x5a2c2c82f002d 0x7b400b4591904e))) (q (q (w 0x3bc074852e802f 0xfe01f852e83db 0x14be34480930d2d 0x1e5a0f7c47f03dd) (w 0x24c03845978166 0xc0e1dd830280e3 0x424086809f05b1 0x4be09781328b37)) (q (w 0x2ae055809f0599 0x120c342843f07d9 0x5342e1413386ce 0x1a7a166c227101e) (w 0x12ac369874901ba 0xb3432081850336 0x1a5c0ef81330d3a 0xb642ad860f008e)))) (q (q (q (w 0x160028695003a 0x37605987a704f9 0x1a7421e8229021d 0x1400180dd0266) (w 0x21c434f400587ae 0x19040c2887d0d36 0x1e9a06ec69711aa 0x21c434f80a70702)) (q (w 0x1a5c30781850d36 0x190406e82290806 0x100206ec60f11aa 0x4ce12283db015a) (w 0x86c10f81f1007d 0x89c09982d704c6 0x106c2648641053a 0x1a7434f869b03c2))) (q (q (w 0x183c06e84830902 0x942002c0050d2e 0x116422d81d308d2 0x3e43f2403f888a) (w 0x170c06f859a81bb 0x5840a885a30ab6 0x89c002869502b6 0x19dc1fb872081f3)) (q (w 0x1a5c0c280050d2a 0x1a6c0f080f90c82 0xbf421741338c1e 0x19dc1568317047a) (w 0x132c369852509a2 0x10643c882631186 0x1a5c34d81e10266 0x190430780050d2a)))))) (q (q (q (q (q (w 0x4ce34f847d01f2 0x61409988710d35 0x183c34b80f90c82 0x54437741338806) (w 0x2b40ad85a28337 0x4cc11481f18212 0x66a128c0050d2a 0x8a412880b101ba)) (q (w 0x183c00286950266 0x5842ad40b18c82 0x1a5409982290a36 0x1bbc0f840dd800a) (w 0x1a54058826b01ba 0x19040998229000a 0xbfc05a82848163 0x8a405880dd053a))) (q (q (w 0x56c34a40b18266 0xbf434f40dd800a 0x1b4c29487490362 0x5bc06a84ab096a) (w 0x4cc1148257092a 0x1a5434d8677062e 0x614058869d000a 0x3e432086970c1e)) (q (w 0x1406e85a2800b 0x2c60758292800b 0x24604880c70c81 0x205a063c0330441) (w 0x8940e840418082 0xb1c12d830c81bb 0x12240d081ab0716 0x174c1b58861050e)))) (q (q (q (w 0xecc03e40eb8506 0xc3c1f040f98772 0x66e1e384c28267 0x9a0e8c15b0c21) (w 0xc9c1e383cd05a2 0xe3c384861083e3 0x174c0f882730702 0x7d415f41f1870a)) (q (w 0x5d4283866b09de 0x5d6193852d0fba 0x18420fac30708b9 0x1f20bac17503e2) (w 0x7c430881e503e6 0x12e203ec175064e 0x174c13981758706 0x7c603e80bb0c22))) (q (q (w 0x186c0f884930ae1 0x3e403e80bb0c22 0x1f405d8611064e 0x14442bb860a80fb) (w 0x183c30283650a7a 0x2ee309841b00fa 0x89400b84ad0971 0x174c245857102ea)) (q (w 0x5e30c80bb087a 0x5c30e848107c5 0xc7c0ab854c8177 0x165405d846507ce) (w 0x5c30e848105ca 0x19c2418732802f 0xb7c2da4017802e 0x2ee0e88017802e))))) (q (q (q (q (w 0x187430c85010c15 0x2ec2ca838f07aa 0x174c00b86110672 0x5e03e860f0c26) (w 0x114c07587e70911 0x1d5c30e844508fa 0x182c00b839b0c26 0x121a05dc07d0c1e)) (q (w 0x202c46a861108fa 0x183c30980bb0ae2 0x150205dc60b00fa 0x5c1cd861d0ed6) (w 0x184c03e860f0c16 0x2bc04b40eb8176 0x11f41b384a50786 0x1bdc209848881f3))) (q (q (w 0x18440a887230b6a 0x3ac23e83ed01f2 0x127a05dc0bb002e 0x2ec2b884530046) (w 0x1f430786130c16 0x183a011c619002e 0x5c1cd807d07e6 0x114c2b8407d8c3a)) (q (w 0x140c14a833e8177 0xefc1da85b508ca 0x186c00b807d0786 0x5e01183390c22) (w 0x10fc25d4023858a 0x3ae00b860d00fb 0x183c07980e70175 0x2ee00b860d00e2)))) (q (q (q (w 0x11b41fa80310319 0x14f4288841b0c2a 0x1652018c20b0f8a 0x225c0cd892d0156) (w 0x15340a885b502b6 0x89c308804302c2 0x131a021c5d31016 0x13d40d980ab82f2)) (q (w 0x10fc07cc225039a 0x5c30685d3045a 0x57c021857082eb 0x8f423084830c22) (w 0x108c0ec840b051e 0x3ac13181750062 0x150c26a860f0176 0x186c3e2853f0a4a))) (q (q (w 0x8c00b860d00e2 0x16d4079807c8063 0x6ec147826304e2 0x106c01881dd0856) (w 0x14942a184d50c1e 0x183403887c50a7e 0x182a018c023002e 0x120c308828d0e42)) (q (w 0x8f430d840b08c2 0x10c146842a8087 0x21ec21f82288087 0x165203ec0170c1a) (w 0x1f4308815b0346 0x15c4021828f093a 0x1834038860f0c36 0x12e2021c4d5002e))))))) (q (q (q (q (q (q (w 0x5742a6848304ba 0x1494231876b0086 0xc420d860f0a7e 0x1c430d87c50a86) (w 0x127c01180170c1a 0x1494018876b0086 0x118c3e285430a7e 0xc630c80230836)) (q (w 0x1a92021c01706dd 0x1bdc1e583c50826 0x174c19c83d506d6 0x1f6018861d002e) (w 0x5c2e984a306d5 0x5c30680bb8612 0x1f430880310c3a 0x5c0f540318c26))) (q (q (w 0x22843e486a480fb 0x56c2b885950892 0xffc16e841102be 0x1c82075c33908a2) (w 0x3ac0ee81bb11ae 0x236c21440eb8836 0x106c231876b01d6 0x1042075c3170c26)) (q (w 0x5d61508333011e 0x16d407581891041 0xae2075c39b074a 0x1daa0c4c7cf046a) (w 0x1cdc46c8263037e 0x15320c6c41b08c6 0x63428f85170402 0xebc2da81890d4a)))) (q (q (q (w 0x184c20d839b05e6 0xf8425382ce831b 0xd041cd83b106ae 0x48c1ef419b8c22) (w 0x186c16e848303ca 0x66c1d4841f0e2a 0x15340db819f0a0a 0x185428b842d0852)) (q (w 0x48e308839b0c0e 0x98c13880950ed5 0x118c28f873711b6 0x4cc09140958836) (w 0x3ac308818d012a 0x184c20d80310736 0xc7c0c486a481d7 0x145c2a683e10642))) (q (q (w 0x106c233853f0a4a 0x5d2091c2670c26 0x1c1429285f106da 0x11440d6853b0a7e) (w 0xc5c1ce83a30672 0x183430381230c22 0x184c20d839b002e 0x9bc0ec88dc8247)) (q (w 0x10b20bac6130836 0xe6c04a81d90266 0x5d430886130836 0x256018812301d6) (w 0xd3c1ef835f1079 0x25430c40eb8866 0x48e011861a812b 0xce204ac0950c15))))) (q (q (q (q (w 0xe6c04a861d07aa 0x1842018c5d30062 0x25430e80310176 0x18341a680170c1a) (w 0x120c2664031802e 0x5c306843b0c36 0xba418186a4812b 0x145a05dc481024a)) (q (w 0x30c2a6804d1056 0x20f435283550b3a 0x2ec30e841b0c16 0xba41f386190c26) (w 0x2ee16a8188809b 0x2ec02684830611 0x18341a680170c1a 0x2542b88475002e))) (q (q (w 0xc22026c0170c1a 0x186402183b90012 0xc400b860d06b6 0xe240914009809a) (w 0x1042004c0090062 0x243088709015a 0x8c038860f00fa 0x184441080170c1a)) (q (w 0xbec1ea40098012 0x5e23e812510da 0x19d2011c3c10965 0x63c48a4031889a) (w 0x1b641a8404381ea 0x120443e83bb042a 0x854016886a809b 0x1ea026c87d009a)))) (q (q (q (w 0xd5401d803507ba 0x110c07a87cb043a 0x1f611281e90a16 0x24e34980930d3d) (w 0x25634b88250d35 0x48e002815f0afd 0x62c18881a703d9 0x1ac0d085eb07ca)) (q (w 0x31c02d412584fe 0x1dc03c80210686 0x194190875f05e2 0x4941db80130826) (w 0x17ac210806b04fe 0x54c2d183890046 0x5742ad81490b86 0x1a5424180050afe))) (q (q (w 0x29c34f40218246 0x843208009012a 0x24408086768047 0x247c131869b03c2) (w 0x61404a869f08fa 0x190401180730d2e 0x24002857f0042 0xe04342843f0a72)) (q (w 0x1a7c23e85eb0046 0x843208009012a 0x840af86948043 0x96a010c0050afe) (w 0x6ac22080130fce 0x247c43082750342 0x8e23e8445050e 0xdc1a984370405)))))) (q (q (q (q (q (w 0xaa01bc0e50216 0x7c117405b8876 0x1ffa032c89d021e 0x1a8433c855d03c6) (w 0x1dba039c6a70d56 0x36c15f4091830a 0x17402b8074814f 0x38c06c81cf0b7a)) (q (w 0x9342d487a30432 0x2b410884ed05fe 0x138c11185330a92 0x59423181e90416) (w 0x17400f88a6818f 0x134c27685790476 0x12ec10c852b01d2 0xa0c0f4822502c6))) (q (q (w 0x31c32c854504aa 0x5940ad815102c2 0x123c22388ae818f 0x109c2c040db83d2) (w 0x89410e40e5818e 0x18c042812e8203 0x16f2042c1a504a6 0x240c2674123883a)) (q (w 0x4be11181258a42 0x38c06c851b0b79 0x55c0a38549025e 0x4ce072822309c6) (w 0x4bc07180d90245 0x13e4457412389c6 0x15c2d487a30432 0x1824056805d010a)))) (q (q (q (w 0x36421385a50aba 0x138c0b281e901c6 0x4cc091814d0446 0x88c09280c701ca) (w 0x1ac2b0408581ca 0xa441e18283028a 0x7a410582990b1e 0x2140a9814908c6)) (q (w 0x64c14084ba818f 0x131a072c1e90202 0xc7c03480790b0e 0x94c1bb8387001e) (w 0x12040bb400f80c6 0x3c09882f9023a 0x16a413d825300c6 0x2c0f484090b66))) (q (q (w 0x102440880e50976 0x31c042814903d2 0x171414184ba8017 0x2140a4815f0016) (w 0x7a410b85148017 0x89410c400f8546 0x171414181e9001e 0x54c00584270b4a)) (q (w 0x2e042815f0292 0x3e0a981470ad5 0x1a6007829f0ad1 0x171403cc1490b01) (w 0x5442c740858cb2 0x24ac2c040c782b6 0x88c20040e584aa 0x7a427b822e8203))))) (q (q (q (q (w 0x4bc07180d90446 0x47631d839281b3 0x16e34381ff00b5 0x17426b81370255) (w 0x49628986be8247 0x4ae2a2815f0ab9 0x4be0ae81610b01 0x182426385870ff1)) (q (w 0x2dc052824d00c6 0x8740e686bf04f2 0x7a42f784bb0802 0x59409284ba8263) (w 0x214005813102be 0x4c606c812f0256 0x93400f88a70431 0x80c102805d0d7e))) (q (q (w 0x14ac2bc801f89da 0x4ce08f81e902ca 0x17bc15180b7003d 0x3bc074813302be) (w 0x214097812b0262 0x45200fc0d903d2 0x6c18f832107f6 0x724117806b016e)) (q (w 0x9fc10c80e901de 0x2dc091406b83d2 0x3a4077824d045e 0x16ca035c06b000e) (w 0x16fa08ac56f0292 0x23c2e380090dfe 0x3d42e181e90406 0x524047c5310b7a)))) (q (q (q (w 0x36408a824d0186 0x3d4403857e8247 0x15ac2c682030a56 0x7a4061811f0246) (w 0x7c0358115049a 0x23a091c0d90016 0x1ac0a480c3068e 0x12442e5408f803e)) (q (w 0x2c2e782630012 0xc3c45b412b8b8e 0x170c2df80fd00a6 0x171c06185bd01da) (w 0x2ec0d340ed8012 0x73c076801b01ee 0x4ac0b182190392 0x524047823d049a))) (q (q (w 0x7c035811503d2 0x12442c4401b81b2 0x7a42958203047a 0x241388583023e) (w 0x162420d823e811f 0x242c1858d061e 0x3b40e5807a81db 0x58c091857f075a)) (q (w 0xc07a80390066 0x15ac2c68271011e 0x36400f806b0036 0x13f42bc401b8016) (w 0x15ac07780e90a56 0x3640f48545029a 0x152a019c01b023e 0x204407780e90a2a))))))))) (q (q (q (q (q (q (q (q (w 0x7a400d803302ba 0x12ec0b481248037 0x15aa019c01b1022 0x151425d814d024a) (w 0x6c06c803302ca 0x236425581968067 0x240b7858903c2 0x98c0c0824d098e)) (q (w 0x12ec2c1821d039a 0x2c0f481650b1a 0x70201cc01b01b2 0x172c2e1873d0836) (w 0x1f42df85cf0b8e 0x1ec031830f0d7e 0xec00481bd00ea 0x2dc005822f006a))) (q (q (w 0x73412684c7014a 0x12ec2008169043a 0x6c00f800b03d2 0x6e01c81490066) (w 0x160c2c4824b0921 0x2aa00fc58d0ad2 0x169c2d58491047a 0x19c00f81530b5e)) (q (w 0x98c35f887b0012 0x1a400680e50016 0x3bc1f780d90036 0x3606c801b00d2) (w 0x59407987db0a11 0x8740e68192803f 0x13cc06d403383d2 0xd60f480a910f6)))) (q (q (q (w 0x4ec02f801d0285 0x1afc270813d0272 0xd419180db088e 0xcc0748579091e) (w 0x15a40ab8545003e 0x39403481e902ca 0x7606c801b001a 0x8f413184910b55)) (q (w 0x169c0f4848f01b6 0x21ec01987c30012 0x3400e81530b5e 0x2c00d806901ca) (w 0x4a005c22501b2 0x2fa006c3c50796 0x6e19d8337071e 0x22ea00ec48103cd))) (q (q (w 0x40c124401f879a 0xd611381a88067 0x12fa01cc47f0a71 0x374171403b848a) (w 0xfe003803e80bf 0x154a035c1730105 0xa5a03ac1e90446 0x1f040ce81870032)) (q (w 0xacc3a984af0ada 0x663ac873100a6 0x225408680e3045d 0x1ec09f822e80f7) (w 0x1f6122868080f7 0x1df2041c09f045d 0x23e19388a90fb2 0x434084878d0105))))) (q (q (q (q (w 0x110a041c7e501ce 0xd4c476821f08e2 0x2960738889044e 0x17ec0c940a98fb2) (w 0x87410d828108e2 0x2ae073822711aa 0x9ac3d5871100fd 0x8c4016847280ff)) (q (w 0x202016c3cf01c2 0xfac19f40b78172 0x7ec1c780bf8dee 0x99403540d9815e) (w 0x43c124805880d7 0x171406dc11b113a 0x20d43c740e3815e 0x10e2074c18504d6))) (q (q (w 0xee11e803b086e 0xa9c19f40ed81d2 0x39c04740ef871a 0xcac155822e811f) (w 0x1ac06a40f5886e 0x12c410685d510e6 0x61426084c50da6 0x98c41a88c280d7)) (q (w 0x1a9c0a385c50046 0x7d207bc6a10486 0xfc41a540fd864e 0x55c2ae4103864e) (w 0x2d407485c50236 0x232208ac6a70496 0x1d415584f3088e 0x1a5408a864303d2)))) (q (q (q (w 0x1a8423e844f0206 0x2d42d283ed0452 0x40e39b883280eb 0x214208ac8931151) (w 0x1f14235839b0302 0x48e20d87370dda 0x4961aa803d0289 0x2d407f80f507a5)) (q (w 0x4ae22b844a81ff 0xbd417080b9045d 0x45619381148173 0x8ba07fc41d01fd) (w 0x514088811300de 0x3b4071406f8282 0x8a405a8075089e 0x1a9c19880090d42))) (q (q (w 0x38e21e844e80eb 0x1aa406c80f70b49 0xe5c0048075087a 0xe5c07180fe80eb) (w 0x1d603a8643044e 0x122c080890d0b89 0x1d435585ef016a 0x42202dc34100b6)) (q (w 0x18434380b5056e 0x24114805b0c86 0x30202dc6a10cf2 0x22c2060c6a10566) (w 0x3660da817103b6 0xbba071c43d00b5 0x106c401842d0626 0x1cdc20288d881db)))))) (q (q (q (q (q (w 0x36407640f78836 0x37c07b84ab0a3e 0xbdc1d683a70b8a 0x38c35381e10eae) (w 0x16c0608643044e 0x19e415980750d56 0x17bc32e86a10012 0x5ec154843080b7)) (q (w 0xf0400940c1882e 0xefc00940118022 0x37e02d869481b3 0x10cc3a88879069d) (w 0x1602071c47708f2 0xabc08140f781be 0x104c3b6410186aa 0xab4131847a8207))) (q (q (w 0x1ee3f2807a8223 0x2d422b80370251 0xeac12a40378a32 0x2ce059822e8227) (w 0x4a619380b5046d 0x1ba097c3170979 0x1c02e80630d5e 0x169c057858280bb)) (q (w 0x1be0fc858c80c7 0x20a098c3cd0385 0x2a2041c0e7044e 0x2a607380ab086e) (w 0x1a82055c1c90321 0xc1446040cb8196 0x110c206822b08ba 0x120c09880848267)))) (q (q (q (w 0xcb407582308263 0x120400e83bb07be 0x4de13688d881d7 0x20e41280830c85) (w 0x4a09bc1370a3d 0x16e209cc31f0642 0x78424884e904e2 0x1fe0c2807e8277)) (q (w 0xaec0208043038d 0xd441aa8433086e 0x120c1de80f307be 0x20942cc4041800e) (w 0x79422a40438b56 0xdca09ec4830bd2 0x153a09fc8b30772 0x104c00641418f9a))) (q (q (w 0x50e00386f707aa 0x5161c6837b0025 0xb4a0b1c0070535 0x1c1194165800e) (w 0x5be003853482d3 0x17a01cc0070071 0x1c210405f800e 0x5ce003818a82e3)) (q (w 0x20206ec00701b9 0x1c3574081800e 0x5de003827282eb 0xb0a083c007020d) (w 0x1c1ea417b800e 0x3e600380f88303 0x2da00bc007002d 0xde40134007800e))))) (q (q (q (q (w 0x9e19387d9038a 0x106c21681230a3d 0x61e20a8174816f 0x1aca017c02f0591) (w 0x3c40134189887a 0x56c2b487670172 0x1d1c0af81510ad6 0x9642bc40b982be)) (q (w 0xf3c1978135000e 0x1e1eb80e50cb2 0x3f2078c01f02c9 0x3cc28740fd88fa) (w 0x4cc098801a81e7 0x1e5415f81150006 0x1aac412864301e6 0xe19386a10d4e))) (q (q (w 0x1f741c0813f0101 0xe19380030a5a 0xee409f837f0025 0x2e400182068037) (w 0xe0410340038012 0x2ec2c0801b02ee 0xe05c80030b02 0x2042040c43f0d11)) (q (w 0x13942d0825d0082 0x8ac21f81530906 0x2e400187b710f6 0xc3b380b9040e) (w 0xfc407e87b68007 0x10605c8003040e 0x38c221804d0455 0xc02083bb0902)))) (q (q (q (w 0x39c0ca80a48007 0xc5431f4041864e 0xc9c11c85da809b 0x10f441d40a58312) (w 0x173c0708795004e 0x296052882502a2 0x38437685b10f29 0x54409785b90a3e)) (q (w 0x117a05cc64f0c8a 0x10d40a0859307d6 0x8e4013845d06f2 0x22a43ec84850a16) (w 0x89c14488d5011e 0xc9c05280b901ce 0x20441287a4804f 0x10fc026408f804e))) (q (q (w 0x9e013808f014b 0x1344156826300f5 0x90c07382270246 0x20c41285a50c86) (w 0x29c01386a10d56 0x1ee1c0813c804f 0x5ac29381af1079 0x23e03d82608107)) (q (w 0x1fc2e740818102 0xc9c03d888500ce 0x20441287a5104a 0x292040c0030012) (w 0x240138081011e 0x11bc20740278006 0x10f4360815b0b56 0x1ec20740818d4e))))))) (q (q (q (q (q (q (w 0xc013808104c2 0xe5404b82c6804f 0x1e8408e408188fa 0x1f242f6822f0306) (w 0x1f9c0e9800d065a 0xb40a180fd0102 0xfc4053844508fa 0x1fc35440818416)) (q (w 0x23843d740978b8a 0x25e4708189012e 0x35205cc37d0d65 0x1344255811103ee) (w 0x1bac1e784330202 0x1ee40a8886901c2 0x20604080970172 0xb432181510b71))) (q (q (w 0x198c222847d044e 0x29402084fa812f 0xa2020c081012e 0x982014c4810776) (w 0x103a020c04103de 0x20602083f101fa 0x1b040a883290b95 0x20602086a70102)) (q (w 0x1040408029081d 0x9e0048003004e 0x16fc44b87e50bbd 0xdc2014c151063a) (w 0x2dc0148679011e 0x209431e80e7044e 0x78433d80a70d06 0x11f403e40298cfe)))) (q (q (q (w 0x10cc268802d0222 0x216c07086eb0202 0x19fc33d81510b7e 0xb6054863d08c6) (w 0x16fc0f7807f0d01 0xb433c84810106 0xa41f880a90c7a 0x24013867b0cfe)) (q (w 0x10f43d440038006 0x49c00c8522804f 0x15c0b1401983c2 0x28c059402980aa) (w 0x1061598090805b 0xa3a02ac8a51185 0x14042cf4057848e 0x1f62d585a70b5e))) (q (q (w 0x159c2ae85010aad 0x1fe2ad85630abe 0x100c21e809b0d81 0x206103884f0006) (w 0x1f40aa82b10ce5 0x15ea041c0030042 0x8403e808302aa 0x3da041c84f0006)) (q (w 0xc041808f9256 0x56c03e40818102 0x1402d8003000a 0x167a040c0030102) (w 0x14341bc408382aa 0x5d425483d90832 0x163c01181e1030a 0x166415981510012))))) (q (q (q (q (w 0x56c17385ab0b4e 0x20423e825511aa 0x23c10780030042 0x9e01380818006) (w 0x9e0138081040d 0x15fa040c1390e75 0x4e4192408f800a 0x4841f485e90332)) (q (w 0x51c1c085c70123 0x25e24180030a5e 0x51c28f84070b9d 0xd8422c840b0362) (w 0xe6c00886490026 0xf8c2f4830f0332 0xd9c115802d07d2 0x46241838110f6))) (q (q (w 0x170404984451235 0x444378147104a 0x1c42418009012e 0xc04783d703f6) (w 0x460a98027087a 0x25e20685e905b5 0x120c40581b90702 0x23c1eb81fb00e2)) (q (w 0x9c008843d0006 0x2442e5401182a6 0x120c3478381028e 0x10f41eb81fb00e2) (w 0xc0a9808f0022 0x1843474011804e 0x103409c83e88123 0x1394241815d0a8e)))) (q (q (q (w 0x16bc0cc86488137 0xb402183e907c6 0xd9c24185a71016 0xb404d8568805b) (w 0x1c417384e50012 0xc2d183d703f6 0x4621e8011004e 0x5fa010c0210d39)) (q (w 0x1374275804909b6 0x22d41d383130942 0xacc3ab82f7116e 0x147c411402780a6) (w 0xf6445a840b02d2 0x9c355847d0dee 0x1974159844d0c86 0x1c433c86a10d46))) (q (q (w 0xe3c001802103c2 0x147c076402d83f6 0xe9c0b981b50e7a 0x1d5c17b80730736) (w 0x1a8432e81e108c6 0x10643c9404380a6 0x1bdc141840b0f22 0xacc02186ab08fa)) (q (w 0x19e40fd838f0d42 0x33406486430b8a 0x440af802d0186 0xb600480030042) (w 0x7542e3892d0c89 0x58403f404382a2 0x1ad402180c3020e 0x8e427882e108fa)))))) (q (q (q (q (q (w 0x3dc08f858300c6 0x10e008838f0006 0x8e4024c59701e9 0x47c2c6806f0c9e) (w 0x147c2174053871e 0x14c37b88b50816 0xacc28083170232 0x24b2031c38f03c2)) (q (w 0x15ec31e85bf015e 0x209400180f702a2 0x8400480430022 0x2fa037c02d0006) (w 0xe3c2bd8683015e 0x1be016801100de 0x41208269049d 0x33c035804b013a))) (q (q (w 0x2240f080d30082 0x10ba000c3170566 0x1bdc1cd840b0bea 0x18c00080530302) (w 0x1bc28083170d5a 0x4408f838f0086 0x240f0802100e2 0x10e001802d01ee)) (q (w 0x4643268035022d 0x193201ac6b30566 0xd406180010616 0x1ae43598071023e) (w 0x10c340858b015e 0x44004802d01ee 0x1094000c0030042 0xb6001802100e2)))) (q (q (q (w 0x11f401f81870045 0x20940a880930b82 0xb4191804d0012 0x4348852f0d0e) (w 0xc01080710022 0x40af86a68003 0xb6045867e8047 0x192a01ac0af0091)) (q (w 0x1dfc0048035005a 0x1624057823909e2 0x1b04347838f0046 0x4400086b10d4e) (w 0x6001802100e2 0x8e2418389012d 0x44000806701f6 0x60408180d8805b))) (q (q (w 0x170201ac093003a 0x30c1cd855902e6 0x9c3ab804f0292 0xd40f086550d16) (w 0x113443781710342 0xf5c06583890cea 0x403384830022 0x84038802d0d1e)) (q (w 0x8a013c0090006 0x8e0338367015e 0x7422287e70025 0x17a400488250126) (w 0x8c3478323009a 0xe240658483004e 0x1c400083d700ce 0x600880030042))))) (q (q (q (q (w 0x62001c51d0d69 0xe6c1f0830f0582 0xfea008c41b0eae 0x66145813907fa) (w 0x562000c43d0001 0x184047402390de 0xb6062822e804f 0xd635980cb0b4d)) (q (w 0x59201fc3630209 0x1f941fc85ff013e 0x3841de810d0212 0x12609b812e8087) (w 0x167c2d585990b4e 0xfb411480368097 0xde000802b0002 0x171c0b0811b0abd))) (q (q (w 0xe7c19a808b0dea 0x407f404d8002 0x18f4175864a809f 0x2d4114804d009e) (w 0x822026c0010012 0x198c01285730256 0xcc4026822907da 0x160008005016a)) (q (w 0x2d4002836701bd 0x401580370002 0x2a012c167000b 0x940fd402b8002) (w 0xde05e8258804b 0x1427f807b01c9 0x1360008025064e 0x13e2c185010af5)))) (q (q (q (w 0xd9c43d81fd0949 0x13c2c440538002 0x14c07b80050042 0x44a027c04d004a) (w 0x3dc027858d08fa 0x94029804d000a 0x55403e404f8002 0xd2431e82250a6e)) (q (w 0x19e433d800108c6 0x9e407c406180a6 0x8942aa82a30976 0xeb432185c503d2) (w 0x1a9c3508757089a 0x13c004806102be 0x94029804d0042 0xeac04140618002))) (q (q (w 0x18e000868308fa 0x18e03180530cf1 0x22033c15f009d 0x1aac06e8643089a) (w 0x184031805300ce 0x1340108025009e 0xeac33940218002 0x8435a86a108fa)) (q (w 0x14012805300c2 0x405840058002 0x40be82a48043 0x140c0a2833c804b) (w 0x15cc1b4816f08d2 0x13600080b50aca 0x102027c13906b9 0x14e18c805103be)))))))) (q (q (q (q (q (q (w 0xda022c8630089 0x12141f640378002 0x4d2030c0010b1a 0x29c094822f001a) (w 0x20942c4400d8002 0x1212031c5750b06 0xfb40538129005a 0x14228846300c6)) (q (w 0x40048327006e 0x340038580805b 0xdc002845100c2 0xcbc0344007805a) (w 0x4d411780a7001b 0x1c05d80150036 0x1e000808f006e 0x161404680f10289))) (q (q (w 0x16942e28001064e 0xdc0af81530292 0x4d4006822e805b 0xb405d80150036) (w 0x36000803701f6 0x54c2e182e50b45 0x1f0425586d3108e 0x1a7c0af86950cee)) (q (w 0x61434d809503c2 0x3434b86410012 0x8a426c4007800e 0x61404582770af6) (w 0x1a6432b400d8002 0x12b400685830452 0x12641cf816104da 0x3600087b50a86)))) (q (q (q (w 0x342ed808b041d 0x196c0ab8562801b 0x5ec2d581470b96 0x3dc03188250452) (w 0x240038341001a 0x36c2e340158002 0x8a40bd85a7028e 0x160c00680b500b6)) (q (w 0x40048007002a 0x150c36b867e801b 0x11340c282130932 0x53c0274015819a) (w 0xe6c2d3855f095a 0x1a84445815302ba 0x41368359002a 0x360048007001a))) (q (q (w 0x16fc08d81610aad 0x2d4114803b01d2 0x4198857b0cfe 0x172c1d086d0802b) (w 0x42b1811b0fea 0x6c3ba84968037 0x14c15981850452 0x2ac022402d8002)) (q (w 0xf4402e834500ee 0x11c012822f00da 0x151432f84970042 0xb400985890b1a) (w 0x61425680ef029e 0x30c02982b307ae 0x3400280150daa 0x8600080070012))))) (q (q (q (q (w 0x42c00d8047092d 0xacc0c280b50452 0x843a5800100a6 0x1400a86d50186) (w 0x173a00ac009000e 0x55c07485670236 0x5ec48485af0496 0x1405a822910fa)) (q (w 0x17a4009401b8002 0x120425680ef0706 0x15aa009c001003a 0x55c07485450102) (w 0x7400985690496 0x6c2c4858d0902 0xd04002801501ee 0x4e0068009000e))) (q (q (w 0x13408480d700c9 0x5442e3815b0b4e 0x2d4114887d00ea 0x1c00985830d6a) (w 0x57c009c001001a 0xb9400c8810802b 0x19e443b801d0902 0x113400680150006)) (q (w 0xe00480070026 0x5242d382e50b8d 0x4c00a86a102a6 0xe001800d0d6a) (w 0x16e426f817d0099 0x56c2cc810902a2 0x1422883d7090a 0x15d41f680b50e8a)))) (q (q (q (w 0x137a006c0010006 0x4ec084810f0066 0x21f40bd864f1026 0x2d4325800d01ee) (w 0x1422885750e8a 0x191400480070682 0x57c002c0010006 0xb94008864e801b)) (q (w 0x16641c181490b72 0x34321863d02a6 0xc32280050c96 0x2c00383310012) (w 0x1634780038002 0x424a80ad00c9 0x1c0ad804a800f 0x8a433180a70d86))) (q (q (w 0x23c004814b0b12 0x75c000800500e2 0xfa005c15f0006 0x125c36a80470186) (w 0x23c1598009030a 0x170426c816d091a 0x5442d087130ab2 0x15f43a1815b02c2)) (q (w 0x400580030d12 0x31c0b6811c801b 0x16ba008c00107ae 0x198c05380070096) (w 0x40ad82290012 0x163423e802e800f 0x21412a80090092 0x23c00385830af6)))))) (q (q (q (q (q (w 0x2c1eb814b00e2 0x162009c001001a 0x4343f280290bfe 0x121407083cf0dd6) (w 0xf5c22180a70022 0x8c2008c0010452 0x561e7801f0ea2 0x36006843b0025)) (q (w 0x15d400580070021 0xc31f8027001a 0x282003c15f001a 0x40bc400b8002) (w 0x460008744801b 0xe2009c00107d9 0x402f40198002 0x7e00080868037))) (q (q (w 0x5b2010c0010295 0x42c840258002 0xa60008228804f 0x21ea000c0010a35) (w 0x1a9c2c4802d8052 0x1421d8021000e 0xbe44b822e800b 0x1a12019c0070d4d)) (q (w 0x4b2018c43b0062 0x172c1de874d0722 0xc34780330292 0xc0c1fd4005800a) (w 0x1a6c00180908067 0x20943504005800a 0xde00380050012 0x160a00fc01f0af5)))) (q (q (q (w 0x2094002402d805a 0xdc010802d0012 0x20940a980348043 0x840048005000e) (w 0xb601480428043 0x24001882506f9 0x19b2010c0050042 0xc6c0204035807a)) (q (w 0x10ec227403780a2 0x1aac00186870052 0x1e401cc0070042 0x6c15a403b800e) (w 0x17141e780c30ee6 0x1a1c01086ab0076 0x12ac24d80070006 0x1a840c286790f82))) (q (q (w 0x1c0f080390b02 0xad200dc009000a 0xc343801b002e 0x1aac01d85c5079e) (w 0xdd200bc0070042 0x1a4c2c680130906 0x5c01080070006 0xcc00785688027)) (q (w 0x4c013848101d6 0x304117400f802e 0xcbc0ba83010732 0x3c00ac019002a) (w 0x3ac1dd80e30066 0xc0098481003a 0xe441ba400f802e 0xef40018693000e))))) (q (q (q (q (w 0x8400781490b9e 0x3c010888d002e 0x3ac24080328027 0x3c00982bd0037) (w 0xc00d8015002e 0xeec075801d0902 0x3e009801704be 0x4242e7800b005d)) (q (w 0x159c06180d10002 0xa434180370daa 0x142c686b503c2 0x24007808f0042) (w 0x98c02380548003 0x17403684b700ee 0x2e1e1818507f6 0x105c17684310461))) (q (q (w 0x3400583990596 0x151409c809907ca 0x197c1e181e1006e 0xc8c00f86d50186) (w 0x120400e80270b06 0xc07b808f0002 0x3c0048005000e 0x1c00183c88003)) (q (w 0xdd4349400b801e 0x8400380030126 0x11342df400d801e 0x171a009c1490b86) (w 0x7ea009c0130292 0x400980190062 0x340018009001e 0x7ec1be80070016)))) (q (q (q (w 0x1c00180130032 0x2c0068001001e 0x942a840018012 0x106c02b814d1026) (w 0x9c4008864510f6 0x193c0f086430aea 0xb401a81248017 0x5ac07080bb014e)) (q (w 0x15d400585b9077a 0x1400080070c86 0x190c2ba80270012 0x524002c0070002) (w 0x19341c884e68013 0x14001863f0876 0x190c00485b9077a 0xc01180070002))) (w 0x2b0002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h58 h64 h108 h114 h116 h123 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u114 Z2675 114) 116) 124)
  have u120 := (R u124 (R u116 (R u114 Z2684 114) 116) 124)
  have u100 := (R u124 (R u116 (R u114 Z2687 114) 116) 124)
  have u84 := (R u124 (R u116 (R u114 Z2688 114) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601695 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1336 u122 122),(R u37 (R u21 Z2716 21) 37),Z4016⟩,⟨(R u65 Z434 65),Z1597,(R u124 Z3296 124),(R Z4112 u100 100)⟩,⟨Z594,(R u101 Z1987 101),Z3724,Z594⟩,⟨Z936,Z2367,Z3931,Z936⟩⟩,⟨⟨(R u65 Z65 65),(R Z1393 u123 123),Z2814,Z4036⟩,⟨Z488,Z1723,Z3432,(R Z4134 u115 115)⟩,⟨(R u16 Z683 16),Z2052,Z3827,(R u16 Z683 16)⟩,⟨(R u85 Z1060 85),Z2389,Z3950,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1511 32),(R u124 (R u116 Z3096 116) 124),Z4055⟩,⟨Z507,(R Z1841 u52 52),Z3563,(R Z4163 u120 120)⟩,⟨(R Z773 u80 80),Z2170,Z3885,(R Z773 u80 80)⟩,⟨(R u85 Z1107 85),Z2417,Z3970,(R u85 Z1107 85)⟩⟩,⟨⟨Z286,(R Z1552 u96 96),(R Z3210 u122 122),(R Z4089 u115 115)⟩,⟨Z545,(R u37 Z1907 37),Z3654,Z545⟩,⟨(R u32 (R u16 Z797 16) 32),(R u101 Z2316 101),Z3913,(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 Z1200 32),(R (R Z2483 u80 80) u108 108),(R Z3993 u100 100),(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1340 u122 122),(R u101 (R u85 Z2746 85) 101),(R Z4021 u84 84)⟩,⟨(R u65 Z449 65),(R Z1603 u96 96),Z3318,(R Z4117 u115 115)⟩,⟨(R (R Z614 u80 80) u108 108),(R u101 Z1997 101),Z3758,(R (R Z614 u80 80) u108 108)⟩,⟨Z954,Z2371,(R Z3936 u120 120),Z954⟩⟩,⟨⟨(R u65 Z71 65),(R u124 Z1436 124),(R (R Z2880 u52 52) u64 64),Z4040⟩,⟨Z495,(R u114 Z1757 114),Z3501,Z4139⟩,⟨Z717,(R u121 Z2096 121),Z3832,Z717⟩,⟨(R u85 Z1065 85),Z2398,Z3956,(R u85 Z1065 85)⟩⟩,⟨⟨Z156,(R u32 Z1515 32),(R u121 Z3138 121),Z4060⟩,⟨Z519,(R u37 (R Z1888 u5 5) 37),Z3575,Z519⟩,⟨(R u32 (R u16 Z783 16) 32),(R (R Z2195 u44 44) u59 59),Z3897,(R u32 (R u16 Z783 16) 32)⟩,⟨(R u85 Z1156 85),Z2424,Z3976,(R u85 Z1156 85)⟩⟩,⟨⟨Z333,(R u32 Z1558 32),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4095 u120 120)⟩,⟨Z550,(R u101 Z1933 101),Z3663,Z550⟩,⟨(R u85 (R u65 Z868 65) 85),Z2325,Z3918,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u121 Z1265 121),(R (R Z2487 u80 80) u108 108),Z3997,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2778 u50 50),(R Z4025 u84 84)⟩,⟨Z471,Z1659,Z3328,Z4122⟩,⟨Z645,Z2017,Z3787,Z645⟩,⟨(R (R Z984 u84 84) u115 115),Z2375,Z3941,(R (R Z984 u84 84) u115 115)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1481 85),(R u121 Z2939 121),Z4045⟩,⟨Z499,Z1770,Z3512,(R (R Z4150 u115 115) u120 120)⟩,⟨(R Z721 u80 80),Z2117,Z3868,(R Z721 u80 80)⟩,⟨(R u85 Z1073 85),Z2404,Z3961,(R u85 Z1073 85)⟩⟩,⟨⟨Z160,Z1536,Z3158,(R Z4079 u100 100)⟩,⟨Z531,(R u101 Z1892 101),Z3614,Z531⟩,⟨(R u32 (R u16 Z787 16) 32),(R (R Z2219 u108 108) u123 123),Z3902,(R u32 (R u16 Z787 16) 32)⟩,⟨(R u85 Z1168 85),Z2428,(R Z3981 u84 84),(R u85 Z1168 85)⟩⟩,⟨⟨Z344,(R u32 Z1563 32),Z3247,Z4101⟩,⟨Z556,Z1957,Z3670,Z556⟩,⟨Z894,Z2353,(R Z3922 u84 84),Z894⟩,⟨(R u121 Z1277 121),(R (R u114 Z2592 114) u122 122),(R Z4003 u115 115),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1389 u123 123),Z2806,(R (R Z4030 u84 84) u120 120)⟩,⟨Z478,(R u101 (R u65 Z1698 65) 101),Z3339,Z4128⟩,⟨(R Z666 u69 69),Z2029,Z3816,(R Z666 u69 69)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2380,Z3945,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1493 85),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4051⟩,⟨Z503,(R (R Z1814 u100 100) u115 115),Z3519,Z4158⟩,⟨Z762,(R (R Z2166 u108 108) u122 122),Z3881,Z762⟩,⟨(R u21 Z1081 21),Z2413,Z3965,(R u21 Z1081 21)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1546,(R Z3205 u122 122),Z4083⟩,⟨Z541,(R u101 Z1898 101),Z3632,Z541⟩,⟨(R u16 Z792 16),(R u37 Z2278 37),Z3907,(R u16 Z792 16)⟩,⟨(R u32 Z1191 32),(R (R Z2456 u44 44) u64 64),Z3985,(R u32 Z1191 32)⟩⟩,⟨⟨(R Z403 u80 80),Z1591,(R Z3262 u123 123),(R Z4105 u100 100)⟩,⟨Z564,(R u37 Z1972 37),Z3716,Z564⟩,⟨(R u114 Z927 114),Z2361,Z3927,(R u114 Z927 114)⟩,⟨(R (R Z1309 u25 25) u28 28),(R (R (R Z2618 u49 49) u52 52) u59 59),(R Z4010 u120 120),(R (R Z1309 u25 25) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1337 u122 122),(R u101 (R u85 Z2736 85) 101),(R Z4017 u84 84)⟩,⟨(R u65 Z437 65),Z1598,(R u124 Z3302 124),(R Z4113 u100 100)⟩,⟨Z599,(R u101 Z1988 101),Z3746,Z599⟩,⟨Z944,Z2368,(R Z3933 u115 115),Z944⟩⟩,⟨⟨(R u65 Z68 65),Z1423,Z2815,Z4037⟩,⟨Z489,Z1727,Z3439,Z4135⟩,⟨(R u16 Z687 16),(R (R Z2058 u100 100) u120 120),Z3828,(R u16 Z687 16)⟩,⟨(R u85 Z1061 85),Z2390,Z3951,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1512 32),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z4056⟩,⟨Z512,(R (R Z1842 u44 44) u52 52),Z3564,(R Z4164 u120 120)⟩,⟨(R Z774 u80 80),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3886,(R Z774 u80 80)⟩,⟨(R u85 Z1108 85),Z2418,Z3971,(R u85 Z1108 85)⟩⟩,⟨⟨Z287,Z1553,Z3211,(R Z4090 u115 115)⟩,⟨Z546,(R u37 Z1908 37),Z3656,Z546⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2317 101),(R Z3914 u120 120),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1201,(R (R Z2484 u80 80) u108 108),(R Z3994 u100 100),Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1341,Z2753,(R (R Z4022 u84 84) u100 100)⟩,⟨(R u65 Z450 65),(R u32 (R u16 Z1609 16) 32),Z3325,Z4118⟩,⟨(R Z615 u108 108),(R u101 Z1998 101),Z3763,(R Z615 u108 108)⟩,⟨Z956,Z2372,Z3938,Z956⟩⟩,⟨⟨Z87,(R (R Z1441 u84 84) u96 96),(R (R Z2881 u52 52) u64 64),Z4041⟩,⟨Z496,(R u114 Z1758 114),Z3508,Z4140⟩,⟨(R Z718 u80 80),(R u121 Z2100 121),Z3854,(R Z718 u80 80)⟩,⟨(R u85 Z1066 85),Z2399,(R Z3957 u120 120),(R u85 Z1066 85)⟩⟩,⟨⟨Z157,(R u32 Z1516 32),(R u121 Z3143 121),(R Z4061 u120 120)⟩,⟨Z521,(R u101 Z1889 101),Z3577,Z521⟩,⟨(R u16 Z784 16),(R (R Z2196 u41 41) u59 59),Z3899,(R u16 Z784 16)⟩,⟨(R u85 Z1157 85),Z2425,(R Z3977 u120 120),(R u85 Z1157 85)⟩⟩,⟨⟨Z334,(R u32 Z1559 32),(R (R Z3236 u59 59) u64 64),(R Z4096 u120 120)⟩,⟨Z551,(R u101 Z1934 101),Z3665,Z551⟩,⟨(R u85 (R u65 Z873 65) 85),Z2329,Z3919,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u121 Z1268 121),(R u116 (R u114 Z2579 114) 116),Z3998,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1366 u28 28) u59 59),(R u114 Z2796 114),(R (R Z4027 u84 84) u115 115)⟩,⟨Z472,(R u37 (R u1 Z1666 1) 37),Z3333,Z4123⟩,⟨Z647,Z2023,Z3789,Z647⟩,⟨(R (R Z985 u84 84) u115 115),Z2376,Z3942,(R (R Z985 u84 84) u115 115)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1487 85),(R u121 Z2940 121),(R Z4046 u120 120)⟩,⟨Z500,Z1773,Z3514,(R Z4152 u115 115)⟩,⟨(R Z723 u80 80),(R (R Z2139 u41 41) u44 44),Z3874,(R Z723 u80 80)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2409,Z3962,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z161,Z1543,Z3178,(R Z4080 u100 100)⟩,⟨Z532,(R u101 Z1894 101),Z3617,Z532⟩,⟨(R u32 (R u16 Z789 16) 32),(R (R Z2220 u108 108) u123 123),Z3904,(R u32 (R u16 Z789 16) 32)⟩,⟨(R u85 Z1170 85),Z2430,(R Z3982 u84 84),(R u85 Z1170 85)⟩⟩,⟨⟨Z386,Z1566,(R Z3258 u123 123),Z4102⟩,⟨Z557,Z1958,Z3680,Z557⟩,⟨Z897,Z2356,Z3923,Z897⟩,⟨Z1282,Z2613,(R Z4004 u115 115),Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1390 u123 123),Z2811,(R Z4032 u84 84)⟩,⟨Z480,(R u101 (R u65 Z1703 65) 101),Z3341,(R Z4129 u120 120)⟩,⟨(R Z669 u69 69),Z2030,Z3817,(R Z669 u69 69)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2382,Z3947,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z126 65),Z1496,(R u58 (R u57 Z2952 57) 58),Z4052⟩,⟨Z504,Z1825,Z3521,Z4159⟩,⟨Z767,(R (R Z2167 u108 108) u122 122),Z3882,Z767⟩,⟨(R u21 Z1085 21),Z2414,Z3967,(R u21 Z1085 21)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z1547 u96 96),(R Z3206 u122 122),Z4084⟩,⟨Z542,(R u101 (R Z1904 u69 69) 101),Z3635,Z542⟩,⟨(R u32 (R u16 Z793 16) 32),(R u101 Z2304 101),Z3908,(R u32 (R u16 Z793 16) 32)⟩,⟨(R u32 Z1193 32),Z2463,Z3986,(R u32 Z1193 32)⟩⟩,⟨⟨(R Z404 u80 80),Z1592,(R Z3263 u123 123),(R (R Z4107 u100 100) u115 115)⟩,⟨Z565,Z1983,Z3719,Z565⟩,⟨(R u114 Z928 114),Z2362,(R Z3928 u100 100),(R u114 Z928 114)⟩,⟨Z1325,(R (R Z2619 u52 52) u59 59),Z4013,Z1325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1338 u122 122),(R u101 (R u85 Z2742 85) 101),(R Z4018 u84 84)⟩,⟨(R u65 Z443 65),Z1599,(R (R Z3314 u96 96) u120 120),Z4114⟩,⟨(R Z612 u80 80),(R u101 Z1995 101),Z3752,(R Z612 u80 80)⟩,⟨Z945,Z2369,Z3934,Z945⟩⟩,⟨⟨(R u65 Z69 65),(R u124 Z1424 124),Z2852,(R Z4038 u100 100)⟩,⟨Z491,(R Z1737 u50 50),Z3488,Z4136⟩,⟨Z706,(R (R Z2060 u100 100) u120 120),Z3829,Z706⟩,⟨(R u85 Z1062 85),Z2392,Z3952,(R u85 Z1062 85)⟩⟩,⟨⟨Z139,(R u32 Z1513 32),(R u121 Z3132 121),(R Z4058 u115 115)⟩,⟨Z516,(R (R Z1843 u44 44) u52 52),Z3568,Z4167⟩,⟨(R Z775 u80 80),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3895,(R Z775 u80 80)⟩,⟨(R u85 Z1109 85),Z2420,Z3972,(R u85 Z1109 85)⟩⟩,⟨⟨Z288,(R u32 Z1554 32),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4092⟩,⟨Z547,(R u37 Z1913 37),Z3658,Z547⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z2320 101),Z3916,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u32 Z1202 32),(R Z2485 u80 80),Z3995,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2767,(R Z4023 u84 84)⟩,⟨Z455,(R u32 (R u16 Z1620 16) 32),Z3326,Z4119⟩,⟨(R (R Z616 u80 80) u108 108),(R u101 Z2000 101),Z3784,(R (R Z616 u80 80) u108 108)⟩,⟨Z957,Z2373,Z3939,Z957⟩⟩,⟨⟨(R u1 Z102 1),Z1447,(R (R Z2884 u52 52) u64 64),(R Z4043 u115 115)⟩,⟨Z497,(R Z1760 u100 100),Z3509,(R Z4148 u115 115)⟩,⟨(R Z719 u80 80),(R u121 Z2102 121),Z3861,(R Z719 u80 80)⟩,⟨(R u85 Z1068 85),Z2401,Z3959,(R u85 Z1068 85)⟩⟩,⟨⟨Z158,Z1532,(R u121 Z3144 121),Z4063⟩,⟨Z522,(R u101 Z1890 101),Z3578,Z522⟩,⟨(R u32 (R u16 Z785 16) 32),Z2211,(R Z3900 u84 84),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u85 Z1166 85),Z2426,Z3979,(R u85 Z1166 85)⟩⟩,⟨⟨Z335,(R u32 Z1560 32),(R (R Z3237 u59 59) u61 61),Z4099⟩,⟨Z554,(R u101 Z1936 101),Z3666,Z554⟩,⟨(R u85 (R u65 Z875 65) 85),Z2340,Z3920,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u121 Z1271 121),(R u116 (R u114 Z2580 114) 116),Z3999,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1373,(R u114 Z2797 114),(R Z4028 u84 84)⟩,⟨Z473,(R u37 (R u1 Z1672 1) 37),Z3335,Z4124⟩,⟨Z648,Z2025,Z3791,Z648⟩,⟨(R Z1010 u28 28),Z2377,(R Z3943 u84 84),(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1488 85),(R u121 Z2941 121),Z4048⟩,⟨Z501,Z1785,Z3515,(R Z4153 u115 115)⟩,⟨Z724,Z2152,Z3875,Z724⟩,⟨Z1076,Z2411,(R Z3963 u84 84),Z1076⟩⟩,⟨⟨Z172,Z1544,(R (R Z3182 u61 61) u64 64),Z4081⟩,⟨Z534,(R u101 Z1895 101),Z3619,Z534⟩,⟨(R u16 Z790 16),(R (R Z2221 u108 108) u123 123),Z3905,(R u16 Z790 16)⟩,⟨(R u85 Z1171 85),Z2434,Z3983,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z400 u80 80),Z1571,(R Z3259 u123 123),(R Z4103 u100 100)⟩,⟨Z558,(R u37 Z1960 37),Z3708,Z558⟩,⟨(R Z906 u50 50),Z2358,Z3924,(R Z906 u50 50)⟩,⟨Z1288,(R (R (R Z2615 u49 49) u52 52) u59 59),Z4008,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1391 u123 123),Z2812,(R Z4033 u84 84)⟩,⟨Z481,(R u101 (R u65 Z1704 65) 101),Z3412,Z4131⟩,⟨(R Z670 u69 69),Z2031,Z3823,(R Z670 u69 69)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2385,Z3948,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z127 65),Z1500,(R u58 (R u57 Z2953 57) 58),(R Z4053 u100 100)⟩,⟨Z505,(R (R Z1839 u44 44) u52 52),Z3524,Z4160⟩,⟨Z769,(R Z2168 u122 122),Z3883,Z769⟩,⟨(R u85 Z1103 85),Z2415,Z3968,(R u85 Z1103 85)⟩⟩,⟨⟨Z284,(R Z1549 u96 96),(R Z3207 u122 122),Z4085⟩,⟨Z543,Z1905,Z3652,Z543⟩,⟨(R u32 (R u16 Z794 16) 32),(R u101 Z2311 101),Z3909,(R u32 (R u16 Z794 16) 32)⟩,⟨(R u32 Z1197 32),Z2469,Z3991,(R u32 Z1197 32)⟩⟩,⟨⟨(R Z405 u80 80),Z1595,(R u124 Z3291 124),(R Z4109 u100 100)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1985 101),Z3721,(R (R Z589 u28 28) u44 44)⟩,⟨(R u114 Z929 114),Z2365,Z3929,(R u114 Z929 114)⟩,⟨Z1326,Z2700,Z4014,Z1326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1339 u122 122),(R u101 (R u85 Z2745 85) 101),(R Z4020 u84 84)⟩,⟨(R u65 Z446 65),(R Z1600 u96 96),Z3317,Z4115⟩,⟨(R (R Z613 u80 80) u108 108),(R u101 Z1996 101),Z3756,(R (R Z613 u80 80) u108 108)⟩,⟨Z946,Z2370,Z3935,Z946⟩⟩,⟨⟨(R u65 Z70 65),(R u124 Z1430 124),(R (R Z2855 u115 115) u120 120),Z4039⟩,⟨Z492,(R u114 Z1755 114),Z3491,(R Z4137 u120 120)⟩,⟨Z707,(R u121 Z2093 121),Z3830,Z707⟩,⟨(R u85 Z1064 85),Z2394,(R Z3954 u115 115),(R u85 Z1064 85)⟩⟩,⟨⟨Z141,(R u32 Z1514 32),(R u121 Z3137 121),Z4059⟩,⟨Z518,(R (R Z1844 u44 44) u52 52),Z3572,Z518⟩,⟨(R u32 (R u16 Z780 16) 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3896,(R u32 (R u16 Z780 16) 32)⟩,⟨(R u85 Z1111 85),Z2421,(R Z3974 u115 115),(R u85 Z1111 85)⟩⟩,⟨⟨Z331,(R u32 Z1557 32),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4094⟩,⟨Z548,(R u101 Z1932 101),Z3660,Z548⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2322 101),Z3917,(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z2486 u80 80) u108 108),Z3996,(R (R (R Z1230 u84 84) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2768,(R Z4024 u84 84)⟩,⟨Z459,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3327,(R Z4120 u120 120)⟩,⟨(R (R Z617 u80 80) u108 108),Z2011,Z3786,(R (R Z617 u80 80) u108 108)⟩,⟨Z979,Z2374,Z3940,Z979⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1475 85),(R (R Z2885 u52 52) u64 64),Z4044⟩,⟨Z498,Z1765,Z3510,(R Z4149 u115 115)⟩,⟨(R Z720 u80 80),(R u121 Z2106 121),Z3866,(R Z720 u80 80)⟩,⟨(R u85 Z1069 85),Z2402,Z3960,(R u85 Z1069 85)⟩⟩,⟨⟨Z159,Z1533,Z3155,Z4064⟩,⟨Z528,(R u101 Z1891 101),Z3579,Z528⟩,⟨(R u16 Z786 16),(R (R Z2217 u108 108) u123 123),Z3901,(R u16 Z786 16)⟩,⟨(R u85 Z1167 85),Z2427,Z3980,(R u85 Z1167 85)⟩⟩,⟨⟨Z343,(R u32 Z1562 32),Z3241,Z4100⟩,⟨Z555,(R u101 Z1939 101),Z3668,Z555⟩,⟨Z883,Z2342,Z3921,Z883⟩,⟨(R u121 Z1274 121),(R u116 (R u114 Z2583 114) 116),Z4000,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1375,(R u114 Z2798 114),(R Z4029 u84 84)⟩,⟨Z475,(R u101 (R u65 Z1692 65) 101),Z3337,(R Z4126 u115 115)⟩,⟨Z657,Z2028,Z3792,Z657⟩,⟨(R (R Z1011 u28 28) u52 52),Z2379,Z3944,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1490 85),(R u121 Z2944 121),Z4049⟩,⟨Z502,Z1809,Z3517,(R Z4155 u120 120)⟩,⟨Z761,(R (R Z2164 u108 108) u122 122),Z3880,Z761⟩,⟨(R u21 Z1080 21),Z2412,Z3964,(R u21 Z1080 21)⟩⟩,⟨⟨Z178,Z1545,Z3200,Z4082⟩,⟨Z539,(R u101 Z1896 101),Z3620,Z539⟩,⟨(R u32 (R u16 Z791 16) 32),Z2276,(R Z3906 u100 100),(R u32 (R u16 Z791 16) 32)⟩,⟨Z1182,Z2435,Z3984,Z1182⟩⟩,⟨⟨(R Z401 u80 80),Z1572,(R Z3260 u123 123),(R Z4104 u100 100)⟩,⟨Z560,(R u37 Z1971 37),Z3712,Z560⟩,⟨(R Z908 u50 50),Z2359,Z3926,(R Z908 u50 50)⟩,⟨(R u58 Z1306 58),(R (R (R Z2616 u49 49) u52 52) u59 59),(R Z4009 u120 120),(R u58 Z1306 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1392 u123 123),Z2813,Z4034⟩,⟨Z486,Z1712,Z3428,Z4132⟩,⟨Z671,Z2046,Z3826,Z671⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2388,(R Z3949 u100 100),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1504 32),(R u58 (R u57 Z2956 57) 58),Z4054⟩,⟨Z506,(R Z1840 u44 44),Z3525,Z4161⟩,⟨(R Z772 u80 80),(R (R Z2169 u108 108) u122 122),Z3884,(R Z772 u80 80)⟩,⟨(R u85 Z1104 85),Z2416,(R Z3969 u100 100),(R u85 Z1104 85)⟩⟩,⟨⟨Z285,(R Z1550 u96 96),(R Z3209 u122 122),Z4086⟩,⟨Z544,(R u37 Z1906 37),Z3653,Z544⟩,⟨(R u32 (R u16 Z796 16) 32),(R u101 Z2313 101),(R Z3911 u115 115),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u32 Z1199 32),(R Z2482 u108 108),Z3992,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z408 1),Z1596,Z3293,(R (R Z4110 u100 100) u120 120)⟩,⟨Z593,(R u101 Z1986 101),Z3722,Z593⟩,⟨(R Z930 u84 84),Z2366,Z3930,(R Z930 u84 84)⟩,⟨Z1331,(R u37 (R u21 Z2710 21) 37),Z4015,Z1331⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
