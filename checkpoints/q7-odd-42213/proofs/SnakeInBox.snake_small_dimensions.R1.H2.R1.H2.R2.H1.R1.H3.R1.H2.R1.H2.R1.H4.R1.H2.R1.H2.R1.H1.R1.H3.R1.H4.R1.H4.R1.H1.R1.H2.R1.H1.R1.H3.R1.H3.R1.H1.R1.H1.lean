import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8781650092566125265038) (lf 141304359002337) (lf 9518817198302440767492)) (node (lf 119307280490633) (lf 68725987057749) (lf 548928) (lf 119307280490633)) (node (lf 12819226791) (lf 62129454227529) (lf 12819226791) (lf 12819226791)) (node (lf 1144019321196232862) (lf 2056437) (lf 1144019321196232862) (lf 1144019321196232862))) (node (node (lf 13221798021) (lf 14295916691) (lf 3309867) (lf 13221798021)) (node (lf 122608365609119) (lf 69825498701911) (lf 15033983072) (lf 122608365609119)) (node (lf 1098981675319574692) (lf 1958123) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 46734143692805) (lf 16980549861) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 43432789794823) (lf 9003002018649834291348) (lf 10200875032) (lf 43432789794823)) (node (lf 88521223381137) (lf 123710025212065) (lf 88521223381137) (lf 88521223381137)) (node (lf 4094124083) (lf 1957999) (lf 4094124083) (lf 4094124083)) (node (lf 47834057990151) (lf 8523833403) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 117108257235091) (lf 123709622493385) (lf 548904) (lf 117108257235091)) (node (lf 1433773) (lf 9003074085041039229124) (lf 1433773) (lf 1433773)) (node (lf 139100906021045) (lf 62129856946257) (lf 139100906021045) (lf 139100906021045)) (node (lf 12175328519692063703106) (lf 9445872513900345000124) (lf 12175328519692063703106) (lf 12175328519692063703106)))) (node (node (node (lf 1204359) (lf 53331750363153) (lf 141304291786976) (lf 1204359)) (node (lf 118757524668552) (lf 68725718556701) (lf 14362001472) (lf 118757524668552)) (node (lf 35737416605713) (lf 7584161833) (lf 35737416605713) (lf 35737416605713)) (node (lf 1597507) (lf 2056403) (lf 1597507) (lf 1597507))) (node (node (lf 11208302727) (lf 1744981) (lf 3227973) (lf 11208302727)) (node (lf 53328528793629) (lf 69825364418591) (lf 16107724912) (lf 53328528793629)) (node (lf 1098981675319459988) (lf 68727060930637) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 125908377215173) (lf 16443547829) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 1543675923) (lf 423386199232135190) (lf 139648178307096) (lf 1543675923)) (node (lf 811043) (lf 141302345441489) (lf 811043) (lf 811043)) (node (lf 9224227824150620029082) (lf 69826572574799) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 127008023109831) (lf 16846119099) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 117108525703317) (lf 1008925627905638600) (lf 14362001448) (lf 117108525703317)) (node (lf 7315267629) (lf 1892455) (lf 7315267629) (lf 7315267629)) (node (lf 139100905971869) (lf 508966138500743216) (lf 139100905971869) (lf 139100905971869)) (node (lf 1794255) (lf 2089087) (lf 1794255) (lf 1794255)))) (node (node (node (lf 1089541) (lf 1728595) (lf 3227907) (lf 1089541)) (node (lf 102815008792731) (lf 123709890928797) (lf 876608) (lf 102815008792731)) (node (lf 131953275027628) (lf 131957033582820) (lf 131953275027628) (lf 131953275027628)) (node (lf 811075) (lf 2007157) (lf 811075) (lf 811075))) (node (node (lf 84122371432583) (lf 522468140014665748) (lf 3318163) (lf 84122371432583)) (node (lf 53330676293663) (lf 140202699612375) (lf 15772336214) (lf 53330676293663)) (node (lf 1556646) (lf 139104396091621) (lf 1556646) (lf 1556646)) (node (lf 125907840311429) (lf 974935) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 14161240211) (lf 122060287959250) (lf 13087506460) (lf 14161240211)) (node (lf 125355869642884) (lf 106993846205060452603936802) (lf 125355869642884) (lf 125355869642884)) (node (lf 68723570860061) (lf 110620845065368920025317422) (lf 68723570860061) (lf 68723570860061)) (node (lf 1646665) (lf 563017031416119356) (lf 1646665) (lf 1646665))) (node (node (lf 117110136348821) (lf 14832853147) (lf 876584) (lf 117110136348821)) (node (lf 15906218149) (lf 1071984270166999238) (lf 15906218149) (lf 15906218149)) (node (lf 69823350956063) (lf 9445818464107209818288) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315529805) (lf 572022031244836926) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 11074084997) (lf 6107619411) (lf 3350935) (lf 11074084997)) (node (lf 33537319477275) (lf 1826911) (lf 17046683712) (lf 33537319477275)) (node (lf 1532083) (lf 909419) (lf 1532083) (lf 1532083)) (node (lf 1859779) (lf 8389566565) (lf 1859779) (lf 1859779))) (node (node (lf 110511187435657) (lf 8117540287063797563540) (lf 3187075) (lf 110511187435657)) (node (lf 53330676293649) (lf 53332622934096) (lf 53330676293649) (lf 53330676293649)) (node (lf 532521) (lf 132507057627309) (lf 532521) (lf 532521)) (node (lf 1630279) (lf 8523849851) (lf 1630279) (lf 1630279))) (node (node (lf 46731190509573) (lf 119311441764505) (lf 327715) (lf 46731190509573)) (node (lf 15503515783) (lf 4280113054993776934948) (lf 15503515783) (lf 15503515783)) (node (lf 68723570810909) (lf 140203773452463) (lf 68723570810909) (lf 68723570810909)) (node (lf 7969930299079227113608) (lf 139105067180221) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 10256524826167014998022) (lf 68725987057755) (lf 17046683688) (lf 10256524826167014998022)) (node (lf 7449485359) (lf 62129454243913) (lf 7449485359) (lf 7449485359)) (node (lf 140200551866527) (lf 1007715) (lf 140200551866527) (lf 140200551866527)) (node (lf 6376005711) (lf 1153061709118554334) (lf 6376005711) (lf 6376005711))))) (node (node (node (node (lf 1106053) (lf 1712209) (lf 141304358904033) (lf 1106053)) (node (lf 87971199090824) (lf 53332555767837) (lf 1597504) (lf 87971199090824)) (node (lf 16040452263) (lf 7047258185) (lf 16040452263) (lf 16040452263)) (node (lf 35738356162593) (lf 2007251) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 1105927) (lf 14698602707) (lf 3326251) (lf 1105927)) (node (lf 999887088878043278) (lf 53332690001951) (lf 15302418532) (lf 999887088878043278)) (node (lf 1098981675319574676) (lf 2056427) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 55531042086981) (lf 16980549845) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 927837191354310790) (lf 1761367) (lf 10201071640) (lf 927837191354310790)) (node (lf 123705863938201) (lf 141302345490593) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819341499) (lf 69826572574823) (lf 12819341499) (lf 12819341499)) (node (lf 127008023060679) (lf 17114833147) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 117110136283283) (lf 123709622493337) (lf 1597480) (lf 117110136283283)) (node (lf 1532077) (lf 9003074085041039229092) (lf 1532077) (lf 1532077)) (node (lf 139100906021021) (lf 508967238281003088) (lf 139100906021021) (lf 139100906021021)) (node (lf 1679555) (lf 9445872513899808129212) (lf 1679555) (lf 1679555)))) (node (node (node (lf 1597575) (lf 62127843385361) (lf 3162371) (lf 1597575)) (node (lf 118757994471560) (lf 68725718491165) (lf 15033172032) (lf 118757994471560)) (node (lf 62125695639569) (lf 7047028777) (lf 62125695639569) (lf 62125695639569)) (node (lf 565315) (lf 2056371) (lf 565315) (lf 565315))) (node (node (lf 11208351879) (lf 522468140014780484) (lf 3244363) (lf 11208351879)) (node (lf 35736342749209) (lf 140202833862875) (lf 16913031292) (lf 35736342749209)) (node (lf 12752142502) (lf 68727060930605) (lf 12752142502) (lf 12752142502)) (node (lf 117111478853765) (lf 16443416757) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 3422740499) (lf 531476438915366934) (lf 86871887822876) (lf 3422740499)) (node (lf 1351717) (lf 141302345375905) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 69826572574767) (lf 1548349) (lf 1548349)) (node (lf 127007486173319) (lf 2072701) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 99516071190661) (lf 977398781112287384) (lf 15033172008) (lf 99516071190661)) (node (lf 7315365933) (lf 4353900032388126785574) (lf 7315365933) (lf 7315365933)) (node (lf 139100905906333) (lf 141303419363565) (lf 139100905906333) (lf 139100905906333)) (node (lf 1794243) (lf 572024230805094494) (lf 1794243) (lf 1794243)))) (node (node (node (lf 4630585349) (lf 5839167571) (lf 3252619) (lf 4630585349)) (node (lf 981886983952629915) (lf 139103322218701) (lf 1925184) (lf 981886983952629915)) (node (lf 1466419) (lf 128108541542600) (lf 1466419) (lf 1466419)) (node (lf 1614019) (lf 1024117) (lf 1614019) (lf 1614019))) (node (node (lf 110511187370119) (lf 117112149942421) (lf 3309923) (lf 110511187370119)) (node (lf 53328528777233) (lf 140202699579599) (lf 15772418144) (lf 53328528777233)) (node (lf 12752142502) (lf 132507057823949) (lf 12752142502) (lf 12752142502)) (node (lf 125908377182341) (lf 8523800663) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 945853788618653843) (lf 118761685926086) (lf 10603528222) (lf 945853788618653843)) (node (lf 1368103) (lf 15504023779) (lf 1368103) (lf 1368103)) (node (lf 68723839311917) (lf 140203907735783) (lf 68723839311917) (lf 68723839311917)) (node (lf 468418346611163204) (lf 563017031415988284) (lf 468418346611163204) (lf 468418346611163204))) (node (node (lf 117110136283269) (lf 14967070931) (lf 1925160) (lf 117110136283269)) (node (lf 15906349229) (lf 1071984270166999206) (lf 15906349229) (lf 15906349229)) (node (lf 11732417495893935505438) (lf 1007733) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832771277) (lf 141304358756543) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 11074117765) (lf 5839151123) (lf 3178773) (lf 11074117765)) (node (lf 8117414157133615890572) (lf 53332690034775) (lf 13423370312) (lf 8117414157133615890572)) (node (lf 1466515) (lf 876643) (lf 1466515) (lf 1466515)) (node (lf 1613893) (lf 8389566549) (lf 1613893) (lf 1613893))) (node (node (lf 900799099506311300) (lf 9003002018649834406036) (lf 3219847) (lf 900799099506311300)) (node (lf 88521357631641) (lf 53332622934048) (lf 88521357631641) (lf 88521357631641)) (node (lf 532505) (lf 139104127590605) (lf 532505) (lf 532505)) (node (lf 47834058006599) (lf 8389615707) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 83417800140907063963435012) (lf 123709622509769) (lf 524323) (lf 83417800140907063963435012)) (node (lf 126455515504774) (lf 130307497681061) (lf 126455515504774) (lf 126455515504774)) (node (lf 68723570745373) (lf 9372026984762366017710) (lf 68723570745373) (lf 68723570745373)) (node (lf 8560226109437932765320) (lf 141304224522429) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 1253401) (lf 53332555816989) (lf 12080119860) (lf 1253401)) (node (lf 7449600047) (lf 7047274569) (lf 7449600047) (lf 7449600047)) (node (lf 12819226783) (lf 1007699) (lf 12819226783) (lf 12819226783)) (node (lf 7449747535) (lf 1153061709118554302) (lf 7449747535) (lf 7449747535))))) (node (node (node (node (lf 1204357) (lf 53331750412361) (lf 141304224686305) (lf 1204357)) (node (lf 972865490711117960) (lf 68725987057741) (lf 13422362688) (lf 972865490711117960)) (node (lf 16040583343) (lf 7047258153) (lf 16040583343) (lf 16040583343)) (node (lf 35738221944865) (lf 2007219) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 4764917767) (lf 14430134419) (lf 3178813) (lf 4764917767)) (node (lf 999903581619609742) (lf 69825498701855) (lf 15436636262) (lf 999903581619609742)) (node (lf 1098977826827436180) (lf 1941613) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 55531042021381) (lf 16980549813) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 7674566190327676371080) (lf 52232641470535) (lf 13087473688) (lf 7674566190327676371080)) (node (lf 123705863905425) (lf 123709890896033) (lf 123705863905425) (lf 123705863905425)) (node (lf 16845873339) (lf 62129856897103) (lf 16845873339) (lf 16845873339)) (node (lf 118210990497927) (lf 16980598971) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 86321931657349) (lf 119311307448473) (lf 13422362664) (lf 86321931657349)) (node (lf 128655344124076) (lf 9003056068993060733092) (lf 128655344124076) (lf 128655344124076)) (node (lf 103915996946589) (lf 508967238281003056) (lf 103915996946589) (lf 103915996946589)) (node (lf 1794253) (lf 9335178535360133824700) (lf 1794253) (lf 1794253)))) (node (node (node (lf 1597587) (lf 62128917192721) (lf 3187075) (lf 1597587)) (node (lf 972865490711117960) (lf 139103322218715) (lf 15301640256) (lf 972865490711117960)) (node (lf 62126769446929) (lf 132506789404901) (lf 62126769446929) (lf 62126769446929)) (node (lf 581699) (lf 1728691) (lf 581699) (lf 581699))) (node (node (lf 13356032135) (lf 522468140014780436) (lf 3293515) (lf 13356032135)) (node (lf 53328528793625) (lf 140202833862871) (lf 17047249022) (lf 53328528793625)) (node (lf 1556658) (lf 68726792429645) (lf 1556658) (lf 1556658)) (node (lf 125907571875973) (lf 1040503) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 3025491222364862709779) (lf 531476438915268630) (lf 10469310492) (lf 3025491222364862709779)) (node (lf 125906229502117) (lf 9445746397716005191888) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723839311931) (lf 69826438291535) (lf 68723839311931) (lf 68723839311931)) (node (lf 127008023044231) (lf 68727732019261) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 117108257235077) (lf 4501428942933745877018) (lf 15301640232) (lf 117108257235077)) (node (lf 12684992677) (lf 4353927054535982366758) (lf 12684992677) (lf 12684992677)) (node (lf 1135011022429847708) (lf 132507192107217) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1053962173398220994) (lf 572024230805094462) (lf 1053962173398220994) (lf 1053962173398220994)))) (node (node (node (lf 4630683653) (lf 6107603027) (lf 3293443) (lf 4630683653)) (node (lf 981886983818403986) (lf 8265136760400524181660) (lf 16107044928) (lf 981886983818403986)) (node (lf 1482931) (lf 131957033566408) (lf 1482931) (lf 1482931)) (node (lf 1630403) (lf 958565) (lf 1630403) (lf 1630403))) (node (node (lf 84122371432581) (lf 121510330671253) (lf 3342703) (lf 84122371432581)) (node (lf 53330676293661) (lf 140202699579551) (lf 15772450916) (lf 53330676293661)) (node (lf 532533) (lf 132507057823917) (lf 532533) (lf 532533)) (node (lf 7822338331541218279556) (lf 7986798679) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 1220629) (lf 122060287959238) (lf 10603724830) (lf 1220629)) (node (lf 11745419399) (lf 1876069) (lf 11745419399) (lf 11745419399)) (node (lf 68723839311901) (lf 132507192058063) (lf 68723839311901) (lf 68723839311901)) (node (lf 468418346611163144) (lf 563017030879117372) (lf 468418346611163144) (lf 468418346611163144))) (node (node (lf 47830836371475) (lf 14698569883) (lf 16107044904) (lf 47830836371475)) (node (lf 1433647) (lf 1044962122311188646) (lf 1433647) (lf 1433647)) (node (lf 12819325087) (lf 958547) (lf 12819325087) (lf 12819325087)) (node (lf 14832738501) (lf 140204578824383) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 11074183301) (lf 14430150867) (lf 3211543) (lf 11074183301)) (node (lf 1302559) (lf 69825498701915) (lf 14228676692) (lf 1302559)) (node (lf 1482805) (lf 1007723) (lf 1482805) (lf 1482805)) (node (lf 46734412161093) (lf 8389566517) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 112710479126669) (lf 9002984002601856041108) (lf 9664004112) (lf 112710479126669)) (node (lf 88521357598865) (lf 53332622835744) (lf 88521357598865) (lf 88521357598865)) (node (lf 335897) (lf 139104127590573) (lf 335897) (lf 335897)) (node (lf 56630687899719) (lf 8389615675) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 86321931657363) (lf 123709622509721) (lf 12080021544) (lf 86321931657363)) (node (lf 3837138962656239321096) (lf 130307766132901) (lf 3837138962656239321096) (lf 3837138962656239321096)) (node (lf 95507501207548606221221916) (lf 9372026984762365821102) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8560262142083443769480) (lf 9445872513900345131228) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 88520954912905) (lf 68725718605909) (lf 13087703092) (lf 88520954912905)) (node (lf 11879702695) (lf 7047274537) (lf 11879702695) (lf 11879702695)) (node (lf 17114325167) (lf 811091) (lf 17114325167) (lf 17114325167)) (node (lf 16040714439) (lf 1153061709118423230) (lf 16040714439) (lf 16040714439))))) (node (node (node (node (lf 1597573) (lf 62128917192777) (lf 141304291885280) (lf 1597573)) (node (lf 118757994471572) (lf 68725987057693) (lf 14227767360) (lf 118757994471572)) (node (lf 35737416622097) (lf 7584161865) (lf 35737416622097) (lf 35737416622097)) (node (lf 292768064666468384) (lf 2056419) (lf 292768064666468384) (lf 292768064666468384))) (node (node (lf 2582715319200744800263) (lf 8043744303020015894674) (lf 3309887) (lf 2582715319200744800263)) (node (lf 1318945) (lf 69825364451415) (lf 1597547) (lf 1318945)) (node (lf 9002857884217955877012) (lf 68727060930661) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 97926681115943859833552900) (lf 16443547861) (lf 97926681115943859833552900) (lf 97926681115943859833552900))) (node (node (lf 7674638256168252833928) (lf 531476438915366982) (lf 15771828248) (lf 7674638256168252833928)) (node (lf 1008894837821505680) (lf 141302345474209) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 16845889723) (lf 62129856897071) (lf 16845889723) (lf 16845889723)) (node (lf 127007083520135) (lf 17114816699) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 99516339658901) (lf 123709622395033) (lf 14227767336) (lf 99516339658901)) (node (lf 4094042157) (lf 9003074083391570215076) (lf 4094042157) (lf 4094042157)) (node (lf 139100905971885) (lf 508967238012370992) (lf 139100905971885) (lf 139100905971885)) (node (lf 1695939) (lf 9445872510601273245884) (lf 1695939) (lf 1695939)))) (node (node (node (lf 106662426886276) (lf 132506252353737) (lf 3195139) (lf 106662426886276)) (node (lf 17044376608787) (lf 139103053766869) (lf 15435874368) (lf 17044376608787)) (node (lf 132503030833297) (lf 128108608659657) (lf 132503030833297) (lf 132503030833297)) (node (lf 680003) (lf 1126034062429536434) (lf 680003) (lf 680003))) (node (node (lf 1122313) (lf 522464291522641940) (lf 3342667) (lf 1122313)) (node (lf 53328528793617) (lf 123710025162911) (lf 139652204838996) (lf 53328528793617)) (node (lf 1458342) (lf 68726792429613) (lf 1458342) (lf 1458342)) (node (lf 125908377247941) (lf 974951) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 14161191059) (lf 999917878962176198) (lf 10469507100) (lf 14161191059)) (node (lf 125906229436549) (lf 6913040483) (lf 125906229436549) (lf 125906229436549)) (node (lf 68723570860085) (lf 69826438291503) (lf 68723570860085) (lf 68723570860085)) (node (lf 7896134315035445444742) (lf 563017031416119388) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 117110136316053) (lf 14832853203) (lf 15435874344) (lf 117110136316053)) (node (lf 11611185293) (lf 131407143297191) (lf 11611185293) (lf 11611185293)) (node (lf 1564735) (lf 9445818464107210014896) (lf 1564735) (lf 1564735)) (node (lf 6241787981) (lf 572024230804963390) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 10000343173) (lf 5704933395) (lf 3326211) (lf 10000343173)) (node (lf 1286173) (lf 9298167940976811278492) (lf 16912449600) (lf 1286173)) (node (lf 12550840499) (lf 893035) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 958549) (lf 1728707) (lf 1728707))) (node (node (lf 110511187370117) (lf 9003002018649834406084) (lf 3252619) (lf 110511187370117)) (node (lf 53330676293657) (lf 1843297) (lf 17047576702) (lf 53330676293657)) (node (lf 434217) (lf 139104396091565) (lf 434217) (lf 434217)) (node (lf 8412670172895966150788) (lf 2056315) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 46731190509587) (lf 122060220809414) (lf 13087522846) (lf 46731190509587)) (node (lf 15503581351) (lf 4280131071041755430948) (lf 15503581351) (lf 15503581351)) (node (lf 68723570810925) (lf 132507192058031) (lf 68723570810925) (lf 68723570810925)) (node (lf 8560262142083443769540) (lf 563013732344234044) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 47830836371463) (lf 1810525) (lf 16912449576) (lf 47830836371463)) (node (lf 4228259887) (lf 1908841) (lf 4228259887) (lf 4228259887)) (node (lf 17114325179) (lf 974931) (lf 17114325179) (lf 17114325179)) (node (lf 15906480325) (lf 140203773386943) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 13221666949) (lf 14698586323) (lf 3162411) (lf 13221666949)) (node (lf 34636831121435) (lf 53332690001999) (lf 14362894422) (lf 34636831121435)) (node (lf 846776247694688404) (lf 1941739) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 55531042054213) (lf 7852564565) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 918828892453707908) (lf 9003002017000365523092) (lf 9664200720) (lf 918828892453707908)) (node (lf 123705863954585) (lf 53332488618016) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228358203) (lf 9298240007368015970476) (lf 4228358203) (lf 4228358203)) (node (lf 47833655336967) (lf 8523833435) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 99516071190675) (lf 119311441666201) (lf 524328) (lf 99516071190675)) (node (lf 10994736881380318609442) (lf 130307497435301) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 103916399665309) (lf 1974385) (lf 103916399665309) (lf 103916399665309)) (node (lf 8560262142083443753096) (lf 9445872513900345131196) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 119307817394325) (lf 68725718605853) (lf 139650057355316) (lf 119307817394325)) (node (lf 11879702671) (lf 7584161893) (lf 11879702671) (lf 11879702671)) (node (lf 17114325151) (lf 4501537042519412064306) (lf 17114325151) (lf 17114325151)) (node (lf 16040845519) (lf 141304359002353) (lf 16040845519) (lf 16040845519))))))
set_option maxRecDepth 65536 in
private def p2749055 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a25cc1bd048d 0x4a2018c031006a 0x4b208fc11f070a 0xee41f74129822a) (w 0x12f6109824a8977 0x12fe1e7837b0455 0x13061bb837b07dd 0x130e0198037001d)) (q (w 0x92612683770491 0x9361f3838107c5 0x5f41fd81030265 0x9041c1823886ef) (w 0x906109822c8473 0xf8e02f806b001d 0x22a1f3c3b907a5 0x1bc11d44c5817e))) (q (q (w 0x119c131846a898f 0x132e15a82508993 0x4b2266c0d908dd 0x994243417f82fe) (w 0x70c12944cf890a 0x134e1dc83ea89a3 0x122a118c3970461 0xf7a26ac48504ce)) (q (w 0x71412a44d78786 0x131e1d584c689b3 0xfb226dc2ad09b1 0x107403c44dd875a) (w 0x119c037845c80f3 0x11fc03784ae883b 0x13861d683ee89bf 0x78421084310859)))) (q (q (q (w 0x71400744e381be 0x37c20c8422838b 0x5a41d283e08847 0x139e08a812289cb) (w 0x3920b4c1690245 0x6540e244e982ee 0x13ae16183e0838b 0xfc2210c42101bd)) (q (w 0xe141ee43f18686 0xf7622b800e870b 0x5a608a83a502d1 0xe3a22bc0390109) (w 0x3c419f43c98792 0x392276c2e105ca 0x91a277c16102ce 0x392278c3b30542))) (q (q (w 0x105a0b1c16302d6 0x3b4072416b8832 0x4a4092812302ea 0x4640724417822a) (w 0x84c1d982468833 0x13d61dc83ce89e7 0x13de246819f0909 0x39227cc207057d)) (q (w 0x67c11544fb878e 0x104c208800089fb 0xf2611183c88823 0x104e06b84190259) (w 0x33420cc1150241 0x8b41bd83ce89ff 0x10ae21581e08a03 0x57e0b2815f01c9))))) (q (q (q (q (w 0xf4a281c493089e 0x1416115837b86f6 0xc060cf830103a5 0xb8a283c0ed0245) (w 0x102c0004509867a 0xa0c15d440b881a 0x13ce15084f2881b 0xb92191c32309f5)) (q (w 0xc9c1e744fb8366 0xa8423c450b8732 0xa0c120450d88d2 0x144605482ba8a1f) (w 0x942289c4f70455 0x55c1e84515843a 0x3b40b641578656 0x1466144822c8a2f))) (q (q (w 0x38607080e30301 0x123427b839f045d 0xee414483d28a37 0x48228fc39b0a3b) (w 0x1486071811701a2 0x47a291c02d025d 0x7f41ae45258196 0xd341a784e283fb)) (q (w 0xd3e1be82ea869b 0xbca293c02101a1 0x40406d452985a6 0x94c097812d0a46) (w 0x23400c81248a57 0xc9c1e8452d80d6 0xa400b803a8a5f 0xee0458087025e)))) (q (q (q (w 0x5e0458017010d 0x49409181430a2d 0x21c02f80308a2f 0x4aa018c0c50116) (w 0xe4c1f3453181ae 0x52229ac2770a67 0x66c0ec40918122 0x7661d684ba8337)) (q (w 0x9540278523001d 0x4f422144bb84a2 0x84c1c9822c8a6f 0xeb41f845398512) (w 0x14ee08a812e87e3 0x76415485190895 0x146229ec3970426 0xec425e453f872e))) (q (q (w 0x1506037823c897b 0x15022a1c29903b1 0x22a2c3ab043a 0xab412a416b82d6) (w 0x82e10583688a8f 0x3922a4c0d9025d 0x50c0c0454b81de 0x13a60be84e88a9b)) (q (w 0xea400cc01901a1 0x153e091811f0112 0x15461d480cf0249 0x4ba1bbc3c306ed) (w 0x40608a81290202 0x3922a9c0e10251 0xf7c1e285558202 0x4842a980d10662)))))) (q (q (q (q (q (w 0x8040f64553822a 0xa4c14682c50582 0x6041ad814707c2 0x40429180d90056) (w 0x80608a8129025e 0x5b60b681430251 0x59c149c1610aa9 0x4a4080854c858b)) (q (w 0x148c129848886b7 0x153c02a83e30a7a 0x3b424982928a9b 0x5b408a8123024a) (w 0x48c09280ed0186 0x9dc120416d822a 0x13bc2a982008527 0x4e424984830202))) (q (q (w 0x71c0ee420187d2 0x121424a848f041e 0xbdc185830905fa 0xa640b781d883bb) (w 0x14e424484bb0252 0xf8c2438201092e 0x5b402a806b00de 0x113c05f81150906)) (q (w 0x15320b6c1390186 0x5bc07081810286 0x4a40808497090e 0x5b41c183a50756) (w 0x4e408a848307d2 0x4920b6c0c3017e 0x14e424b42018a0e 0x121c2278167041f)))) (q (q (q (w 0x3c426b820e85fb 0x151c24482fd0242 0x1bc1f184870a46 0x113c241820100aa) (w 0x4a427481150186 0x42c1b342fd8926 0xd041a98203092a 0xaac13883f9059a)) (q (w 0x144c26180530126 0x113c14484830426 0x942029c48d060a 0x14c06d4093855a) (w 0xc421f80890052 0x24c24484970906 0x14c02a853880a7 0x125c24380930912))) (q (q (w 0xe441d283a90756 0x5dc17e83810706 0x1264094812f0202 0x2fc061844f02da) (w 0xea029c139022a 0x21c045805f0986 0x120c08a803100a6 0x3842a7403b8272)) (q (w 0x21c05f812906b6 0x24e1f48053822a 0xc94085834306c9 0x51c20283e5092a) (w 0x14f41ad8181092e 0x13140ee848f058e 0x5bc01480d90116 0x454094812f0202))))) (q (q (q (q (w 0x121c033805507d2 0xe94107416d80de 0xf8c227848702da 0x24c02a806700de) (w 0x24e2418031087e 0x12ec01482c30115 0x4bc029806b07c6 0x4541f480930912)) (q (w 0x52c29240538906 0xc9c1eb80dd0127 0x113c24684870512 0x30c01783a90756) (w 0xe4c04380890402 0x14e424440dd8612 0x1bc25d844f090e 0x37402a806700d6))) (q (q (w 0x13a41f980d30216 0xc4094812f087e 0x10042018497092a 0x120c24980530932) (w 0xc601d8139022a 0x48a01dc145071d 0x124c08a83a5058a 0x52c28f850280a7)) (q (w 0x5d42a5809a81bb 0xaa422784550186 0x8ac0ec82770512 0xea409484f702de) (w 0x40406e8123023e 0x124c08a8053092e 0x9742448213072e 0xc41338263090e)))) (q (q (q (w 0x10fc085820a80a7 0x1254088803f008e 0xb2420283250676 0x3941e283e107ca) (w 0x9dc2778121019a 0xe94116851b0202 0x84c1cb8493022a 0x121c12e84890616)) (q (w 0x99c15b84d504c6 0x1ac033807f00aa 0x83c01880530102 0x14c02a8067089e) (w 0x9742448263090e 0x13a4094403f8062 0x48426b80f100a7 0xe94040c37709de))) (q (q (w 0xbaa06ec1150802 0x3bc08f410b859e 0x113c28180c30136 0x13dc11582770512) (w 0xe5c13382010752 0x122413184870426 0x1464227411184ba 0x13a4088805500ce)) (q (w 0x37424b81290202 0xe5c109803f0932 0x98c24984870912 0xc6018811504ba) (w 0x48c080841706b5 0x4e4018403f822a 0xddc27740318a6e 0xd0c1764111822a))))))) (q (q (q (q (q (q (w 0xc20b6c3b3037a 0x46409640318272 0x4dc09c847a8233 0x4540bf40318062) (w 0x6c07780d082ef 0x3be0ca81ce8037 0x6da0bfc197044d 0x64c0da41b78326)) (q (w 0x73e190835c836b 0x15120eec31f067d 0xc840fe420f84b2 0x69e0c581a683fb) (w 0xb42113c31906a1 0x96c26d42718636 0xaa61d0850884b7 0x1502155c3a709f5))) (q (q (w 0xed425c42c38756 0x5b617c816c8593 0x105a167c3190699 0x105400042d18202) (w 0x6207800085d7 0x78206fc41f01bd 0x10bc0f042ed885a 0x9c6219827083c3)) (q (w 0x206fc43901bd 0x10dc21440018876 0xbae21882ea85f3 0x3a176c43105d9) (w 0x65c00741e783ce 0x64e0c9800e832f 0x3a17ec4a7001d 0x65400741898312)))) (q (q (q (w 0x6660cc800e832b 0x3a0f1c1e3001d 0x118c00741eb83d6 0xc26251800e860b) (w 0x3a185c49b001d 0x120c007431f893a 0xcfe255800e8643 0x3a1a6c4ad001d)) (q (w 0x127c00743518952 0xe06252800e86bb 0x3a1dac445001d 0x11f400743e38942) (w 0x3e228800e87f3 0x7b2006c00d03d9 0x2c0f64007800e 0x32606482708017))) (q (q (w 0x620f6c4130261 0x14ba00cc1250402 0x13a409642718732 0x86c0df84108807) (w 0x82a0dfc24b0492 0x74090420b860e 0x9262908117003b 0x6e08f801b0135)) (q (w 0xe6416b8379079d 0x47c06582d88137 0x8c4115805506fa 0xa6412b40cb873e) (w 0xb5e1e183fc8497 0x92608b82490245 0x94a16cc3bf04d9 0x45c04843798712))))) (q (q (q (q (w 0x9ec14e82ba8123 0x2c0068320822f 0x2c1a6427b800e 0x9c214ec4b7000e) (w 0x10940ae437d8772 0xe261de83d282bb 0x3de07b80f907d9 0xe221dfc0e707ad)) (q (w 0xad424c414d829a 0x814215438988aa 0xc7418c83ea87db 0x42e1d7810a863b) (w 0xc221d7c0210325 0xff6003800d0016 0x9ea074c0e9077d 0x43c1b8427b8926))) (q (q (w 0x59c19b84d6821f 0x10d41134371874a 0xd5c06b82f2844f 0xdc61ff8370877f) (w 0x34003800b06b9 0x5d4072440f8962 0x10561e283de8827 0x394277833707bd)) (q (w 0x105e15282ba866f 0xa7625b800d0539 0x141220fc1b904ad 0x3a065c0cb0296) (w 0xf3a212c07100e6 0x70c12a44298776 0x10960318424885b 0x14c200ec01d0245)))) (q (q (q (w 0x57c091442f82f6 0x68c25f407180e2 0x32a0d1c399065a 0xcc18240cb8732) (w 0xcb6043808b00be 0x232218c13508bd 0xcb4219c03700d6 0x10d629c8468865b)) (q (w 0x99c218832d08b9 0x10de0b78128865b 0x10403b81c1004d 0x22417582ed005e) (w 0x15402b84210776 0x14e40a683d3034a 0xa240aa81a30a0a 0x9e238846108b2))) (q (q (w 0x9c23484d10a55 0x41c133812f01a6 0x55421b81870212 0xeac23b846d08ce) (w 0xe0c1c883a50752 0x1134062843d08be 0x29c05f84530186 0x96c21a4027822a)) (q (w 0x107402f806b060a 0x11cc201820100aa 0x113422e8027022a 0x147420e402f8186) (w 0x5540178479007e 0x113422f84730726 0xbe22e80270186 0x77a020c2c109d5)))))) (q (q (q (q (q (w 0xf9416582df05ba 0x954234829307c2 0x9240a385230082 0x60420c8397060a) (w 0x1f420e805f00d6 0x404096835b00aa 0x9c08a8473007e 0xfa4017847708ba)) (q (w 0x202020c267017e 0x11dc02084790802 0x117408a8027005e 0x11cc196845f026a) (w 0x100c07884d6804f 0xe9420c81150802 0x11d4086820a805f 0xc9407880d10662))) (q (q (w 0x4040c0812c8083 0xf7a02bc115078a 0x82a020c3a50082 0x11d41f2810d064a) (w 0x15c0208405058e 0x11cc20c801d005e 0x10f405f83a5022a 0x11cc162845f018a)) (q (w 0xb6c0bf838e805f 0xf8402f8249051a 0xfc0c0841907be 0x11cc080812d06b6) (w 0x10602b83a5022a 0x11d406c816d08dd 0x7402f8405060a 0xd6c01f804101a6)))) (q (q (q (w 0x4542398229025e 0x11e4121809d074a 0x132420e80868083 0x17c014830480af) (w 0x4bc01f852d0116 0x1f608a847304ba 0x11b405280cd0825 0xbec123810b0532)) (q (w 0x13bc2378419037a 0x34c06a80d90056 0x17c03583050a76 0x15c10983a508e6) (w 0xb4415b811d005e 0x11a4239804108a6 0xbc02b83a500fa 0x9c23282b7023a))) (q (q (w 0xe9403e84690766 0x11e40138465005e 0x1172017c47301ba 0xbe01780418862) (w 0x100a02bc19f0195 0xea429f80550402 0x14cc23c805708da 0xa241cd847306f6)) (q (w 0x145c094407d822a 0x2761d481150103 0x17c03585490609 0xc0c237846d013a) (w 0x117408a807d05f6 0x5540138465026a 0x11dc061844d08be 0xeac04040a5805e))))) (q (q (q (q (w 0x4d422e841d022a 0x119c01780c308be 0xbec2664081814a 0xeac00c808c814b) (w 0x2fe22e8467083a 0x30e2268067010d 0x55406140c580fa 0x117408a80bf018a)) (q (w 0x2fe232846d0606 0x6c061c10102bd 0x9dc1448055089a 0x67c10980cb045e) (w 0x2fc12e84c908d2 0xadc239846d0606 0x6e22e839308ca 0x11cc03380c30245))) (q (q (w 0x2fe22e83a9022a 0xc1417d854908dd 0x107402f806b00fa 0x2fc2268155013a) (w 0x4d422e81150036 0xbc23b802708ca 0x22200dc45f0102 0x11a2013c12f0052)) (q (w 0xbe14c82a304a2 0x81c15e40818422 0x2fe0198196813b 0x114c061c02f0575) (w 0xa0404380a70176 0x11ac1c183a508ee 0x10c422e80670036 0x22408a8018818b)))) (q (q (q (w 0x314218845d00ce 0x105c23c40c588ce 0x80423b80530502 0x2ec229811502d2) (w 0x11ac23980b9010e 0x117c03384670036 0x10c422e80c50752 0x10f40608086818b)) (q (w 0x10c422e8067018a 0xbc1128468818b 0x204206402f8546 0x36c0138055045a) (w 0xa0c097839705d2 0x31c01a80888103 0x103200bc01700d6 0xbe05a8305005e))) (q (q (w 0x40406c808108dd 0x5c0178115025e 0x11ac22680b508a6 0xb440358304802f) (w 0x14341288383044a 0x10340bb84730532 0xaec12a850c805f 0xa4016808b0142)) (q (w 0x5dc096812f005e 0x117400b8283022a 0x11ac05a84670862 0x117c062844d0036) (w 0x117423982c4802f 0xb7c293402d8862 0xe341ef82c301e2 0xb4091811f0716)))))))) (q (q (q (q (q (q (q (w 0x117400b83ab00de 0x1bc273402f8862 0x10c422e80170756 0x49401383ae806b) (w 0x131c11c838d0442 0xbc01a83db004f 0x117400b83ab00de 0x2c422f402f8862)) (q (w 0x30a050c2bb0103 0x87426584530102 0x20600d846b002e 0x30e151817708a5) (w 0x10c422e801b08d6 0x10c40bb845c818b 0x31c0508452818f 0x11ac0408469018a))) (q (q (w 0xf9c23c40818036 0x11dc1c9814b0102 0x9dc013402f805e 0x117400b83ab00de) (w 0xbc01a40178862 0x30c2864017802e 0xbe15d846a804f 0xa0c23b81690899)) (q (w 0x5c13284670502 0x34201ac01b08d6 0x29c01740818402 0x9e0138468805f) (w 0xe421e80b90575 0x117c013802f0106 0x11ac00b825f006a 0x143c22640278036)))) (q (q (q (w 0x11ac013805500ce 0x99423383970036 0x9e00b825f08d2 0x102017c0a70575) (w 0xeac0914027804e 0x34c1a782c8806b 0xec40ec816f0262 0xb8a020c1bd05f6)) (q (w 0x48a050c335019a 0x4d422e8115074a 0xaec108824a8173 0xa0c05a8523045a) (w 0x11341cb8269060a 0x1074037806b022a 0x117402a806700be 0x6c23581350172))) (q (q (w 0x5e22f8027002e 0x13f205cc2a30579 0xb400b40c3873e 0xea416982e2802f) (w 0xc0c17d846d08de 0x1f407980ed05ee 0x57c0a1844d01ca 0x1f2016c4730296)) (q (w 0x11341828155014a 0x48c00e806700be 0xc0c02b401d822a 0x741d4846d00af) (w 0x145a00ec281005a 0x119c20e83ab00e2 0x404094812f003a 0x45423b845f08e6))))) (q (q (q (q (w 0x9c232813508ba 0x6c235845f002e 0x6e09d845e802f 0x110200ec16509fd) (w 0x137200bc0170036 0x634278401b8772 0x6a411e4027831e 0x1f605e8456805b)) (q (w 0x29611d81f50479 0x1052016c3a70059 0x88401640c58662 0x31e11284d0805b) (w 0x4ba065c13908c1 0x32c24040d38236 0xb6030802c8197 0x492030c0330115))) (q (q (w 0x492045c06f0756 0x24206ac1150752 0x19418f409182f2 0x8d40db405d80ba) (w 0x341da4065803e 0x37622380070016 0x952076c06b0401 0x1ac2a8410784ba)) (q (w 0x52c29a823e8213 0x42e1d5806f0246 0x43622c813908b5 0x90208ec0d70a51) (w 0xa94288411f872e 0x4c606682a8824b 0xfaa0a6c1f70369 0x3220aac3b90542)))) (q (q (q (w 0x7d403240c98322 0xb6132802c80cb 0x72063c25f018d 0xe84062401d8752) (w 0x1c61d58070818b 0xcda0b2c37506f5 0x4e400b416d874a 0x5561d9815482f3)) (q (w 0xe3a0c0c4b507f9 0x88c12b41878786 0x102c20d805a831b 0x17c043405b821a) (w 0xeac040808a810f 0xa0415c408180de 0x67e1568256831f 0x68e15e81ef0575))) (q (q (w 0x20d2c10d059d 0x4340b54001821a 0x6de086841082d7 0x37a0e0c10d0845) (w 0x4340df40df821a 0x43608684e2837f 0xf8a0efc20706cd 0x12cc00680070016)) (q (w 0x5ae0b581e083df 0xe120f0c22504a1 0x7e41b141f78716 0x1e20fcc34907d6) (w 0xa6c21540018002 0x6740b54079853e 0x1b4132823882d7 0x1cc11f406d8356)))))) (q (q (q (q (q (w 0xcac08640738756 0x6ae0188016833b 0x432040c1150101 0xee41e8420b868e) (w 0x81c15082b88423 0x15e14080568443 0xf42020c2a10081 0x20a0a7c3bd029e)) (q (w 0x3ac1b440838032 0x8be12c8514844b 0xf4211ac1790925 0x4f400b423b865e) (w 0x8ee0a9823a847b 0x5a2029c23500a5 0x125c227816980ce 0x110a125c47b0483))) (q (q (w 0xa0c14082418482 0x5e4245823d08f6 0x90423d425b8062 0x47e12d811e8483) (w 0x122a12dc0d905e9 0x9a6018826782f2 0x103402c80a90001 0xfba000c0490196)) (q (w 0x90202cc3c1027e 0x16c00a822b0502 0x4dc08f80010092 0x12f4123802502f2) (w 0x84c1d8839704d2 0x322000c23d0196 0x560dd81bd05da 0x132012c23509d1)))) (q (q (q (w 0x1152026c08f00ea 0x16e23d849902ee 0x9a415182a102f2 0x392000c1370002) (w 0x8d40f64075846a 0x32611a82d0811f 0x57a072c23502c5 0x8d4276411f846a)) (q (w 0x58e11a84ee82bf 0x44201fc235007d 0x8d42014111846a 0x1e11a800682ef) (w 0x32005c2350015 0x8d40b6400d846a 0x1c611a807082db 0xc9c04d809307ad))) (q (q (w 0x26e06f815c8127 0x26a061c0c30909 0x400b40df877a 0x2ee05d84548003) (w 0x5760bd817500e9 0x1c006800b001d 0x5ee1dd826c82eb 0x5aa0a4c14900e9)) (q (w 0xd2c1b2416b8342 0x6ee07880748343 0x3ec04dc0eb0135 0x7b61ab82f2837b) (w 0x24603a83230121 0x2320fac1f50369 0x534171402f805e 0x3dc0d0408d85ca))))) (q (q (q (q (w 0xb8c00f814c81ef 0xca40ce414d85ca 0x6862918194833b 0xf0c1fd81ff05ad) (w 0x5ae0c5816a83ff 0x62e0d680cf05c9 0xc2a0d6c137002d 0x84e00680070016)) (q (w 0x4bc02f80d90641 0xa72091c1150246 0xdba115c35306aa 0x1d207ec10301fa) (w 0x8d61c383c5077e 0x82a123c15d011d 0x9d40bf420b868a 0x1a402e405180a2))) (q (q (w 0x636158818c80bb 0x134a084c1150211 0xe4c27a4269875a 0x62e1d4818a84db) (w 0x1320abc39d02ad 0x47c048404d8436 0x560c880148123 0x82a08fc3170339)) (q (w 0xe5404941918632 0x5618d80148127 0x6ea049c2ff0125 0x44409084d70492) (w 0x4861d2811506ee 0xb62041c1150105 0x64a0cec2a70432 0x6cc0d7800b001a)))) (q (q (q (w 0x6dc03b81be835f 0xaf408b83ec80ef 0x70411341178346 0x4ae1c6812a8347) (w 0x1320d9c13b0769 0x1dc0df80490096 0x2a404081170022 0xf2c03d824108aa)) (q (w 0x10fa008c0270542 0x29c05e82bd0412 0x9e1d1806f0106 0x8e2024c1ad08f5) (w 0x1262025c06f099e 0x42026c47b0242 0xba008c2a1004e 0x4402584cf04ee))) (q (q (w 0x1bc04580190042 0x124422181150102 0x4f402682a10092 0xe8c00081ad002e) (w 0x7fa008c1790762 0x44423d4019804a 0x9ea013c1ad0932 0x135c19d833d0032)) (q (w 0xe8c1e183e1051e 0x4624c8011004e 0x110c00cc06f007d 0xe8c0d6813d08f6) (w 0x5e4008801707d2 0x9e037823e8023 0x62008c01104cd 0xe8c09e844307fe))))))) (q (q (q (q (q (q (w 0xadc008847b002e 0x11ea00cc1ad02f2 0x1260d6802f82f2 0x102408a820100a5) (w 0x641d1804900de 0x4f422182b70022 0x1252008c179002e 0x4c0d34019813a)) (q (w 0x122a009c1d503a6 0x460d581790022 0x1242024c4df0891 0x4244404b82f2) (w 0x1de0bc8488809b 0x1ee0088001063d 0x2061ea837307ad 0x6624280190915))) (q (q (w 0x20e04080df079d 0x2f61de83bb023d 0x28a00dc1710035 0x5640074095812a) (w 0x37e09d83208147 0x1402088c2790851 0xed208bc2810726 0x59429f4121827a)) (q (w 0x97412941658512 0x9740d941a781ba 0x6ce0cb8195049e 0xabc1ee80ab034d) (w 0x79c0ca81eb0366 0xfe2055c19703c6 0xedc13b84e5026a 0x76419f84e10572)))) (q (q (q (w 0xd34204830b040e 0x94c14c82b504be 0x7bc0cb819504ae 0xd7c0f581e303ce) (w 0x2d406e83dd02ea 0x2ac0f780b70162 0x2ae0f181e703d6 0x7dc126842f01c9)) (q (w 0xd0c192833f0702 0x77c1b482770502 0xc2c10383070572 0x96412f831f0812) (w 0x2dc05a80dd02ea 0x94c14c82af03de 0xd340b883dd04ae 0x79c0ca81eb06be))) (q (q (w 0x2ac0c1819703c6 0xf7415a82568157 0x67c0f740b78162 0x6540f580ab016e) (w 0x2ae0cb81e303ce 0x97c0f7809d0615 0x4ec06e80ab04ba 0xa640f581e703c6)) (q (w 0x65c0ca825304ae 0x78c0f581e704f6 0xbc408181ce813b 0x4dc18240ab85ea) (w 0xa1c212823e816f 0x48206ec3ab04ee 0xc140cb81930586 0x482081c001063e))))) (q (q (q (q (w 0x79c0f5821304ca 0xfe4081830503c6 0x103c000831f016e 0x7ac0f181e7013a) (w 0x56c07b810c8207 0x3de145827f02a2 0xbc206fc0df0769 0x17411c4171862a)) (q (w 0x9fc0f7817504c6 0xfe20c1c27704f2 0x8dc16182910146 0xa6c15c419f84c6) (w 0xe9c0cf81ef040e 0x60c28583d30302 0xe4c0cb81930776 0x1ec19f8001063e))) (q (q (w 0x78c0f3809d081e 0x60e06f810303d6 0x1d406681ad07f1 0xe3c08f83c701ea) (w 0x541bf81130282 0xb9c17c8013048a 0xd3414f8079074e 0xae40c083250652)) (q (w 0x142c1e983cf0442 0x64c0c482fd0332 0x418f8393032e 0xec403d833f060e) (w 0x78c0f3809d081e 0x40c103818303d6 0x6440b883808027 0xc9c1b1814f0682)))) (q (q (q (w 0x17411f83a70612 0xa1c1fc817502ae 0x4c13b828501ba 0x6240cc835f040e) (w 0x7440cb81950326 0xc1c000831f0726 0x274207807b067e 0x40c0f581e303ce)) (q (w 0x9c2009c18301be 0x1a4184800f02b2 0xcfc11b8239074e 0x98c16183f900f6) (w 0x37c0cb801303de 0x2742078001063e 0x64c0f581e303ce 0xa4405183d2801f))) (q (q (w 0xb0c1fc800f04ee 0x64c00981ef04c6 0x418f8393032e 0x274207807b067e) (w 0x37c0f581e303ce 0x4e09a827a801f 0x3a407c81850105 0x561e6836306d2)) (q (w 0x3d417380cd0121 0xc9419380bd0302 0xa8c1ee80150102 0xafc15c8097053e) (w 0x98c0f78297040e 0xeac161806f047e 0xbf40cc80b707f2 0xe4c0cb81930312)))))) (q (q (q (q (q (w 0x40c1838001063e 0x3c1dc834d01be 0x274207807b067e 0x3e0f581e303ce) (w 0xfe200ac3ab004d 0x3c13b80150026 0x103c000831f01be 0x79c0f18197013a)) (q (w 0x9c2007c1eb0326 0xee413681f901ee 0x1bc01a4013864e 0x9e19982e0802b) (w 0xfa01ac13b0931 0x4d423f80490756 0xd624c8035095e 0x1261f2836b07c1))) (q (q (w 0x2fa02ec1050265 0x6f41344079806e 0x764299813f079e 0x54c0b9407b8772) (w 0x134c07d8059021a 0xbb421383b907de 0x20e1c982108103 0x14c02f80cd01a9)) (q (w 0x28e1cc81108123 0x106205bc1c704b5 0xb4c06682e301e6 0x23a05ec30f0752) (w 0xe3c02784e70286 0x51c04740bf822a 0x472047c075017e 0x23c02ec0d700ba)))) (q (q (q (w 0x62c19f83a9022a 0x2f418782d3016e 0x33405e808c811f 0x139a046c3a905a6) (w 0xea402781290286 0xe3c0a38128809f 0xea408a82d3009e 0x49c031808c809f)) (q (w 0x1d406682e301e6 0xea408a82d301ae 0x1629d804f000a 0x33417180f3024d) (w 0x5342a8404f8752 0x18e1d480cf0316 0xbd405580d903cd 0x45416980630342))) (q (q (w 0x13cc1f140ab800a 0x2f618f835d069a 0x49c03a817f0075 0x3bc0a6833503d2) (w 0xc067818b05c6 0x152405e403b8752 0x1408a82d300c6 0x1240fa82e0817b)) (q (w 0x73c0b18331046a 0xbd417981cb00ba 0xea408a80b701b2 0xb82024c2d30262) (w 0x2ac02483310326 0xea408a82d300c6 0x6c1ee4049800a 0x18c19f8321069a))))) (q (q (q (q (w 0x2f40dc82f501b2 0x124002811505a6 0x2ae0aa83e28037 0x6c031808d048d) (w 0x1d200dc11505a6 0x13c09381dd02c2 0xb94171814d0362 0x654067818b0076)) (q (w 0xbcc178811d01b2 0x141d4811505a6 0x1440b181488077 0x61c1e18359004a) (w 0x45416981310092 0x6d2024c03b0752 0xb8c06783af016e 0x5fc0f281dd02be))) (q (q (w 0x4541698323071e 0xd4c02480050752 0x2dc0c940518076 0x13c172801f029a) (w 0xea408a82d3019a 0x148c17a4063800a 0x23608a82d301b2 0x23418f800106b9)) (q (w 0x9bc166408d800a 0xdb41c7800704e6 0x7740a2835506d6 0x6c4093801b04d6) (w 0x62c17282e3029a 0x1440468109019e 0xea408a82d300ea 0x18c024803b0682)))) (q (q (q (w 0x28200dc11500ba 0x9c005403b8752 0x51c1c7821f035e 0x45417780ef0266) (w 0xefc01d80750752 0x9e1aa801b05a6 0xee17282ab0325 0xcc419f810b0241)) (q (w 0xd4c1148035075e 0xec0678197060a 0x1401382f501b2 0x6c16983a9022a) (w 0x36401d83af05c2 0xea4169802705ea 0xea013c01b000a 0xbc406c8195019e))) (q (q (w 0x141d482d305e6 0x3c1a840498036 0xea401d80cf001f 0x13c11982e480a3) (w 0xfd4012838f019a 0xbd402e813303fa 0x454169805101b2 0x12400d80050752)) (q (w 0x75c13080aa809f 0xb84198836d011e 0x6a401a819506ba 0x9c1a980b70316) (w 0x8a40248341009e 0x141d482d30036 0xc1410781208037 0x1401d80cf075e))))))))) (q (q (q (q (q (q (q (w 0x9e1d482d30036 0x77201dc1cd04b5 0xb8c003816106aa 0x7c1d781b1024e) (w 0x7e1d482d30326 0x9b414081ab07c5 0xd441158331067e 0xc9404e831f03c6)) (q (w 0x7c17282e1019e 0x35c03180750792 0xea408a82f505e2 0x6c01d8027000a) (w 0xf640ee401f85a6 0x1d41c780d703da 0x49c00383c90446 0xb94171814d0362))) (q (q (w 0x4540318195019e 0xec01380050752 0x7c0e481c305a6 0x5e422140058036) (w 0x7e09c84948037 0x4540848549001d 0xfa002c005061a 0x9e08a820102ee)) (q (w 0x24401f805f0009 0x5e411e8443000a 0x9f40bd40058752 0x4fc04d403b842a) (w 0xc640d14049862e 0x4e17f8012809f 0x10a028c31d0101 0x10e023804501fe)))) (q (q (q (w 0x121a022c007001d 0x7ec0274047809a 0xae40d280fb06c2 0x2e2027c1d904d2) (w 0x10b202ec20d015e 0x97c03e406384be 0x2060bc849680fb 0x454035805f0341)) (q (w 0x85410b816a811b 0x1ea047c231045a 0x67415d85330132 0x8ea03dc2a104f2) (w 0x1241e940918732 0x1261dc839304da 0xa1415c81f1079d 0x26e1c180268133))) (q (q (w 0x22a04ec207031d 0x27c01d408b822a 0x16415d8099009e 0x3ac1dc82a503b2) (w 0xa041d6839704da 0x27e0b6802e8077 0x1ec1368099009d 0xe4c299815b02a2)) (q (w 0x112027c2870772 0x14ca022c00d0016 0xfc201dc2810076 0x19c017407b8532) (w 0x286094802e80cf 0xba037c06f005d 0x1ac017405f80be 0x2ae1d2802e80d7))))) (q (q (q (q (w 0xba05bc3ab005d 0x45401740b98752 0x2fe0b0802e817b 0xba066c0cd005d) (w 0x106401740cf82ce 0x326064802e81ab 0xba06bc2c3005d 0x58c01740d98402)) (q (w 0xfe01f802e81bb 0xba029c053005d 0x154401740df8202 0x3ae1b8802e81d3) (w 0xba038c071005d 0x7401740ef8866 0x3b6076802e803b 0xba043c087005d))) (q (q (w 0x424017407380e6 0x15e02b802e81e7 0xba07ac169005d 0x24c01740f78a76) (w 0x3e6091802e8127 0xba00ac015005d 0x140174027804e 0x236046802e800b)) (q (w 0xba045c08b005d 0x4e4243402f8136 0x1d608c80748137 0x216019825f0109) (w 0x1e4132806f0111 0x35a016c1ad005a 0x6a40168265035a 0x6e11e801a805b)))) (q (q (q (w 0x23a027c2a1009d 0xbc12b4079840a 0xc00480bd0342 0x2605b803e8007) (w 0xbe05a80b10895 0xfe15882b30089 0xc82009c3ad0025 0x121a022c0170272)) (q (w 0xb62468485005a 0x36a00ac0bd0029 0x46c069812d02fa 0xdc0198045018e) (w 0x136406d40338112 0x22603580e8806f 0x1c005800d0089 0xf94072844e800f))) (q (q (w 0x125427c82770506 0x107a005c487090a 0x81c18082990706 0x125424680190016) (w 0x9a005c487090a 0x5e4023400d80be 0x23e07382248033 0x1232058c055022d)) (q (w 0x2c404940b580ae 0x76a049c281064e 0xa54032800b03e6 0xa40c6831107ca) (w 0x3c0d080cd01e2 0x3b406c80d501f2 0x37c054812f019e 0x16c05e80f500a6)))))) (q (q (q (q (q (w 0x4e4006848b0496 0x2ac1e1801707d2 0x14da005c1ad0102 0x2c00d400f82f2) (w 0xa604280428017 0x13642468089032d 0x24c05e825103c2 0x1ac0cb404384be)) (q (w 0x94401981e109b2 0x10c242403384be 0x742274043840e 0x14c02d848d0152) (w 0xa032c3e90126 0x2a406d844f00ce 0xfa402d80df01ee 0x10c03282be80b7))) (q (q (w 0x5e40058281035a 0x10e00b81790a6e 0x121410180390051 0x19c01e809d0572) (w 0x2a4057844f087e 0x29c14c82810712 0xe2405684428053 0xad401f82bb0052)) (q (w 0x5e402182990566 0x2c14081ad07d2 0x7c00b803104ce 0x4e4026400b802e) (w 0x5a005c0170016 0x2e005801f8136 0x2c04080eb00a5 0x282014c017026e)))) (q (q (q (w 0x15403c403d835a 0x36c0118003057e 0x3dc025839700b6 0xc00280b48007) (w 0x6c0be8033090a 0x10fa001c1ad0502 0x940578339021e 0xfdc1f983e90712)) (q (w 0x80c15882b3000e 0xa6400582b90576 0x5e424582810006 0x1222001c03d0052) (w 0x400b80030272 0xe00f80170062 0x5c001822f001d 0x96403780a48017))) (q (q (w 0x6b400d80b7043a 0x2c15982b1000e 0x2a422a40078006 0x1d2005c02f089e) (w 0x1c244400f82ba 0x133c22b401f8932 0x8e0608069090a 0x6b403780070011)) (q (w 0x2040088076804b 0x312012c01b004a 0x13a014c1ad017e 0x1bc004402f835a) (w 0x4e42218009835a 0x1e00b8077000e 0x123c0bb80410069 0xb54037802d01b2))))) (q (q (q (q (w 0x1401282290172 0x99c00d81ad017a 0x5c00381390062 0x6b402f4007847a) (w 0xb60d6806a804b 0x2da018c1ad0155 0x6b405c4033835a 0xfe0d680bc806b)) (q (w 0x352020c1ad0199 0x6b40644043835a 0x1360d680d88097 0x37a027c1ad01b9) (w 0x6b404f4053835a 0x17e0d6807080b7 0x72032c1ad01dd 0x6b4043401d835a))) (q (q (w 0x1ae0d6807280d3 0x15a038c1ad01e5 0x6b407b4057835a 0x1d60d6824080e7) (w 0x9a03cc1ad0495 0x6b40024027835a 0x1260d68048800b 0x22a042c1ad0119)) (q (w 0x6b40334087835a 0x1be0d6806e80cf 0x3200ac1ad0029 0x1a4022400d835a) (w 0x121a030c06100ca 0xde402d4065800e 0x3412e80530342 0xa401f803500e2)))) (q (q (q (w 0x6840834029880a 0x150c02dc03f00e2 0xd401e800d02de 0x1960bc806480d3) (w 0x19c03c800b0819 0x122c01382a50076 0x32c0bc803508aa 0x2e0bc844300ca)) (q (w 0x12540148069092d 0x5e4005844302f2 0x5bc03d805a8053 0xd401e800d091e) (w 0x2c2218179000a 0x160bc80770052 0x5e40038243008d 0x1c0bc801e800f))) (q (q (w 0x13c0b284968017 0x154021844f0296 0x3c0258041003a 0x1c005800500a6) (w 0x8f40bc803500ca 0x1e12f8060800b 0x121c0048537002d 0x66a004c3e902f2)) (q (w 0x940168231038a 0x10fc03e803900aa 0xaec15c80b30406 0x1ca005c25f0506) (w 0x14c12f8063006e 0x1fc1118094801f 0x95c01580e301c2 0x10c02280d104aa))))))) (q (q (q (q (w 0x9c027802d010a 0xf40298073001a 0x202006c0050062 0x1c242401d80ae) (w 0x1d401d80570176 0x110c240848d012e 0x2c0614007800a 0x49422a848d0982)) (q (w 0x1212005c0050506 0xa64007800d003a 0x5bc003844f0016 0x12341f48443007a) (w 0x5e4245823d000a 0x202003c0770012 0x404d80070022 0x4aa000c007002e))) (q (q (w 0x1ac189832501fa 0x14c4041802100da 0x13402f814b01a2 0x9dc01f8015010e) (w 0x5bc07d844f0092 0x1bc0ec802f04d2 0x4e424884950886 0x1c00b82a10196)) (q (w 0xfa400083cb080e 0x5c09e80050066 0x2409c80468013 0x2600b80070486) (w 0x110c1038023087d 0x244047844f00ba 0x264086801300a2 0xc641be80a300b2)))) (q (q (w 0x7e40ec826901f6 0xee415083b305fe 0xc9c1cc80cb0452 0x1409c848c8017) (w 0x1c00b813d0016 0x90c00c80010012 0x60d58267000e 0xcc00d806f004d)) (w 0x5c09c8498800b 0x280030002 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2749055 : (runProg 5 (evenMask 217) (s2749055,get4 s2749055 0) p2749055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h28 h44 h60 h64 h75 h81 h84 h91 h96 h123 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2009,Z3293,(R (R u1 Z18 1) u5 5)⟩,⟨Z606,Z2341,(R Z4065 u96 96),Z606⟩,⟨(R u85 Z1166 85),Z2659,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R Z1603 u96 96),(R u121 Z2931 121),(R Z1603 u96 96),(R Z1603 u96 96)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z2100 121),Z3524,(R u65 Z71 65)⟩,⟨Z760,Z2388,Z4086,Z760⟩,⟨(R Z1336 u92 92),(R u101 (R u85 Z2742 85) 101),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z1727,(R u121 Z2977 121),Z1727,Z1727⟩⟩,⟨⟨Z318,Z2169,(R Z3922 u84 84),Z318⟩,⟨Z814,Z2465,Z814,Z814⟩,⟨(R u21 Z1452 21),Z2806,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨Z1783,(R u57 Z3118 57),Z1783,Z1783⟩⟩,⟨⟨Z489,Z2260,(R Z4020 u84 84),Z489⟩,⟨(R u85 Z1060 85),Z2588,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1533,Z2862,Z1533,Z1533⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3207,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2029,(R (R Z3315 u96 96) u124 124),(R u65 Z25 65)⟩,⟨(R (R Z615 u75 75) u92 92),Z2348,(R Z4069 u96 96),(R (R Z615 u75 75) u92 92)⟩,⟨Z1196,(R u60 Z2665 60),Z1196,Z1196⟩,⟨Z1659,(R u121 Z2940 121),Z1659,Z1659⟩⟩,⟨⟨(R u65 Z117 65),Z2117,Z3635,(R u65 Z117 65)⟩,⟨Z781,Z2401,Z4096,Z781⟩,⟨(R Z1340 u92 92),Z2767,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z1752,(R u121 Z2981 121),Z1752,Z1752⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2192 u44 44) u171 171),Z3939,(R u1 Z408 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2478,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1496,Z2814,Z1496,Z1496⟩,⟨Z1808,(R u121 Z3150 121),Z1808,Z1808⟩⟩,⟨⟨Z498,(R Z2270 u124 124),(R Z4024 u84 84),Z498⟩,⟨(R u21 Z1080 21),Z2594,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1545,(R (R Z2885 u64 64) u184 184),Z1545,Z1545⟩,⟨(R u101 Z1895 101),Z3211,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨Z35,Z2064,Z3321,Z35⟩,⟨Z647,Z2368,(R Z4073 u96 96),Z647⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z2695 u84 84) u124 124),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2946,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z172,(R (R Z2143 u44 44) u170 170),Z3756,Z172⟩,⟨Z787,Z2420,Z4128,Z787⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2790,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩,⟨Z1757,(R u60 (R u57 Z3002 57) 60),Z1757,Z1757⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2219 u75 75) u123 123),Z3948,(R u65 Z450 65)⟩,⟨(R (R Z932 u81 81) u84 84),Z2511,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1510,Z2829,Z1510,Z1510⟩,⟨Z1818,(R (R Z3180 u64 64) u190 190),Z1818,Z1818⟩⟩,⟨⟨Z504,(R u101 Z2311 101),(R Z4028 u84 84),Z504⟩,⟨(R u85 Z1109 85),(R Z2641 u123 123),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1563,Z2909,Z1563,Z1563⟩,⟨(R u37 Z1908 37),(R (R Z3236 u64 64) u191 191),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z2076 57),Z3328,(R u65 Z64 65)⟩,⟨Z674,Z2382,(R Z4078 u96 96),Z674⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u37 (R u21 Z2716 21) 37),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u57 Z2951 57),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z185,Z2165,Z3866,Z185⟩,⟨Z797,(R (R (R Z2456 u44 44) u64 64) u176 176),Z797,Z797⟩,⟨(R u60 (R u28 Z1412 28) 60),Z2795,(R u60 (R u28 Z1412 28) 60),(R u60 (R u28 Z1412 28) 60)⟩,⟨Z1765,(R u57 Z3106 57),Z1765,Z1765⟩⟩,⟨⟨Z477,Z2253,(R Z3981 u84 84),Z477⟩,⟨(R u91 Z982 91),(R Z2565 u178 178),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1519,Z2850,Z1519,Z1519⟩,⟨Z1866,Z3193,Z1866,Z1866⟩⟩,⟨⟨(R Z533 u27 27),Z2332,(R Z4033 u84 84),(R Z533 u27 27)⟩,⟨(R u21 Z1133 21),Z2653,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1595,(R u57 Z2923 57),Z1595,Z1595⟩,⟨(R u37 Z1960 37),(R Z3258 u123 123),(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2011,Z3298,(R u65 Z19 65)⟩,⟨(R (R Z612 u75 75) u92 92),Z2342,(R Z4066 u96 96),(R (R Z612 u75 75) u92 92)⟩,⟨(R u85 Z1168 85),(R u60 Z2661 60),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1614,(R u121 Z2933 121),Z1614,Z1614⟩⟩,⟨⟨Z88,(R u121 Z2102 121),Z3525,Z88⟩,⟨(R Z772 u75 75),Z2389,Z4088,(R Z772 u75 75)⟩,⟨(R Z1337 u92 92),(R u101 (R u85 Z2746 85) 101),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z1729,(R u121 Z2978 121),Z1729,Z1729⟩⟩,⟨⟨(R Z352 u69 69),Z2170,(R Z3925 u96 96),(R Z352 u69 69)⟩,⟨Z816,Z2471,Z816,Z816⟩,⟨(R u85 Z1475 85),Z2811,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z1799,(R u121 Z3132 121),Z1799,Z1799⟩⟩,⟨⟨Z495,Z2262,(R Z4021 u84 84),Z495⟩,⟨(R u85 Z1062 85),Z2589,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1536,(R (R Z2880 u64 64) u184 184),Z1536,Z1536⟩,⟨(R u101 Z1890 101),Z3208,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2030,Z3317,(R u65 Z27 65)⟩,⟨(R (R Z616 u75 75) u92 92),Z2349,(R Z4070 u96 96),(R (R Z616 u75 75) u92 92)⟩,⟨Z1201,(R u60 Z2667 60),Z1201,Z1201⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z2941 121),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z2138 u44 44) u170 170),Z3665,(R u65 Z126 65)⟩,⟨Z783,Z2411,Z4100,Z783⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2768,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z1753,(R u121 Z2982 121),Z1753,Z1753⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z2193 u44 44) u171 171),Z3940,(R u1 Z420 1)⟩,⟨Z883,Z2481,Z883,Z883⟩,⟨Z1500,Z2815,Z1500,Z1500⟩,⟨Z1810,Z3158,Z1810,Z1810⟩⟩,⟨⟨Z499,(R Z2273 u124 124),(R Z4025 u84 84),Z499⟩,⟨(R u21 Z1085 21),(R Z2618 u179 179),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1546,Z2887,Z1546,Z1546⟩,⟨(R u101 Z1898 101),(R (R Z3232 u64 64) u191 191),(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z2067 57),Z3322,(R u1 Z39 1)⟩,⟨(R Z668 u69 69),Z2369,(R Z4074 u96 96),(R Z668 u69 69)⟩,⟨Z1235,(R (R Z2697 u84 84) u124 124),Z1235,Z1235⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u60 (R u57 Z2947 57) 60),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z176,Z2152,Z3773,Z176⟩,⟨Z792,Z2425,Z4136,Z792⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2791,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z1758,(R u57 Z3011 57),Z1758,Z1758⟩⟩,⟨⟨(R Z455 u75 75),(R (R Z2220 u75 75) u123 123),(R Z3963 u84 84),(R Z455 u75 75)⟩,⟨Z936,(R u121 Z2516 121),Z936,Z936⟩,⟨Z1515,Z2837,Z1515,Z1515⟩,⟨(R (R Z1839 u44 44) u164 164),(R (R Z3181 u64 64) u190 190),(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩⟩,⟨⟨Z505,(R u101 Z2313 101),(R Z4029 u84 84),Z505⟩,⟨(R u85 Z1111 85),(R Z2642 u123 123),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R Z1574 u27 27),(R u57 Z2915 57),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u101 Z1933 101),Z3247,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z2080 57),Z3412,(R u65 Z67 65)⟩,⟨Z723,Z2383,Z4080,Z723⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u37 (R u21 Z2719 21) 37),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1712,(R u57 Z2952 57),Z1712,Z1712⟩⟩,⟨⟨(R Z190 u84 84),Z2166,Z3868,(R Z190 u84 84)⟩,⟨Z804,(R (R (R Z2458 u44 44) u64 64) u176 176),Z804,Z804⟩,⟨(R u60 (R u28 Z1413 28) 60),Z2796,(R u60 (R u28 Z1413 28) 60),(R u60 (R u28 Z1413 28) 60)⟩,⟨Z1770,(R u57 Z3111 57),Z1770,Z1770⟩⟩,⟨⟨Z480,Z2254,(R Z3987 u96 96),Z480⟩,⟨(R (R Z985 u81 81) u84 84),Z2574,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1520,Z2854,Z1520,Z1520⟩,⟨Z1867,Z3200,Z1867,Z1867⟩⟩,⟨⟨Z565,Z2333,(R Z4035 u96 96),Z565⟩,⟨(R u21 Z1144 21),(R u60 Z2655 60),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u91 Z1596 91),(R u57 Z2924 57),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z1961 37),(R Z3259 u123 123),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2016,Z3304,(R u65 Z21 65)⟩,⟨(R Z613 u75 75),Z2343,(R Z4067 u96 96),(R Z613 u75 75)⟩,⟨(R u85 Z1170 85),(R u60 Z2662 60),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1620,(R u121 Z2934 121),Z1620,Z1620⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z2106 121),Z3598,(R u1 Z103 1)⟩,⟨(R Z775 u75 75),Z2392,Z4090,(R Z775 u75 75)⟩,⟨(R Z1338 u92 92),Z2753,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z1732,(R u121 Z2979 121),Z1732,Z1732⟩⟩,⟨⟨Z401,Z2181,Z3927,Z401⟩,⟨Z821,Z2476,Z821,Z821⟩,⟨(R u85 Z1482 85),Z2812,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z1800,(R u121 Z3138 121),Z1800,Z1800⟩⟩,⟨⟨Z496,Z2264,(R Z4022 u84 84),Z496⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2591,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1543,(R (R Z2881 u64 64) u184 184),Z1543,Z1543⟩,⟨(R u101 Z1891 101),Z3209,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2031,Z3318,(R u65 Z32 65)⟩,⟨(R Z617 u92 92),Z2358,(R Z4071 u96 96),(R Z617 u92 92)⟩,⟨Z1202,Z2674,Z1202,Z1202⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z2944 121),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z2140 u44 44) u170 170),Z3668,(R u65 Z130 65)⟩,⟨Z784,Z2414,Z4102,Z784⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2770,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩,⟨Z1754,(R u60 (R u57 Z3000 57) 60),Z1754,Z1754⟩⟩,⟨⟨(R Z429 u137 137),(R (R Z2195 u44 44) u171 171),(R Z3943 u84 84),(R Z429 u137 137)⟩,⟨Z927,Z2482,Z927,Z927⟩,⟨Z1504,Z2823,Z1504,Z1504⟩,⟨Z1811,Z3167,Z1811,Z1811⟩⟩,⟨⟨Z500,(R Z2299 u173 173),(R Z4026 u84 84),Z500⟩,⟨(R u85 Z1107 85),(R Z2619 u179 179),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R Z1550 u96 96),Z2888,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z3233 u64 64) u191 191),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z2070 57),Z3325,(R u1 Z44 1)⟩,⟨(R Z669 u69 69),Z2377,(R Z4075 u96 96),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z2699 u84 84) u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u60 (R u57 Z2948 57) 60),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z178,Z2161,Z3825,Z178⟩,⟨Z793,Z2427,Z4143,Z793⟩,⟨(R u60 (R u28 Z1407 28) 60),Z2792,(R u60 (R u28 Z1407 28) 60),(R u60 (R u28 Z1407 28) 60)⟩,⟨Z1760,(R u57 Z3013 57),Z1760,Z1760⟩⟩,⟨⟨Z459,(R (R Z2221 u75 75) u123 123),(R Z3966 u96 96),Z459⟩,⟨(R u91 Z979 91),Z2541,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1516,Z2838,Z1516,Z1516⟩,⟨(R (R Z1843 u44 44) u164 164),(R (R Z3182 u64 64) u190 190),(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩⟩,⟨⟨Z525,(R u101 Z2320 101),(R Z4030 u84 84),Z525⟩,⟨Z1129,(R Z2644 u123 123),Z1129,Z1129⟩,⟨(R u91 Z1591 91),(R u57 Z2917 57),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z1936 101),Z3252,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z2093 121),Z3424,(R u65 Z69 65)⟩,⟨Z724,Z2385,Z4082,Z724⟩,⟨Z1288,(R u37 (R u21 Z2720 21) 37),Z1288,Z1288⟩,⟨Z1723,(R u57 Z2953 57),Z1723,Z1723⟩⟩,⟨⟨Z288,Z2167,(R Z3900 u84 84),Z288⟩,⟨Z808,(R (R (R Z2460 u44 44) u64 64) u176 176),Z808,Z808⟩,⟨(R u60 (R u28 Z1414 28) 60),Z2797,(R u60 (R u28 Z1414 28) 60),(R u60 (R u28 Z1414 28) 60)⟩,⟨Z1773,(R u57 Z3112 57),Z1773,Z1773⟩⟩,⟨⟨Z486,Z2256,(R Z4017 u84 84),Z486⟩,⟨(R Z1012 u148 148),Z2580,(R Z1012 u148 148),(R Z1012 u148 148)⟩,⟨Z1521,Z2856,Z1521,Z1521⟩,⟨Z1869,Z3205,Z1869,Z1869⟩⟩,⟨⟨Z602,Z2335,Z4037,Z602⟩,⟨(R u85 Z1156 85),(R u60 Z2656 60),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u91 Z1597 91),(R u57 Z2926 57),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z1996 101),(R Z3260 u123 123),(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2028,(R (R Z3313 u96 96) u124 124),(R u65 Z23 65)⟩,⟨(R (R Z614 u75 75) u92 92),Z2345,(R Z4068 u96 96),(R (R Z614 u75 75) u92 92)⟩,⟨Z1190,(R u60 Z2664 60),Z1190,Z1190⟩,⟨(R (R Z1630 u64 64) u160 160),(R u121 Z2939 121),(R (R Z1630 u64 64) u160 160),(R (R Z1630 u64 64) u160 160)⟩⟩,⟨⟨(R Z113 u131 131),Z2112,Z3611,(R Z113 u131 131)⟩,⟨Z777,Z2394,Z4093,Z777⟩,⟨Z1339,Z2764,Z1339,Z1339⟩,⟨Z1737,(R u121 Z2980 121),Z1737,Z1737⟩⟩,⟨⟨Z405,(R (R Z2191 u44 44) u171 171),Z3935,Z405⟩,⟨(R Z827 u96 96),Z2477,(R Z827 u96 96),(R Z827 u96 96)⟩,⟨(R u85 Z1488 85),Z2813,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z1801,(R u121 Z3144 121),Z1801,Z1801⟩⟩,⟨⟨Z497,Z2267,(R Z4023 u84 84),Z497⟩,⟨(R u21 Z1078 21),Z2592,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1544,(R (R Z2884 u64 64) u184 184),Z1544,Z1544⟩,⟨(R u101 Z1894 101),Z3210,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z2054,Z3319,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z619,Z2361,(R Z4072 u96 96),Z619⟩,⟨Z1224,Z2676,Z1224,Z1224⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R u121 Z2945 121) u123 123),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z141,(R (R Z2141 u44 44) u170 170),Z3670,Z141⟩,⟨Z786,Z2415,Z4123,Z786⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2771,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩,⟨Z1755,(R u60 (R u57 Z3001 57) 60),Z1755,Z1755⟩⟩,⟨⟨(R u65 Z441 65),(R Z2217 u123 123),(R Z3946 u96 96),(R u65 Z441 65)⟩,⟨Z929,(R u57 Z2490 57),Z929,Z929⟩,⟨Z1507,Z2824,Z1507,Z1507⟩,⟨Z1813,(R (R Z3179 u64 64) u190 190),Z1813,Z1813⟩⟩,⟨⟨Z501,(R u101 Z2307 101),(R Z4027 u84 84),Z501⟩,⟨(R u85 Z1108 85),Z2639,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1553,Z2907,Z1553,Z1553⟩,⟨(R u37 Z1907 37),(R (R Z3234 u64 64) u191 191),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z2074 57),Z3327,(R u65 Z63 65)⟩,⟨Z671,Z2379,(R Z4077 u96 96),Z671⟩,⟨(R u121 Z1268 121),(R u37 (R u21 Z2710 21) 37),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u60 (R u57 Z2949 57) 60),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z182,Z2164,Z3854,Z182⟩,⟨Z796,Z2435,Z4161,Z796⟩,⟨(R u60 (R u28 Z1409 28) 60),Z2794,(R u60 (R u28 Z1409 28) 60),(R u60 (R u28 Z1409 28) 60)⟩,⟨Z1763,Z3105,Z1763,Z1763⟩⟩,⟨⟨Z466,(R (R Z2222 u75 75) u123 123),Z3968,Z466⟩,⟨(R u91 Z980 91),(R Z2563 u178 178),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1518,Z2839,Z1518,Z1518⟩,⟨Z1865,(R (R Z3184 u64 64) u190 190),Z1865,Z1865⟩⟩,⟨⟨Z530,Z2329,(R Z4032 u84 84),Z530⟩,⟨(R u21 Z1131 21),Z2647,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u91 Z1592 91),(R u57 Z2921 57),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z1937 101),Z3257,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z2096 121),Z3517,(R u65 Z70 65)⟩,⟨Z727,Z2387,Z4084,Z727⟩,⟨(R Z1335 u92 92),(R u101 (R u85 Z2736 85) 101),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z1726,(R u57 Z2954 57),Z1726,Z1726⟩⟩,⟨⟨(R Z298 u69 69),Z2168,(R Z3903 u96 96),(R Z298 u69 69)⟩,⟨Z810,(R (R (R Z2461 u44 44) u64 64) u176 176),Z810,Z810⟩,⟨(R u21 Z1449 21),Z2803,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z1774,(R u57 Z3117 57),Z1774,Z1774⟩⟩,⟨⟨Z488,Z2258,(R (R Z4019 u84 84) u96 96),Z488⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2586,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1532,Z2859,Z1532,Z1532⟩,⟨Z1870,Z3206,Z1870,Z1870⟩⟩,⟨⟨Z604,Z2339,Z4049,Z604⟩,⟨(R u85 Z1158 85),(R u60 Z2658 60),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u91 Z1598 91),(R (R u57 Z2929 57) u185 185),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z1998 101),Z3292,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2749055 ok2749055)
