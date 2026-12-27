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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449603) (lf 57349) (lf 57349)) (lf 11879702695) (lf 122060287959238) (lf 4501537042519412064306)) (node (lf 7674638256168252833928) (lf 68723570810909) (lf 53332690034775) (lf 2089087)) (node (lf 120409073885339) (lf 14430036103) (lf 59930162274341) (lf 3195211)) (node (lf 12148121765) (lf 13893165199) (lf 139104396091597) (lf 131951865233436))) (node (node (node (lf 13221568645) (lf 14362173526) (lf 13221568645) (lf 13221568645)) (lf 16174686381) (lf 6376087635) (lf 958517)) (node (lf 46732801155093) (lf 69823350956063) (lf 105785658228184424664121374) (lf 141304359002337)) (node (lf 1302559) (lf 1044953874766020744) (lf 4353927054535982596134) (lf 3285391)) (node (lf 1892519) (lf 14027432081) (lf 69826438291535) (lf 139648580960286))) (node (node (node (lf 891803995215036551) (lf 138553766936676) (lf 891803995215036551) (lf 891803995215036551)) (lf 1098981675319574692) (lf 68725718605853) (lf 8523800679)) (node (lf 117110136316053) (lf 565315) (lf 140202699579551) (lf 3178773)) (node (lf 35736342749201) (lf 1679437) (lf 15638257893) (lf 125353990062096)) (node (lf 483375) (lf 14295916691) (lf 9372022478413690945710) (lf 12080472116))) (node (node (lf 112710479126669) (lf 8254906427) (lf 139103053766813) (lf 68727732019293)) (node (lf 144128933447761928) (lf 15369674949) (lf 141302345474257) (lf 3195179)) (node (lf 123705863954577) (lf 1695823) (lf 1925347) (lf 10201423896)) (node (lf 11879686309) (lf 9002984002601856041108) (lf 141303419117745) (lf 17046683712)))) (node (node (node (node (lf 1106053) (lf 117661971955796) (lf 1106053) (lf 1106053)) (lf 11745419407) (lf 119311441764505) (lf 2007219)) (node (lf 3422740499) (lf 139100906021045) (lf 69825498701911) (lf 572024230805094462)) (node (lf 981886983818403986) (lf 8486466157489704943750) (lf 130307497681061) (lf 3342667)) (node (lf 15369412773) (lf 62128917192783) (lf 139104127590573) (lf 10603724830))) (node (node (node (lf 11074183301) (lf 139652339056726) (lf 11074183301) (lf 11074183301)) (lf 3959840787) (lf 14832853203) (lf 7852564565)) (node (lf 83417800140907063963435012) (lf 12819325087) (lf 123710025195679) (lf 141304291885280)) (node (lf 3468267126628559306766) (lf 745551) (lf 131407143297191) (lf 3187075)) (node (lf 15503515783) (lf 16175079633) (lf 110621361578709332567638062) (lf 15301640227))) (node (node (node (lf 10268778631) (lf 131956831289446) (lf 10268778631) (lf 10268778631)) (lf 12752142502) (lf 68725987057741) (lf 8523849851)) (node (lf 117110136283269) (lf 1614019) (lf 9371950412022486253726) (lf 3277079)) (node (lf 35736342732817) (lf 6241755205) (lf 1908967) (lf 85772107743256)) (node (lf 1532077) (lf 1744981) (lf 508967238281003056) (lf 139650057355316))) (node (node (lf 17043571204103) (lf 12819325083) (lf 139103322218701) (lf 563017031415988284)) (node (lf 87971199090824) (lf 117111747289221) (lf 8302034753247350751392) (lf 3309875)) (node (lf 123705863905425) (lf 6375989319) (lf 62129722662989) (lf 139648178307096)) (node (lf 11611185293) (lf 52232641470535) (lf 9445818464107209818288) (lf 14362894422)))) (node (node (node (node (lf 1597587) (lf 14227955796) (lf 1597587) (lf 1597587)) (lf 16040452239) (lf 15101272277) (lf 1859795)) (node (lf 945853788618653843) (lf 139100905971869) (lf 69825498701855) (lf 141304358887647)) (node (lf 88521223397525) (lf 14027366537) (lf 8707908163813707907236) (lf 3277149)) (node (lf 125906229436549) (lf 15101206735) (lf 9298240007368015970476) (lf 117658348077086))) (node (node (node (lf 2617434119) (lf 15772418144) (lf 2617434119) (lf 2617434119)) (lf 12148170899) (lf 14698569883) (lf 16980549845)) (node (lf 99516339626131) (lf 17114325167) (lf 140202833862863) (lf 3187075)) (node (lf 999903581619609754) (lf 1679555) (lf 1071984270166769830) (lf 85771570872336)) (node (lf 11879637129) (lf 1728595) (lf 140203907735759) (lf 12080119860))) (node (node (node (lf 10268778629) (lf 16108052592) (lf 10268778629) (lf 10268778629)) (lf 12752142502) (lf 68725718556701) (lf 8523833403)) (node (lf 47830433718291) (lf 1613893) (lf 53332622934096) (lf 3227941)) (node (lf 53328528744465) (lf 14832771277) (lf 1974505) (lf 10201071640)) (node (lf 1925307) (lf 522464291522641940) (lf 132507192107217) (lf 14362001472))) (node (node (lf 927837191354318991) (lf 35738222026781) (lf 121510330736797) (lf 141304224653501)) (node (lf 118757994471560) (lf 56630687948871) (lf 9445746396616225063072) (lf 3350935)) (node (lf 319523) (lf 7449731087) (lf 68726792429613) (lf 10469531676)) (node (lf 15906218125) (lf 531476438915366934) (lf 958547) (lf 15302418532)))) (node (node (node (node (lf 2483200005) (lf 139652204838996) (lf 2483200005) (lf 2483200005)) (lf 62126769446929) (lf 1008925627905638552) (lf 2007157)) (node (lf 46732801122323) (lf 1564735) (lf 69825364418639) (lf 1153061709118423230)) (node (lf 8117288054694580748428) (lf 1044953874766020804) (lf 1892455) (lf 3309923)) (node (lf 1433767) (lf 123709085573265) (lf 62129856897103) (lf 10604077086))) (node (node (node (lf 13355786375) (lf 126459138850916) (lf 13355786375) (lf 13355786375)) (lf 1482805) (lf 68725987057755) (lf 16443416757)) (node (lf 99516339658901) (lf 4362592305) (lf 122610245099679) (lf 3260675)) (node (lf 35736342749213) (lf 1925327) (lf 7047274597) (lf 13087408144)) (node (lf 1044931881714614408) (lf 6107619411) (lf 140203773452463) (lf 117659824472116))) (node (node (node (lf 10268844169) (lf 17047576702) (lf 10268844169) (lf 10268844169)) (lf 1531963) (lf 139103322218715) (lf 16980598971)) (node (lf 10256524826167014998022) (lf 11953940561512599404548) (lf 123710025212065) (lf 3260711)) (node (lf 88521357631633) (lf 13758931085) (lf 876643) (lf 117657945423896)) (node (lf 4094009381) (lf 121510330671253) (lf 141303419347153) (lf 876608))) (node (node (lf 114910844690577) (lf 68723839311925) (lf 8265136760400524181660) (lf 9445872513900345000124)) (node (lf 87421711769747) (lf 14430101703) (lf 1053968771944571074) (lf 3211591)) (node (lf 55528894341157) (lf 16040730831) (lf 110016824868412175078228012) (lf 123155772080156)) (node (lf 7449485359) (lf 122609976631495) (lf 1007715) (lf 1597547))))) (node (node (node (node (node (lf 155653) (lf 16913031292) (lf 155653) (lf 155653)) (lf 12819243183) (lf 122060220809414) (lf 2056437)) (node (lf 1204243) (lf 68723570745373) (lf 69825498701915) (lf 69827243663423)) (node (lf 120407194820755) (lf 15503777927) (lf 4280131071041755430980) (lf 3244363)) (node (lf 11611185285) (lf 16040845519) (lf 139104396091565) (lf 138548935098396))) (node (node (node (lf 10000375941) (lf 15772336214) (lf 10000375941) (lf 10000375941)) (lf 16174686353) (lf 8255168603) (lf 8389566565)) (node (lf 46731190509573) (lf 69823216705567) (lf 105785658223678075989245982) (lf 141304358904033)) (node (lf 34636831121435) (lf 1044953874766004360) (lf 4353900032388126785574) (lf 3309935)) (node (lf 15503515783) (lf 132506252353741) (lf 69826438291503) (lf 12080021539))) (node (node (node (lf 1122313) (lf 139653278580836) (lf 1122313) (lf 1122313)) (lf 1098981675319574676) (lf 53332555767885) (lf 8523800663)) (node (lf 99516339626117) (lf 581699) (lf 140202699514015) (lf 3326229)) (node (lf 53328528793617) (lf 5436448837) (lf 15638257893) (lf 126453501706256)) (node (lf 876603) (lf 14698602707) (lf 1974385) (lf 15772057652))) (node (node (lf 112710479093893) (lf 12819341499) (lf 123709890928845) (lf 68726792364093)) (node (lf 88520954912905) (lf 14295801989) (lf 123709890896033) (lf 3244331)) (node (lf 88521223381137) (lf 5436465223) (lf 2056427) (lf 15771828248)) (node (lf 12685025453) (lf 9003002017000365523092) (lf 9445818464107210014928) (lf 14227767363)))) (node (node (node (node (lf 1597573) (lf 123159530176596) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 15101272279) (lf 2056419)) (node (lf 10403094675) (lf 139100906021021) (lf 53332690001951) (lf 572024230804963390)) (node (lf 1286173) (lf 14027382981) (lf 130307497435301) (lf 3178833)) (node (lf 15369281669) (lf 62128917192781) (lf 139104127393965) (lf 10603749406))) (node (node (node (lf 13221666949) (lf 125359358771296) (lf 13221666949) (lf 13221666949)) (lf 11289668610479358230546) (lf 16846135515) (lf 7852564533)) (node (lf 86321931657363) (lf 17114325179) (lf 123710025162959) (lf 141304291786976)) (node (lf 122608365609119) (lf 745539) (lf 1071984270166999238) (lf 3219847)) (node (lf 11879637157) (lf 15101206673) (lf 140203907735783) (lf 1925155))) (node (node (node (lf 1122439) (lf 138553901154406) (lf 1122439) (lf 1122439)) (lf 1556658) (lf 68725987057693) (lf 8389615707)) (node (lf 6641530511650192507012) (lf 1630403) (lf 1843297) (lf 3326231)) (node (lf 53328528777233) (lf 7315497029) (lf 16175145189) (lf 86871619387416)) (node (lf 1925293) (lf 51132995510293) (lf 508967238012370992) (lf 548928))) (node (node (lf 87420906365063) (lf 16845889723) (lf 123709890863261) (lf 563017030879117372)) (node (lf 972865490711117960) (lf 125908377182341) (lf 9445746397716005191840) (lf 3178813)) (node (lf 725166411895472272) (lf 7449731143) (lf 62129722662957) (lf 86871887822876)) (node (lf 15906218149) (lf 52232641372183) (lf 9445818464106941382832) (lf 15033172035)))) (node (node (node (node (lf 106662426886276) (lf 15772319828) (lf 106662426886276) (lf 106662426886276)) (lf 1450033) (lf 123709622493337) (lf 1859763)) (node (lf 1220629) (lf 139100905906333) (lf 69825364451415) (lf 141304358756543)) (node (lf 103914654638235) (lf 15638143173) (lf 9003056068993060733092) (lf 3342685)) (node (lf 1026919682631049348) (lf 16174948559) (lf 9298226494919463764140) (lf 123155906297886))) (node (node (node (lf 4764917767) (lf 131956428636256) (lf 4764917767) (lf 4764917767)) (lf 1532083) (lf 9224371956933029675162) (lf 16980549813)) (node (lf 117108525670547) (lf 17114325151) (lf 123710025097375) (lf 3195139)) (node (lf 999903581619609742) (lf 1794253) (lf 1071983720075411622) (lf 86871082516496)) (node (lf 15637815463) (lf 5839167571) (lf 140203907735727) (lf 12080144436))) (node (node (node (lf 10268778629) (lf 16912449643) (lf 10268778629) (lf 10268778629)) (lf 532533) (lf 68725718491165) (lf 114248139091603012690067514)) (node (lf 47830836387863) (lf 55531042086981) (lf 53332622934048) (lf 3309861)) (node (lf 53330676293657) (lf 15906513101) (lf 1925227) (lf 10201096216)) (node (lf 128655344124076) (lf 522468140014665748) (lf 141303419363561) (lf 15033172032))) (node (node (lf 927837191354310790) (lf 68723839311931) (lf 139103053717661) (lf 139104127525053)) (node (lf 972865490711117960) (lf 56630687883271) (lf 6913040483) (lf 3178821)) (node (lf 417827) (lf 4058707078566841466894) (lf 110016824881924623630630988) (lf 13087506460)) (node (lf 1433647) (lf 531472590289027094) (lf 1007735) (lf 15435874371)))) (node (node (node (node (lf 4630683653) (lf 123159664394326) (lf 4630683653) (lf 4630683653)) (lf 11879702673) (lf 1794139) (lf 1024117)) (node (lf 15944596496389) (lf 35738356244511) (lf 52232641437727) (lf 1153061708313116862)) (node (lf 8117414157133615939732) (lf 972891882010476680) (lf 61029942616135) (lf 3178861)) (node (lf 11745419399) (lf 132505178595473) (lf 62129856897071) (lf 15771877406))) (node (node (node (lf 11208351879) (lf 15301697636) (lf 11208351879) (lf 11208351879)) (lf 4094074901) (lf 53332555816989) (lf 1040503)) (node (lf 117108525703317) (lf 35738356162593) (lf 140202699612319) (lf 3293443)) (node (lf 53328528793629) (lf 1794243) (lf 7584161895) (lf 116557896908816)) (node (lf 127554490237064) (lf 5839151123) (lf 131407143362735) (lf 123157382692916))) (node (node (node (lf 1187977) (lf 138554572243056) (lf 1187977) (lf 1187977)) (lf 4228358203) (lf 123709890977949) (lf 17114816731)) (node (lf 1253401) (lf 14295867589) (lf 123710025179345) (lf 3309863)) (node (lf 123705863954589) (lf 15906611405) (lf 1007723) (lf 123155503644696)) (node (lf 7315234853) (lf 9003002018649834406084) (lf 141303419347121) (lf 1925184))) (node (node (lf 7674566190327676371080) (lf 35738221912093) (lf 9298167940976811278492) (lf 9445872513899808129212)) (node (lf 102815008792731) (lf 15503843527) (lf 1876069) (lf 3227975)) (node (lf 55528357404677) (lf 14027448463) (lf 139104396091621) (lf 125354795368476)) (node (lf 4228243495) (lf 999917878962176198) (lf 1007699) (lf 1925315))))) (node (node (node (node (node (lf 155655) (lf 17046683715) (lf 155655) (lf 155655)) (lf 16040468655) (lf 123709622509781) (lf 2007267)) (node (lf 1543675923) (lf 95507501207548606221221916) (lf 53332690034719) (lf 69826438225983)) (node (lf 837756402579759250) (lf 127008023109831) (lf 4280131071041755430948) (lf 3260747)) (node (lf 15369347237) (lf 16040714383) (lf 132507057627309) (lf 139648446742556))) (node (node (node (lf 11074117765) (lf 131955757547606) (lf 11074117765) (lf 11074117765)) (lf 1080961229026328720) (lf 4501428942933745877018) (lf 8389566549)) (node (lf 46732801187861) (lf 69823216607263) (lf 123710025195735) (lf 141304224686305)) (node (lf 34636831121431) (lf 647245) (lf 4353927054535982366758) (lf 3342703)) (node (lf 11745419399) (lf 123709085556881) (lf 69826438094895) (lf 524323))) (node (node (node (lf 9731907719) (lf 15435915366) (lf 9731907719) (lf 9731907719)) (lf 1098977826827436180) (lf 68725987057749) (lf 7986798679)) (node (lf 117108525670533) (lf 680003) (lf 8265145767599913156766) (lf 3211543)) (node (lf 53330676293663) (lf 6241787981) (lf 16175145191) (lf 15771762704)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 62129856946257) (lf 131953475846196))) (node (node (lf 112711552966797) (lf 12685107379) (lf 139103322218709) (lf 563017031416119388)) (node (lf 119307817394325) (lf 15369543813) (lf 141302345474209) (lf 3309867)) (node (lf 123705863938201) (lf 6376005711) (lf 1941613) (lf 131951596797976)) (node (lf 15906250925) (lf 9003002018649834291348) (lf 9445818464107210014896) (lf 14228676692)))) (node (node (node (node (lf 1204359) (lf 125358553464916) (lf 1204359) (lf 1204359)) (lf 12819226767) (lf 123709622509721) (lf 2056403)) (node (lf 12013707411) (lf 103915996946589) (lf 69825498701903) (lf 572024230268092478)) (node (lf 51129237069845) (lf 15637995717) (lf 9003074085041039229124) (lf 3211601)) (node (lf 99517413499013) (lf 62128917192721) (lf 9298240007368016167084) (lf 13087522846))) (node (node (node (lf 13221798021) (lf 126458870415456) (lf 13221798021) (lf 13221798021)) (lf 1482931) (lf 14832853147) (lf 7852433461)) (node (lf 99516071190675) (lf 140200551866527) (lf 140202833862871) (lf 141304157569248)) (node (lf 855771900802187406) (lf 12175328519692063703106) (lf 1071984270166999206) (lf 3309947)) (node (lf 11208532105) (lf 16174948497) (lf 132507192058063) (lf 16107044899))) (node (node (node (lf 84122371432581) (lf 139653412798566) (lf 84122371432581) (lf 84122371432581)) (lf 1458342) (lf 68725718556749) (lf 8389615675)) (node (lf 7822122132367603810436) (lf 1728707) (lf 53332690051153) (lf 3277083)) (node (lf 53330676293661) (lf 7315628109) (lf 16175145189) (lf 10200834072)) (node (lf 1532079) (lf 522468140014780484) (lf 508966138500743216) (lf 1597504))) (node (node (lf 113810124972175) (lf 9224227824150620029082) (lf 139103322218653) (lf 563013732344234044)) (node (lf 118757994471572) (lf 8412670172895966150788) (lf 9445746397716005126304) (lf 3277119)) (node (lf 1008894837821505680) (lf 5302181903) (lf 68727060930637) (lf 98966515908636)) (node (lf 12684992653) (lf 531476438915366982) (lf 9445818463007429755056) (lf 15033983072)))) (node (node (node (node (lf 1089541) (lf 131955623329876) (lf 1089541) (lf 1089541)) (lf 62125695688721) (lf 14564368537) (lf 1728691)) (node (lf 46730922074131) (lf 851282596235411612) (lf 52232909938719) (lf 1153061709118554334)) (node (lf 103914654638229) (lf 14564237449) (lf 9003074083391570215076) (lf 3211615)) (node (lf 1368103) (lf 14027448465) (lf 1957999) (lf 125354929586206))) (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 1466515) (lf 1810525) (lf 16443547861)) (node (lf 117110136283283) (lf 140200551768223) (lf 140202833862815) (lf 3227907)) (node (lf 999903581552459918) (lf 1695939) (lf 1908841) (lf 98965710602256)) (node (lf 96768164659336) (lf 6107603027) (lf 132507191861423) (lf 13087703092))) (node (node (node (lf 1122437) (lf 16913358972) (lf 1122437) (lf 1122437)) (lf 434201) (lf 105181121531399715726917660) (lf 17114833147)) (node (lf 47830433718279) (lf 55531042021381) (lf 53332622835744) (lf 3326245)) (node (lf 53330676293649) (lf 14832738501) (lf 893035) (lf 13087473688)) (node (lf 1417261) (lf 117112149942421) (lf 132507191877809) (lf 15301640256))) (node (node (lf 44533509398543) (lf 68723570860085) (lf 139103053652125) (lf 9445872513900345131228)) (node (lf 50029859676187) (lf 12027664488512300269574) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 811043) (lf 14027448519) (lf 110016382146554406048989228) (lf 116558702215196)) (node (lf 3288719399) (lf 531476438915268630) (lf 974931) (lf 15436636262)))) (node (node (node (node (lf 10000343173) (lf 125358687682646) (lf 10000343173) (lf 10000343173)) (lf 16174686383) (lf 6376104027) (lf 958565)) (node (lf 46731190542357) (lf 69823350956091) (lf 69825364418591) (lf 1148555359906676926)) (node (lf 8117414155484147122316) (lf 1044949476048404616) (lf 61029808365639) (lf 3309933)) (node (lf 15503581351) (lf 15101206733) (lf 69826572574799) (lf 131951999451166))) (node (node (node (lf 13355835527) (lf 15772450916) (lf 13355835527) (lf 13355835527)) (lf 103915996881045) (lf 68725718605909) (lf 974951)) (node (lf 99516071190661) (lf 292768064666468384) (lf 140202699579599) (lf 3326211)) (node (lf 35736342749209) (lf 1925339) (lf 7584161893) (lf 117657408552976)) (node (lf 127555161342088) (lf 14430150867) (lf 8855513644349823500462) (lf 125356405981236))) (node (node (node (lf 1253513) (lf 139654083887216) (lf 1253513) (lf 1253513)) (lf 4094124083) (lf 139103053766869) (lf 17114816699)) (node (lf 18143619768341) (lf 15369609413) (lf 123710025113761) (lf 3326247)) (node (lf 88521357598865) (lf 15906480269) (lf 1941739) (lf 125354526933016)) (node (lf 7315365933) (lf 8117540287063797563540) (lf 132507057660081) (lf 16107044928))) (node (node (lf 7674638247921714299016) (lf 68723839311917) (lf 9298154428528259072156) (lf 9335178535360133824700)) (node (lf 120407194837147) (lf 13893165191) (lf 59930162520133) (lf 3342663)) (node (lf 55528894275589) (lf 14966972615) (lf 132507057823949) (lf 126454307012636)) (node (lf 7449468967) (lf 122060287959250) (lf 1007667) (lf 16107044931))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047249022) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 14564384981) (lf 2007251)) (node (lf 3422724115) (lf 103916399665309) (lf 53332690001999) (lf 572024230805094494)) (node (lf 981886983952629915) (lf 127008023044231) (lf 4280113054993776934948) (lf 3293515)) (node (lf 12148056197) (lf 1712209) (lf 139104127590605) (lf 98966650126366))) (node (node (node (lf 13221601413) (lf 138552827412566) (lf 13221601413) (lf 13221601413)) (lf 1466419) (lf 14967087323) (lf 8389566517)) (node (lf 46732801122309) (lf 11732417495893935505438) (lf 140202833862875) (lf 141304291885296)) (node (lf 3468132018089646800910) (lf 745549) (lf 4353927053985891008550) (lf 3252619)) (node (lf 15503581351) (lf 132505178579089) (lf 110620845065368920025317422) (lf 1597475))) (node (node (node (lf 10268778631) (lf 15772467302) (lf 10268778631) (lf 10268778631)) (lf 1098981675319459988) (lf 53332555767837) (lf 2056315)) (node (lf 117110136348821) (lf 811075) (lf 9371954918371161129118) (lf 3227927)) (node (lf 53328528777241) (lf 7315529805) (lf 16175145191) (lf 131951059927056)) (node (lf 1433773) (lf 14698569875) (lf 508967238281003088) (lf 138550545711156))) (node (node (lf 918828892453707908) (lf 12685107355) (lf 123709890928797) (lf 563017031416119356)) (node (lf 119307280490633) (lf 125908377247941) (lf 9445746397716005191888) (lf 3277107)) (node (lf 123705863938193) (lf 7449747535) (lf 68727060930661) (lf 138548666662936)) (node (lf 12684992677) (lf 1761367) (lf 8892402629997261095088) (lf 14362001475)))) (node (node (node (node (lf 1597575) (lf 126458065109076) (lf 1597575) (lf 1597575)) (lf 16040583343) (lf 14564384921) (lf 2056371)) (node (lf 14161191059) (lf 139100905971885) (lf 53332689936415) (lf 572022031244836926)) (node (lf 51129505521685) (lf 13356277897) (lf 9003074085041039229092) (lf 3293521)) (node (lf 125906229502117) (lf 12396716465226540220432) (lf 8855504637150434525356) (lf 116558836432926))) (node (node (node (lf 1105927) (lf 15033262176) (lf 1105927) (lf 1105927)) (lf 12550840499) (lf 14967070931) (lf 16980549861)) (node (lf 117108257235091) (lf 12819226783) (lf 123710025162911) (lf 3162371)) (node (lf 999887088878043278) (lf 1695949) (lf 1044962122311188646) (lf 83572547584016)) (node (lf 15637733541) (lf 8855446076609906966672) (lf 132507192058031) (lf 16912449571))) (node (node (node (lf 9731907717) (lf 16107044971) (lf 9731907717) (lf 9731907717)) (lf 1556646) (lf 51132995575837) (lf 8523833435)) (node (lf 7822230220957683957892) (lf 1859779) (lf 53332689952801) (lf 3326235)) (node (lf 35736342700049) (lf 14027432133) (lf 1908965) (lf 98966247473176)) (node (lf 1925295) (lf 522468140014780436) (lf 141303419363565) (lf 14227767360))) (node (node (lf 927837190414786694) (lf 1548349) (lf 139103053717709) (lf 139105067180221)) (node (lf 118757524668552) (lf 1630279) (lf 9445746397715736690848) (lf 3309887)) (node (lf 303139) (lf 7449862223) (lf 68726792429645) (lf 10469507100)) (node (lf 15906349229) (lf 423386199232135190) (lf 1007733) (lf 15301640259)))) (node (node (node (node (lf 1409392645) (lf 138552693194836) (lf 1409392645) (lf 1409392645)) (lf 35737416605713) (lf 15101272217) (lf 1126034062429536434)) (node (lf 46731190509587) (lf 1135011022429847708) (lf 69825364451359) (lf 1153061709118554302)) (node (lf 121506840682645) (lf 14564335753) (lf 9003074085041038983332) (lf 3318163)) (node (lf 1324083581831888902) (lf 132506252353743) (lf 69826572574823) (lf 126454441230366))) (node (node (node (lf 11208302727) (lf 139653010145376) (lf 11208302727) (lf 11208302727)) (lf 12550824083) (lf 53332555817045) (lf 16443547829)) (node (lf 86321931657349) (lf 1144019321196232862) (lf 140202699612375) (lf 3252619)) (node (lf 1318945) (lf 1794255) (lf 62129454243941) (lf 9664200720)) (node (lf 127555161342116) (lf 5704933395) (lf 140203773452495) (lf 116560312827956))) (node (node (node (lf 10268844169) (lf 17046683755) (lf 10268844169) (lf 10268844169)) (lf 532505) (lf 123709890978005) (lf 16980599003)) (node (lf 47830836371475) (lf 11953868503918561476612) (lf 53332488618016) (lf 3227943)) (node (lf 88521357631641) (lf 15906480325) (lf 909419) (lf 116558433779736)) (node (lf 7315267629) (lf 121510599237781) (lf 141303419347177) (lf 15435874368))) (node (node (lf 97317584773263) (lf 68723570860061) (lf 9298167940976811344076) (lf 9445872513900345131196)) (node (lf 10404369013426366930962) (lf 12027736546106338197510) (lf 15504023779) (lf 3293509)) (node (lf 1351717) (lf 14966989007) (lf 110016824881924623630434348) (lf 117658213859356)) (node (lf 4228259887) (lf 122610110881991) (lf 974899) (lf 1925187)))) (node (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 11879686289) (lf 8255152219) (lf 958549)) (node (lf 46730922074117) (lf 69823350956079) (lf 105784551419033653416149022) (lf 141304359002353)) (node (lf 8117414157133615890572) (lf 1044953874094915720) (lf 4353927054535982596166) (lf 3211631)) (node (lf 1368199) (lf 16174948557) (lf 69826572574767) (lf 138549069316126))) (node (node (node (lf 13356032135) (lf 131956697071716) (lf 13356032135) (lf 13356032135)) (lf 846776247694688404) (lf 51133398294557) (lf 974935)) (node (lf 117108257235077) (lf 1597507) (lf 122609976598687) (lf 3350935)) (node (lf 53328528793625) (lf 1053962173398220994) (lf 132506789404901) (lf 123154966773776)) (node (lf 127555161325704) (lf 14698586323) (lf 9372026984762365821102) (lf 126455917625396))) (node (node (node (lf 86321394720901) (lf 139654889193596) (lf 86321394720901) (lf 86321394720901)) (lf 4228341811) (lf 121510733455517) (lf 2072701)) (node (lf 2214797333) (lf 13758931077) (lf 141302345490593) (lf 3162411)) (node (lf 123705863954585) (lf 8707854109071898083468) (lf 1958123) (lf 126454038577176)) (node (lf 3984766962290204639244) (lf 9003002018649834406036) (lf 141303419314353) (lf 16912449600))) (node (node (lf 7674638256168252850312) (lf 68723839311901) (lf 1826911) (lf 9445872510601273245884)) (node (lf 102814874558611) (lf 15503909063) (lf 59930430971973) (lf 3162443)) (node (lf 10773132750418740527108) (lf 16040714439) (lf 132507057823917) (lf 15771861020)) (node (lf 7449600047) (lf 118761685926086) (lf 811091) (lf 16107724912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfb2329c55b0ca5 0x91a430c2f1090e 0xa3411fc23f0c12 0x92a0c6c0c3031a) (w 0x61c11f4247845a 0x192434548638186 0x219e1d983f090cb 0x21a633285fb0799)) (q (w 0x21ae2fa85fb0d15 0xfba436c5490639 0x19ea1f7c3f50bea 0xfea1fac67f0c06) (w 0x82c128467b897a 0x21be15886970cff 0xfd4145829303a6 0x1444302851690e3))) (q (q (w 0x145e108806e8a23 0x1a22439c6130a59 0x183434a48758b2e 0x444045810490ef) (w 0x12cc254833e8223 0xf9430383dc90f3 0x19d430683de87bb 0x195433a43e58c62)) (q (w 0xecc1e7487b8c62 0x21fe324866890fb 0x220625582f90801 0x220e06482e307c1) (w 0x1ef236cc7210db1 0x22163e287c70af6 0x147a443c15f01e1 0x10543db488989e6)))) (q (q (q (w 0x223606083de9117 0x1c02447c3b307d9 0x195433c48918e56 0x195414786789127) (w 0x105440548958d42 0x13041fe4897882e 0x1edc3e483bd1133 0x206a44dc7b90f0e)) (q (w 0x1e2244ec417081e 0x227e07887d302be 0x92a450c2b3049d 0x153c3ea48a38566) (w 0x229e20a87ce914b 0x1da2454c54f0a19 0x228c3f048ab9146 0x22be17f83fe915b))) (q (q (w 0xff2458c6490d0d 0x17ec34348b3895e 0xf4a45bc3ed116b 0x22e622383d38c3e) (w 0x1f4a45dc2db07b5 0x105c41b48bd882e 0x230620b8792917f 0x1002461c6550ced)) (q (w 0x231e26088c58602 0x74a446c6391119 0x23260c08189107a 0x224a447c63f111d) (w 0x14e441548cb8d42 0x233e31d8688919b 0x1dd2362c6c501b1 0xf72468c76d0182))))) (q (q (q (q (w 0x55c09748d385b6 0x235e1d484f091ab 0x19f246cc4170ef1 0xfd246dc4350aca) (w 0x30407748dd8af6 0x238631887b691bf 0x238e3e480c11031 0x1a2a470c63311c1)) (q (w 0x14f42e648e58c76 0x1f14060881491cf 0x1b9438b870691d3 0x74a475c1c5065a) (w 0x67c12648ed8b66 0xdb41b888b691df 0x22de180801286e3 0xf7a478c181047d))) (q (q (w 0xfc0dd48f3877a 0x23de0cf824e91eb 0x19e247cc19f0081 0x74a47dc2910c66) (w 0x55c07548fd8cb2 0x1b1e39386c691ff 0x234405c80bb0f6d 0x11cc31883de91a3)) (q (w 0x240e11682429203 0xd3e18f834f0641 0x74a365c6bf0d95 0x16041fa490583c2) (w 0x14f43ae490788ea 0x8d400949098eca 0x243614882429217 0x74a487c199049d)))) (q (q (q (w 0xb2c45b49118556 0x244e30a83fe916f 0x1f4a48ac4f30a0d 0x55c3c9491782ca) (w 0x594075491982ca 0x247625784009237 0x93248fc64f0d15 0x195c21949218c2a)) (q (w 0x249623484e69247 0x13ba372c6e50389 0x1a3a493c15f096a 0x68c0de49298b2e) (w 0xdfc2e0492b8a92 0x24be0f08224925b 0x684181890b0499 0x6ec158892e9217))) (q (q (w 0x19d2497c24f037a 0x21c643889318c12 0x24ce27985970a3d 0x17b249ac221037d) (w 0x24e62c189378442 0xfc249dc6030d31 0x1e34009493d90d6 0x8b4319890c8f1b)) (q (w 0x24fe23888d2921b 0x3ca4a0c05901d5 0xb842894943816e 0x251e32a8694928b) (w 0x1b8c4a4c7270d69 0x7ac2c8494b800e 0x74a2c8c50d0a26 0x90c4a6c289051e)))))) (q (q (q (q (q (w 0x1c4a48702929f 0x183c34e4949865a 0x254e393870292a3 0xfb24aac5f90a09) (w 0x10ca4abc6430912 0x14324acc0fd08c2 0x9bc15e495b8b0e 0x257e2c3850e92bb)) (q (w 0x258611b86590c2d 0x258e145829303a5 0x24235ec6bf0d79 0x17fc28146bf8462) (w 0x79c0e94965879a 0x91c12282430552 0x2c44864967845a 0x25ae11981d292d3))) (q (q (w 0xfb24b6c0c31219 0x19924b7c3b30c86 0x195c30b49718c92 0x25d605283ce92e7) (w 0x178a4bbc62d088e 0x164c4bcc5eb03ca 0x19740e9497b8bc6 0x25fe1c684d492fb)) (q (w 0x135a4c0c09d0ed9 0x1ad40034983870e 0x189433446b58d6e 0x17ac1a985928d6f) (w 0x3ec09845938bca 0x261e1a58664930b 0x26260d3896b0495 0x74a4c5c22d0481)))) (q (q (q (w 0xa64344498d833a 0x252e4a581c4931f 0xcb2371c6e30389 0xa1c0e947038e06) (w 0x1f6c3b78991851a 0x26562fd86689327 0x3f42194997879a 0x25824ccc65b0976)) (q (w 0x79c1214961878a 0x260605089809337 0xf424cec5890a1d 0x51c3b7499f85a2) (w 0x17f434549a182a6 0x1ac435780069347 0x1ac622383ce8d5f 0x25ba4d2c44709a5))) (q (q (w 0x158c4be496f8912 0x269e32a869692fb 0x144a4a7c22d129d 0x159c33249a985d6) (w 0x1a724d6c6231357 0x8d430b49af8566 0x3e404849b18782 0xf0411a80b31367)) (q (w 0x18b4223887c936b 0x26e6026807a936f 0x1fa4dbc0a5136d 0x11cc1ef49bb80ae) (w 0x26fe09d84d2937b 0x1c524e0c3bd07f9 0x26e2448c32d1122 0x824037405f80be))))) (q (q (q (q (w 0x270e10c82bc9373 0x228a4e2c2810edd 0xa5a4a8c2b312a2 0x88c4dd49c783ce) (w 0x272625784e89377 0x1a2a4e5c3c50c2d 0x1ada4e6c49d0542 0x1ca35bc28108a2)) (q (w 0x17fc28f49cf8412 0x165c34349d187e6 0x275622883ce93a7 0x275e0e381c9056d) (w 0xfea4ecc5b903a5 0x12941fd49db8956 0xf141ff49dd8786 0x22b6456878893bf))) (q (q (w 0x19a24f0c4f30a41 0x18944f1c64908a2 0x22b606988ac93cb 0x8fa4f3c03f0499) (w 0xdfc2df49e982ee 0x16842d188ea93d7 0x27be27b852c93db 0x27824f8c03701e1)) (q (w 0x17e428f49f38b2e 0x11a41ce84f093eb 0x1f0c43c878693ef 0x14c4a148798f6a) (w 0x27e62b386669287 0x27ee2ca82ef0a65 0x209c42f849d0f3d 0x3c400e80ec93fb)))) (q (q (q (w 0x90c13189c693ff 0x69c12449c7848a 0x280e30d887e9403 0x18ec4324a05886a) (w 0x282620289c0940f 0x11441d9861b079d 0x28362bd86769417 0x283e40a8597101d)) (q (w 0x932494c63b1251 0x80c4824a11845a 0x284e01c852e920b 0x219a50ac61f13a9) (w 0x3041f04a178c7e 0x286e2cb88b09433 0x287630286130481 0x181630286130489))) (q (q (w 0x100235ec6bd000d 0x6a41264a1f895a 0x288e32189cc9443 0x2442512c263056d) (w 0x64412249118562 0x19544374a278c6e 0x91c103824c90df 0x19640e98207845a)) (q (w 0x28ae01b824c9453 0x289612382071449 0xff24cdc99b0489 0xa641274a2d895a) (w 0x1a3c518c195145f 0x28d62cb85c89467 0x21fa4f4c26f13d1 0x13940794a3784fe))))))) (q (q (q (q (q (q (w 0x93c104813289cb 0x24441234209855e 0x28ee27985229473 0x273632186491399) (w 0x90c10389671449 0x21bc4a64967845a 0x8cc125486f845a 0x18b405289d4944b)) (q (w 0x1a642d9897c8c5b 0x254c37a49d58d36 0x228a4a9c2d9065a 0xab434c4a3d845a) (w 0x145a51fc97d03a6 0xec4e74517870a 0xee01d89b8939f 0xc222e0c55f0b81))) (q (q (w 0x157c2de43098596 0x13e616784f88b7b 0x2202176c2c905d9 0x157c2df48818816) (w 0x163e2ae858e8b7f 0x24b22c6c55d0b19 0x157c4f5492d8abe 0x15ce2aa85729373)) (q (w 0x15da2bcc5550af1 0x15542ba45778aaa 0x5c60b881968aeb 0xb620b9c1730455) (w 0xb0c17a41978582 0xb6616182f68457 0x16a20bfc16f02fd 0xb0416b42f58aae)))) (q (q (q (w 0xbde2ab85a685af 0x225227ac55909e9 0x12c49545a78c66 0x2256317895e8b53) (w 0x2672495c6351289 0x58c02f49458c5e 0x257e31a89a880bf 0x21d24cec6391431)) (q (w 0x191443048758c82 0x26a629b89f290c3 0xdc2485c2cb1215 0x112c4df43718932) (w 0x253e319894e93d7 0x21c24f6c55713d9 0x1aec00348718caa 0x1ace35980068d77))) (q (q (w 0x712003c6b9000d 0x1b840e246b98dbe 0x1b7e3738172838b 0xcb20b9c6e902e5) (w 0x1c0419646e18dfe 0x1ba6382832c8dcf 0xcb237fc7070659 0x1c6427a432d8e12)) (q (w 0x194e396865289eb 0x1b8235cc7290d71 0x1cac35946e18e52 0x71639581c48d67) (w 0x1b42373c72b0dcd 0x1c9c36b46d18e4e 0x1bd639386f48daf 0x1a37dc7270df5))))) (q (q (q (q (w 0x1c8437440078e42 0x1bde38b86f68dd3 0x1aea380c7170e1d 0x1c5c37f46bb8e2e) (w 0x1b5637886d48dff 0x1b72367c6f10d9d 0x1bc436146dd8de2 0x1bc63fd80128d87)) (q (w 0x4a19ac3350025 0xb2400942cd859a 0x1c163d380128593 0x4a383c7f90025) (w 0xb2c00942bf857e 0xb3e16780128597 0x4a198c3310025 0x1fc4009433b8676))) (q (q (w 0x1c3e3f280128e13 0x4a38bc7cd0025 0x201c00947199006 0x1c9e3ff80128e43) (w 0x4a394c7e90025 0x1d54009472b8fea 0x1d563f680128e5b 0x4a3d3c7b50025)) (q (w 0x1dcc00947398e72 0x46008833e8027 0xcfa005c00b067d 0x5d427a400f801e) (w 0x13d64c4824e867f 0xdc23b9c6411351 0x2c16643718c86 0x21dc2d887b5801e)))) (q (q (q (w 0x159428a47cd8782 0x12c43da45158cda 0xefc2ae85810f9a 0x11941ef83e50782) (w 0xb8c16647b58c62 0x11941ef83dd0782 0xb8419147cd8c62 0xc8a3f2c3a90a96)) (q (w 0x1fa62a583a905ca 0x14ba3f6c62313f1 0x88414a47f18342 0xfd433a85ed0cb2) (w 0x1fd62a6862f0af6 0x1fe625384b1001d 0x1fee2cb8a3313c1 0x163c3ffc1ef0cf1))) (q (q (w 0x201e1ab860d1007 0x64a4c4c2030449 0x15242d481bb03c2 0xa5c12149a98346) (w 0x1976307865d1336 0x27ce0c482310489 0xf424fcc9110495 0x15441904a19814a)) (q (w 0x1bfa520c3a91467 0x1efa521c49b092a 0x912522c7c50b2e 0x18cc1168a47830e) (w 0x1f1429e87bc9493 0x210c29e885c9497 0x1976301865c90bb 0x212629c853d1091)))))) (q (q (q (q (q (w 0x293613c827f0ed9 0x293e490819f0599 0x2102401c8030ce9 0x139a528c61b0c3a) (w 0x29562588a53872e 0x295e30e86210f79 0x29661ed83571005 0x6ec12482ab1209)) (q (w 0x16ac2a38873037a 0x6842964a5b8342 0x13dc52fc5ab14bb 0xa41204a618a9a) (w 0xb5e37982d694c7 0x188c28285f90cc9 0xedc1da894894cb 0x299e1c584d6876f))) (q (q (w 0x8fc534c1770a0d 0xf4c1e680930bfe 0x79447e4a6b8c52 0x1a6247ec3f50cf2) (w 0x120c48f4a6d8caa 0xe241c5832c923f 0x135c46d85cc8713 0x121624284d28717)) (q (w 0x195c25c83c312b1 0x8c41e2809091b7 0x29be05880f912b3 0x29c637f871d0af1) (w 0xf42539c4fd0c01 0x10dc1e64a758126 0x29e624184d294ef 0x10dc2424a7b886e)))) (q (q (q (w 0x29f632c8678890b 0x29e2533c44314cd 0xd640334a798876 0x2a0617e831a94ff) (w 0x22ea1adc35b0cf1 0x4438b4a8388de 0x1c82542c00b001e 0x2a1e42c800b001e)) (q (w 0x171a544c435079d 0xa8c3454a8b8aca 0x5d428287a88547 0x165c2e3416f82de) (w 0x2a362b3850282eb 0xb0416387ef1002 0x2a4622284d6951f 0xa12549c6490fd9))) (q (q (w 0x111453242858dd6 0x18f444446eb8ace 0x2a5e2ad8664952b 0x100254cc40707bd) (w 0x19343344a9b897e 0x220a54fc277153b 0x7e434448838c72 0xb041e641f783ee)) (q (w 0x1c6c2bb4aa1858a 0x75c551c5550dc2 0xe3c370870a954b 0x2a9e17f83fa8e17) (w 0x29b2554c69f128d 0x16ac4a34aab8566 0x2abe2ac8504955b 0x2532558c69f14d9))))) (q (q (q (q (w 0x2a5a559c55f0416 0x13cc3004a978aaa 0x15bc1698964956b 0x2a761398a9c956f) (w 0x278255cc0330a45 0x147a0fcc1f903ea 0x2ae255dc36906de 0x16ac2f54ab98062)) (q (w 0x2afe2798502957b 0x2a9254cc3bd1531 0x155c3434aa5869a 0x19444724ac18ab6) (w 0x1a7c3ee4ac3853a 0x2b1e3ef87e1158b 0x205a564c34d0a05 0x1a7c3c04acb8c72))) (q (q (w 0x2b3e17f852a959b 0x2b4631e84f31571 0x28ea569c3ad0639 0xd9c3434a3b8c7a) (w 0x2aba56ac48d09aa 0xb41644aaf8aaa 0x44007870895af 0x16ac3564ad98016)) (q (w 0x278256dc6990d3a 0x18cc5654add8c7a 0x2b7e14c868a9597 0x2a12570c47f0801) (w 0x18541fe4a858fb6 0xd0c1a3896495c7 0x2b96328868892cb 0x18cc14785831185)))) (q (q (q (w 0x18cc34f889295cf 0x2ba600882ca9127 0x2bae1a1834710d1 0x134a4a5c27d1295) (w 0x192c3344aed888a 0x16bc0d3852c95df 0x2bce34f8ae695e3 0x44005800f0e51)) (q (w 0x1cc03e4af59046 0x1a3432082f695ef 0x182c34e42f78d16 0x2bee18083fe95f3) (w 0x1a7c57389110d31 0x194417b4ae78caa 0x1b9c475871f053a 0x2bf61da83cc85ef))) (q (q (w 0x17ce34785f30d19 0x2a9a346c6590cf9 0x1002347c407077a 0xbfc1904aa785de) (w 0x196433b4aff8a8a 0x2a9655284d29603 0x134a581c00f15ad 0xed453b4b058896)) (q (w 0x21640088a8694ef 0x2c1e21a84d2950f 0x157c2b1869510b1 0x2c2e30782449613) (w 0x2c3606380c90025 0x2ba617c830115d1 0x2144008800f0e4d 0xe261c484d6961f)))))))) (q (q (q (q (q (q (q (w 0x220a588c0b50595 0xb7c1914b13877a 0x2c5e3258664962b 0x2c661a782ed063d) (w 0x13e2586c0b51619 0x8418c44f98ac2 0xbb418c4b1b8642 0x2c7e05a83e0963b)) (q (w 0x16f2531ca630485 0x29b44a38b21841e 0x2c961e282cc9647 0x21ea593c5b112f5) (w 0x1a5a594c58108de 0x2802595c5b3056a 0x26441214a01855e 0x27450a4b2d818e))) (q (q (w 0x2cc655087e2965f 0x8aa55dcabb09a9 0x1bdc38e422b806a 0x6c2bac575032e) (w 0x21a237bc3cf03ba 0x15be311856f05a6 0x21a61b383630a3d 0x6641244abb9576)) (q (w 0x2cd625b83fa9667 0x14aa59bc1db02fd 0x297a59cc5ab0a8a 0x27c1e94a5f8a8e) (w 0x16542904b3b85aa 0x19a432385f90d3a 0x9e43334b3d8c7a 0x2d0624584d2967f)))) (q (q (q (w 0x2d0e0ca853b0a41 0x1ba5a2c14d1349 0x1be098812f041a 0xc2250dc6411435) (w 0x159c2e44b4786fa 0x14c05e80f29693 0x2d3620b80ec9697 0x19d25a7c299048d)) (q (w 0x11941ee4b518d4a 0x2d562bd867496a7 0x22ca5abc2071321 0xdc50948b3881a) (w 0x2d662be85ec9427 0xb325adc92107fd 0xe3426b4b5d8092 0xa84248892896bf))) (q (q (w 0x2d8e23f89a496c3 0xfc25b2c6050a25 0xe1c18e4b678c7e 0x1abc379819696d3) (w 0x145e28b869c8de7 0x2dae30f809310f9 0x28d25b6c13709a5 0x183c28b4b6f8a76)) (q (w 0x2dc624584d08a2f 0x2dce11686330485 0x5145bac48b09a9 0x2de6321886496ef) (w 0xffa33fc20f0cfd 0x19144334b7b877a 0x2df609f84d290cf 0xf3a5bfc1471349))))) (q (q (q (q (w 0x76c5514b818142 0xdca5c2c5071707 0x19044e9437186e2 0x274e3118a8c86e7) (w 0x25f2546c3bd07b5 0x244434d86990cfe 0x104417083da970f 0x2e2e1d485ec9713)) (q (w 0x14125c6c0c3144d 0x233a5c7c4f30a6e 0xea427748cf8c92 0x10841e74b918816) (w 0x14f45474421883a 0xac1ef4b938fde 0x18945504b9587b6 0x8c456b4b97888a))) (q (q (w 0x2e661f1823f0486 0x2d1245cc09d1171 0x11445504b9b8912 0x8440994b9d8c4a) (w 0x104c4464b9f8d36 0xea420584e69743 0x31417183dc9747 0x286650c8770818b)) (q (w 0x16dc295c2fb0a55 0x2e9e0c4823e974b 0x255a5d4c5ab0d29 0x1a6a5d5c2c50586) (w 0xafa5d6c5b10962 0x28da5d7c0110016 0xdec0994a378c36 0x2ec602e80ee86f7)))) (q (q (q (w 0x1fca5d9c2e107c1 0xf443f14bb59476 0x2c7658d8b1c976f 0x2e2c1d4840b0b02) (w 0x2eee04e83d09773 0xffa5dec39909dd 0x3a25dfc3fd06fa 0x2f0e0ae8bc180ae)) (q (w 0x2f161ef835507c1 0x13ba5e3c14509a5 0x2c8434c4bc982c2 0x18d45d94b218d2a) (w 0x2a0e3188a829767 0x26f25e5c3bd080e 0x10244dec6310176 0x10d45b64bcd877a))) (q (q (w 0x2f3e181831e96db 0x14ba5aac62f16a9 0x2f4618184f70346 0xf72467c597119d) (w 0x2b44ac4bd385c2 0x2ebe0078bae92b3 0x2eba580c57b1601 0x80c2f44baf8fee)) (q (w 0x1fa602987e897ab 0x144a5ebc3c11765 0x12944914bd989ee 0x28363178a0c97b7) (w 0x2f7616082c514e9 0x2f7e253865b0865 0x2f861bb83790d35 0x2f225f1c05d0641)))))) (q (q (q (q (q (w 0xf0c1fe4bc9896a 0x2fc05782be97cb 0x19541488a0c97cf 0x152c170831897d3) (w 0x17925f5c2f90726 0xddc18d4bed8b6a 0xafa5f7c4010092 0xf325f8c04700a2)) (q (w 0x10244794bf3888a 0xb8454648f38182 0x2fd623f8be4951b 0x14325dbc0c1176d) (w 0x24c0774bf78c22 0x18dc05689f297f3 0x94c3d98bf113e7 0x2ff611a824c97f7))) (q (q (w 0x1eca5ffc3a90645 0x1f8c0608c0184a6 0x3bc04987cb07a2 0x2eda601c2c1058a) (w 0x2ede16082c50126 0x2fee3e58bfb1805 0x2f5a601c1a10375 0x1240784bd7815e)) (q (w 0xf743398bf6980b 0x8b40608243133a 0x188440087e30f66 0x2fec30c861b0c3e) (w 0x244427a4bf78a9e 0x103c3f34bfb8fee 0x30265fb863f180f 0x61412686090a25)))) (q (q (q (w 0x150c27b8bfb0342 0x2fdc5d58c0697f7 0x1faa5d5cbfb100a 0x2eae5fb8bab082e) (w 0x6ec3e581891801 0x15ec34f867497f7 0xbd2603c62f0caa 0xacc3c54c0b83fa)) (q (w 0x122c2ca86550d3a 0x147c400880508fe 0xb0c5cb895707da 0x1432606c2c7058a) (w 0x184c34c869d0b9e 0xacc451860f0c12 0x201423f848b0f16 0xb14161895707da))) (q (q (w 0x303429a853b0ffa 0x10543f587e70fc6 0x30245fb8417081e 0x2a3a2e7cbab0fe6) (w 0x2ed2547c7ef0c52 0x1e2c45081950342 0x255c1f688050916 0xb14161863f0a7a)) (q (w 0x25425d5c5cf0fde 0x122c402878b0b56 0x1fcc1f6847f0912 0x18fc3fe82c50586) (w 0x654450878a92a3 0xfb451d88050916 0x18fc16282c312ae 0x2eac4a8c9510a72))))) (q (q (q (q (w 0x1dc25d5c5cf0fde 0x20045d78b0508e2 0x3b43188427026e 0xdf423f83e107ba) (w 0x10241de83fd07fe 0xf6a238cbab0fce 0xe430480f116da 0x11fc2388be713ce)) (q (w 0x10241de83fd07fe 0x2ec2238cbab0fce 0xb0416283d10126 0x1dc25b6c7e30c3a) (w 0x20042b2867d12c6 0x2e5c2818435088e 0xb1c16087f71662 0x2cc630e81990fc6))) (q (q (w 0x11c45b6c40f16d9 0x173c3f78bab0fce 0x2e5e02e832288e3 0x1fbc29e87fd0752) (w 0x1ff623887eb0b9e 0x28625d5c2530f95 0x14d43fe4a1982ca 0x119431883da8ffb)) (q (w 0x1194350887a975f 0x2f9e0d0824c976b 0x2fde06086390489 0x11c43f584170ff9) (w 0x2e745ab877088e3 0x9143f186331002 0x141c0bb8bf7047e 0xb1c16087f7176e)))) (q (q (q (w 0x8b42e787ef0c3a 0x11c62388bab0f66 0x259a2e7ca6917ed 0x30431c899b1472) (w 0x3ba3fec22d0fee 0x3002010c0210056 0xfb23fec7cb0ffa 0x200616282c30916)) (q (w 0x93c119820f03a5 0x1fdc0d08185049a 0x8d45f881ba94d3 0x684296824d14d2) (w 0x18dc1224a6989ee 0xc540744b57845a 0x1f9a5cec47101da 0x3bc3c5840f1002))) (q (q (w 0x18f45ce805d02ae 0x111c3b883d10126 0x187c16082c51542 0x1dc63f987fd0fc6) (w 0x18dc0c480ad0489 0x1dc653487708fe7 0x105c534c05d01e1 0x1f8c30f8bdc9757)) (q (w 0x28645ce4bdd8ffa 0x8d43f987b317ba 0x187c16082c5057e 0x1dc43f587fd0fc6) (w 0x11c617284708ee3 0x1dc40cf804717f5 0x2cc2238c54f08e2 0x2db43f347718c12))))))) (q (q (q (q (q (q (w 0x11c43f787fd0c7e 0x1fbc3fe8b6c8fe7 0x1dc44504b3188e2 0x11c43f787fd1146) (w 0x255c3c588050caa 0x254429e8a8f1002 0xb141618b310fce 0x11c43f787fd0fc6)) (q (w 0x187c5db44718fe6 0x105c5d887fd0fc6 0x3b23b8c4710fd6 0x187c16082c51432) (w 0x1fac20b87fd0fc6 0x29d43b887b308e2 0x1f8c30f82c1058a 0x65429344718ffa))) (q (q (w 0x1e2e15982508ee3 0x93a3f1c18916ad 0x95c3e547eb8342 0x2c9a3f7c4710ea6) (w 0x1fce351832f072e 0x3c00580110e1d 0x2f438747fd9026 0xc1c5924801815a)) (q (w 0x16fa4a8c40107fa 0x8bc12045bf840a 0xbc44b74a198312 0x67410e81bc94eb) (w 0x2c961d983f2951f 0xc8c1bf80390611 0xf641764b278632 0x16ac29843d98056)))) (q (q (q (w 0x2d5e148876e9663 0x147c29181fd02e1 0x2e7627b87f096db 0x2ede0aa81450e65) (w 0x1a360e989630d19 0x2f7604c80a70d79 0x1cb25f8c445132d 0x1d8c005800f0022)) (q (w 0xf0405a86be97f7 0x11641e18bda9803 0xe441ce800e97b7 0x303648889a69813) (w 0x7bc607c26303a5 0x2c3a608c6790cea 0x2a32587c8510016 0xf0c59a4a8d8c6a))) (q (q (w 0x17420a80f2966b 0x304e06983f081e7 0x6e260ac3b30c7e 0x305e0278183043e) (w 0x2e7260cc40d0801 0x118c45d4b9d8a86 0x8441c285bc9177 0x306e1b182d8870b)) (q (w 0x127431d82a11279 0x307605e8a26927b 0x5bc2b385510f59 0x324523416f8f52) (w 0x23bc38247a98c72 0x6bc48882488f5b 0x8b43d582451336 0x1d3412b87a4835f))))) (q (q (q (q (w 0x2c4e2038b12948f 0x306260fc14d1609 0x153c0b74c21895a 0x1c120b7c61b0a6a) (w 0x2b412680bd033e 0x1ebc319822d035e 0x2f452441af82de 0x18cc3d589669847)) (q (w 0x1d340b787af035e 0x1eb20d7c7a504ae 0x1d3461181af015a 0x5bc3d787a504ae) (w 0x78c607416f845a 0x61c028823f037e 0x1740df41af8f56 0x2644131829703c6))) (q (q (w 0x1eac122823f0c66 0x8b4123820702de 0x259c30380908e9b 0x60451c81d304d2) (w 0x1eac0d787050e9a 0x67c123820702de 0x1c120b7c22d049a 0x67c0b780ad017a)) (q (w 0x6da0b7c22d049a 0x34c49e41af8406 0x5be0b78a468e0b 0x27ba3a6c09d1415) (w 0x187c43e47ab834e 0x1ebe45a83f08f5b 0x19f226cc4d901d9 0x2b3a45ac56504de)))) (q (q (q (w 0x11fc1b9493d89ee 0x1924244868693df 0x21f6222887c948f 0x134a567c04701d1) (w 0x4fc5a04c2582a2 0x5bc12987a29683 0x1e8e20a8bb082df 0x6fa0b7c16f0f49)) (q (w 0x8cc12447a58306 0x235e20b88d6984f 0x7c61ae81f10b1d 0x19e21aec05d01d1) (w 0xddc2784c2988da 0x30b624484d29857 0x13c2617c64f0c01 0x28ea618c3a90822))) (q (q (w 0xe8c2f64a3b8a72 0x103c4574c338b02 0x30de1e28a4e986b 0xcfa238c4710ea5) (w 0xd541ec42c7858e 0xf660608800867f 0x2f5a3a9c4071519 0x18e44794801882a)) (q (w 0x1f9620887e491e7 0x2b7252ac6a314a9 0x14e45684a8d8a72 0x2b7631a8b8895a3) (w 0x1fa2580c62f1601 0x1a7c5f447e9882e 0x2a3e2a38a8e9713 0x28625ebc40717d5)))))) (q (q (q (q (q (w 0x10443e64a198c6e 0x24ce29b89328f9b 0x15ba32ec6550cb9 0xce43f9456f889a) (w 0x1ed635187b48fe7 0x265a4d4c0091351 0x155453849978c4a 0x2ade3128ab694e3)) (q (w 0x2cb2314c62912c9 0x17c44ca49658c72 0x29465288b928be3 0x2742596c6391731) (w 0x14f44e949d18c8a 0x2c9631f8b2493a7 0x1eba575c62515d5 0x1a945dc47af8c86))) (q (q (w 0x2cf630d8b3c9727 0x291a499c6411265 0x12c4d44a478c86 0x2ade2268ab69353) (w 0x2baa314c3450c51 0xac58c4aeb889a 0x293c1ff4b99863e 0x110c1964bb993be)) (q (w 0x445814be9886e 0xfd40f8811e9607 0x1bce0b786f283e3 0x19d25f5c6a1128d) (w 0x11b43b74c399512 0x195c23088fa9877 0x30fe27c8616987b 0x2b62620c3a909d9)))) (q (q (q (w 0x195430b4ad9907a 0x160c14783f49887 0xea420884e6988b 0xc60188524988f) (w 0x217c624ca3d0f3d 0x67c0dd4c4b8f8e 0x240674c4d808e 0xbc44a4400d801a)) (q (w 0x5bc43383ed01a2 0x1b9c38a84a0819f 0x219e21a84d68943 0x4224a4c0c91621) (w 0x426099813502ae 0x1bcc196843d0799 0xf32588c16f0d7a 0x252a4c3c44d130e))) (q (q (w 0xf3c1e686690036 0x1b04054494b82de 0x1ea2357c16f0d5e 0x112c50146c1845a) (w 0x313e0a584d68f53 0x3146248848b1051 0x31443c884890f41 0x314e2dc869c98a3)) (q (w 0x27624aac9550fd9 0x18245f349d98abe 0x30ae61584ea98ab 0x7d60fa81fd0b95) (w 0x171c2e581d714e1 0x8340f68c0e83af 0x4c446a81190236 0xd2c2b588ea8233))))) (q (q (q (q (w 0x7b60b785070a0a 0x1a1a4eec2ff13b9 0x1eba607c64f0926 0xb623d7c0d3093a) (w 0x12644754c578dfa 0x2aaa62cc16f0926 0x162433a4c5b8d42 0xd142694c5d9006)) (q (w 0x5bc4f64c5f89aa 0x1e0b7800693db 0xeda359c16f0d65 0x5bc35e43b782de) (w 0x1ad60b786b48d7b 0x1b9235dc16f0d75 0x5bc37146e582de 0x1ae60b786b88dc7))) (q (q (w 0xbda0e2c16f0389 0x5bc47542f782de 0x5be0b78bdc91d7 0x6f22fbc5f71345) (w 0x27b24d1c047033e 0x150449e4bdd82f2 0x1c2c10b88ea927b 0x318626a8c5f0e17)) (q (w 0x13dc0d085430a59 0x183c0cc824c98c7 0x74a632c67d0d1a 0x183c32c824d0332) (w 0x19e42bd86aa98cf 0x31a6633862f18ca 0x5c2635c05701e1 0x17ca636c6e30dae)))) (q (q (q (w 0x3c3aa4c6f8912 0x31c641880110016 0x31ce2c0839f0bc5 0x2fea63ac6bd0659) (w 0xff263bc47508c2 0x19f43b34c79878a 0x11e263dc435088a 0x31f633b83f50cae)) (q (w 0x14b2498c60f1261 0x14c263fc6130a92 0xd942e34c81931a 0x1b12641c59d0d0e) (w 0x73414a46b38d66 0xc1c29746c5838e 0x2143574c858346 0x121c2408702990f))) (q (q (w 0x322e321891e9913 0x93c4fc819912d5 0x3236488869c92d7 0xf72647c445178d) (w 0x324617180bf082a 0xb8c1ee801d0635 0x190c24e8c129927 0x14ce0d085329827)) (q (w 0x297264ac445079d 0x1d8a52ec5610abe 0x2e43b14c9781e2 0x1c0c37d82d89933) (w 0xb8431a850c9937 0x2d2264ec5610aba 0x2a9c2924b498b2e 0x327e1778932954f))))))))) (q (q (q (q (q (q (q (q (w 0x328602e840f01e1 0x15842b183bd0c2d 0x315a651c639045a 0x2dc0744c578d7a) (w 0x2b405e86f0994b 0x32a605782ca994f 0x892655c0af01dd 0x1e6a656c3210756)) (q (w 0x11fc245869d0566 0xb2a657c55f0ac6 0xb2a658c02b0116 0x58c07580b70156) (w 0x32d612987c29967 0x23242874cb7845a 0x15740e881cf107a 0x32643bf4cb98ac2))) (q (q (w 0x18c41de8b949933 0x24841fe4cbb88ca 0x32fe12b8762997b 0x32de3ed8cb717cd) (w 0x14ce2b0855f0a65 0x330602e8417110d 0xf32656ca411959 0x94c3ed4cc3886a)) (q (w 0x331450887c2998b 0x20f431b8cb8998f 0x7640ee85049973 0x327664e883c9993) (w 0x7fc4754ccb8a72 0x2d2629b8b48999b 0x333e02881870375 0x1bf2668c0590641)))) (q (q (q (w 0x32744094cd38d7a 0x334264ec61f0c3a 0x53464c4cd1881e 0x33560558bc29933) (w 0x335e325843d0cc9 0x325e09b8153192d 0x15740d981ab0a1d 0x336631a8cc70ac2)) (q (w 0x104451d82ef1959 0x73c0d881950396 0x32dc4238cc70366 0xaf2656ccd9107a) (w 0x2a8c34d86630532 0x76c20e834d08fe 0x141c28184d709aa 0xc8416883870bc2))) (q (q (w 0x84c3fb855f063e 0xdac2798c9d0362 0x28ec177863d13c2 0x336441e81b31996) (w 0x331c0ca8cb7108e 0x32b4418874502aa 0x73c11285c30fb6 0x105465f46638396)) (q (w 0x1f6c42c866319b7 0x336e66d87da8cc7 0xa6c25183e90c01 0xaf438a826104be) (w 0x107413786e711d6 0x158c26b84d50716 0xdac10987f70aa6 0xc841c389e10b36))))) (q (q (q (q (w 0x327428185690ad6 0xb444e988550c62 0xbbc0d88cdb063e 0x1f6c65688311476) (w 0x331c0ca81b31996 0x198c11188510c7a 0x211c66c883d09e6 0x20c466d8c97196e)) (q (w 0x331c0d887db195a 0x2a8c13982bc8537 0x10741a6868513da 0x140c26b84d503b6) (w 0xc8416883870a0e 0x1fdc66d8155063e 0x13cc64e81b10426 0x1d1451d82ef0b42))) (q (q (w 0x27842cb88510446 0x6cc665863d0fb6 0x336441e8cc7032a 0x9ce65b88470536) (w 0x9cc41884111481 0x28ec2cb82ef10a2 0x332c41e829b13c2 0x6c40ca81b319b2)) (q (w 0x32dc423863d198e 0x28ec1778a4084e7 0x331c0d88195108e 0x32e465a429b996e) (w 0xc82251c53907d3 0xa6c11283ab0366 0xbbc0e781b10396 0x65465b88471476)))) (q (q (q (w 0x94c3e18cb9198e 0x105c3ed8cc70366 0x6ce0d98cc68363 0x1f6c41881b1197d) (w 0x13ec0d983e88363 0x166c47541b38fb6 0x1dfc05c835c844b 0x4dc0a9814d0ec6)) (q (w 0xaf214dc7db0362 0xa6c3258571199a 0x15bc54e86690cda 0x9bc3198855088a) (w 0x8b4653823f048a 0x6ac3e18763033e 0x28ec1b5825304ae 0x6cc41e853913c2))) (q (q (w 0x9cc409861f0362 0x84c3fb85530c7a 0x65465b88470fb6 0x54c64c41b1998e) (w 0x9ce32486668367 0x134214dc43913d9 0x192c47543e98912 0x15ac2b488ea8aa7)) (q (w 0x57c4ff89508ad7 0x166e0ca8a8c8adf 0x198e2838b370a05 0x1c6a369c6d302fd) (w 0x32fc3ed47158d72 0x1fde1798a3a8ec7 0x141a41ec6311531 0xa7457249518032)))))) (q (q (q (q (q (w 0x272620589c89533 0x1eb2572c3ab09d1 0x1af264bca1701ba 0x154a64cc0d101aa) (w 0x9d433345538c9a 0xbbc29942758c9a 0xacc2624533908e 0x157c2b186971612)) (q (w 0xce642c833d0672 0x157c2b186a10d29 0x12246578858867b 0x19941a285c69613) (w 0xa743724c9d8ada 0x27d443a46e5853e 0x2b4459249f58b2e 0x261e1d98986964b))) (q (q (w 0x64c0da4cad8c36 0x32de20b8762995f 0x3b40788047194d 0xadc1234cb98ec6) (w 0x7440e78cb902be 0x73e3408cb70ec6 0x32fe12781950a49 0x1f0a663c4350f59)) (q (w 0x20c40e787c3998a 0x1d8c26c833c839f 0x158c2ae86330cea 0x6b411f433d8d42) (w 0x329c19e80ef052e 0x32e41268165033e 0x8b43b181d10396 0x73c42c8831196e)))) (q (q (q (w 0x5543a241cb8f86 0x72c1c383ad09aa 0x17e429041cf8bce 0x211c0e8c59706e6) (w 0x18fc12787eb032a 0x255a14bc1cb0912 0xa6443589290a66 0xa5e0e58489052e)) (q (w 0x15742af8551039d 0xa5c42881b18362 0x204a0e7c1cb0912 0x73c3ed4297934a) (w 0xa5c3bf41cf90b2 0x185c52789690782 0x15842b18c230c66 0x8b43b181cb1612))) (q (q (w 0xa5c0d886ac852f 0x2c2451e879b028a 0x73c34083e70672 0x32d43ed81cb0996) (w 0x14465241b18fb6 0x7ec0ff8520839f 0x13453786f0852f 0x1e6c3bf8745006e)) (q (w 0x5340aa81b301d2 0x72c3b18137028a 0x1dfc48688548367 0x329c26989a5088a) (w 0x204c12681b311de 0x1d8c0e58ca3045a 0x6ce65a81b11046 0x1f6a19cc0bf01dd))))) (q (q (q (q (w 0x103c5d841b38366 0x13660a589a4867b 0x26ca299c1770369 0xf4097455d846a) (w 0x1d8c05c833c825f 0x1f6c65a81b11046 0x103c180831a8abf 0x329c1e9804705a2)) (q (w 0x6c441187630126 0x1d8c26b8387067a 0x1f6c0a681b11046 0x72c2af877f088e) (w 0x27020e5c7db196a 0x72c40983d38812 0x11fc0d888230ec6 0x128c42341b18366))) (q (q (w 0x1f6c0d8853514ba 0x6ce0198c868363 0x306a0e5c4b518b5 0x1a8453644a399a6) (w 0x1af417983f28abf 0xa4461445619932 0x2b241e645638d4a 0x1b7c30046f185a6)) (q (w 0x2c920e1c55b0386 0x1c4422a46df85e6 0x1ac18447118dd2 0xe0618e807f0702) (w 0x70a22ac32908a9 0x10f457741c38ab2 0x10dc38147458c3e 0xfb462f84d306c6)))) (q (q (q (w 0x1d8e1d9863f09aa 0x32245f4862909ad 0x1c0e18763090e 0x187c06a8c990d6a) (w 0x70e0a983b30c7e 0x1f723bfc5710ccd 0x1954449867d1516 0x5ca3cdc6330fc2)) (q (w 0x18fc60747c384be 0x19f432386868fb7 0x1e2e116878a8fd7 0x1f82409c64d0ccd) (w 0x135a411c7890f16 0x194c30048318686 0x173610c85cc8ca7 0x211e3c388a30f91))) (q (q (w 0x1f1c3dd81cb0f91 0x1aec0b948518f0e 0x19244c3832c90ab 0x135a42cc4930932) (w 0x9f43bf49b382a6 0x270655a82d88eff 0x1c0c35e86fb0112 0x22c4324836b065a)) (q (w 0x28f43c94a5d8066 0x1f842d38a38956b 0x28e2564c1b10fbe 0xea418c4a398362) (w 0x14743004aef8a8a 0xca420f8c0f05b2 0x15ec2a585ec883f 0x2c9605c890c9613))))))) (q (q (q (q (q (q (w 0xc6260dc65516a9 0x23ec35585d90bae 0x18cc265843518f6 0x1d9c22387490522) (w 0x2c943b745d7888a 0x2c943c24c298fbe 0x1f7c5ab879a98b7 0x1b2c00180d88f37)) (q (w 0xdac63dcbe912a6 0x11c42eb86470d0e 0xcc177834905a2 0x31ea651c681086e) (w 0x31ee21b834908e2 0x32960e88a311251 0x30a63d88c290ea1 0x92a514c1b11451))) (q (q (w 0x31d256fc64715be 0x329e051843f089e 0x1cce0af81690e65 0xcb2151c6510545) (w 0x17cc345836b0c9e 0x165c6078952996b 0xdac3884cb785e2 0x239647285f30c9e)) (q (w 0x1a1c3e1836b0dfd 0x17de56085fd0bee 0x32d41b1812509a9 0x194412d868a824b) (w 0x110c0928be88bfb 0x59446b41259582 0x1f0e0d88c0c8ca3 0x1c0a488c1b11221)))) (q (q (q (w 0x1442606c44d087a 0x1f4a65cc57b0a96 0xdb40944c3b9876 0x436087810d194e) (w 0x1bca087c32508a9 0xc961e783d10692 0x1f721b6cc07109d 0x11563ef87d51836)) (q (w 0xf341f6801b0365 0xecc31f861f142e 0x51435941b388e2 0x1a8434f8832980f) (w 0x329e34f8aaa9837 0x23b2662c83f0f2a 0x79c4ea894704c6 0x6c432a8a0d1972))) (q (q (w 0x1946236865091db 0x1e5a665c15f0ed5 0x1f4a556c69f155a 0x1a843e94ccd8d4a) (w 0x1e2266cc7e119a7 0x1e2266dc655135e 0x3641f94cdd9556 0xcb436483690936)) (q (w 0x11c41d9816f000e 0x1f12003c099014e 0x1432364c7bb0d4a 0x57c5a64cdf8c16) (w 0x1f8451e878899c3 0x14fe29f850c99c7 0x14fa672c6470d29 0x22143e2862f09ee))))) (q (q (q (q (w 0x74a29fc7bd0f7e 0x6c443841d38362 0x13d60d884f490e3 0x258a2c9c1b10b25) (w 0x6c44c848858362 0x16460d8859092c7 0x253a4bdc1b112f5 0x6c4482494f8362)) (q (w 0x25360d8894c920b 0x259a4c8c1b1147d 0x6c443749678362 0x27e60d889f890df) (w 0x2a51fc1b114b5 0x6c447e400b8362 0x3e0d8800e91fb 0x1fe2008c1b10021))) (q (q (w 0x6c457347f98362 0x25960d8896494b7 0x2e1a573c1b115d1 0x6c46084ae98362) (w 0x30260d88c08970f 0x462346c1b10d19 0x6c458141198362 0x30460d88c649607)) (q (w 0x3202632c1b11919 0x6c44c64c818362 0x25ae0d8896a931b 0x31a2633c1b118cd) (w 0x20c419641b18362 0x11c435786bd029a 0x2a5c42946af8036 0x2fce30f8bf29063)))) (q (q (q (w 0x31a623880850d65 0x323600d847112a5 0x20da673c4450f59 0x1e9a674c7bb156a) (w 0x28f43c24ceb8016 0x2e9c4154ced8ed6 0x29944f4866c99df 0x198453949e98ace)) (q (w 0xa1635c82848cc3 0x258c35cc67f18c9 0x91411f8603051a 0x20dc3bc822d0172) (w 0x19b2539c75b0f76 0x2532678c61f08a2 0x266c1218c650cfe 0x20dc116865519e7))) (q (q (w 0x33844fe4cf58c66 0x1a624fec767106a 0x19542d38cf79222 0x1da43b38cf98d42) (w 0x1caa67dc74f0eb6 0x33f60058011001e 0xb4c67fc5610659 0xf3c1e68aa1012a)) (q (w 0x18fc30f83b31676 0x135c1c383189a03 0x340e3eb87dd0a8e 0x1d0e3a1805b0635) (w 0xe343a185490631 0x37c68184d7070e 0xcb464c83f305de 0xf3468082d105a6)))))) (q (q (q (q (q (w 0xecc3e58b3b079e 0x1204243863f0c3e 0xf9c26584190ea2 0xdbc44440df8792) (w 0x2a8416984a106d2 0x18fc30f83b3079a 0x1f5c0d088228e87 0x7040b847438e86)) (q (w 0xbcc35d88550db6 0x1aee27988890a42 0x7040fe87f710a9 0x158439286bb05ea) (w 0x180459d83cf010e 0x13cc31f861f0766 0x26ac3ef41c18472 0x1e2a0e0c1c10c3e))) (q (q (w 0x7043eb87890342 0x1d0c194832b0846 0x37e06f87510fc2 0x28c04b82f30d69) (w 0x2adc1e7870307e6 0x70631f861f0766 0x24c04e8993047d 0x71c0c083cf0653)) (q (w 0xecc3ee86a315d2 0x1b4a195c22d0c3e 0x29943368a4303b2 0x159c3d6809f156e) (w 0x1f2c3ef87d30656 0x8e423f861f0ea2 0x37e3f080df0916 0x187c3d88b810ea1)))) (q (q (q (w 0x1f245c0876883b3 0x37c0ec432b8c3e 0x55c07440df8766 0x338c3d880a50ede) (w 0x37c673809300ba 0x338235dc7890fbe 0x1eb43c487d30126 0x2ffa35dc0df0d76)) (q (w 0xb44369c05d0aa2 0x1c963e983cd117a 0x1f723a1c4171761 0x187c1d989e90e4a) (w 0x2d32392cb6b0fbe 0x24c052876f122e 0x1c943d887ad0fa6 0x37e06f86bb0916))) (q (q (w 0x6242a6863716c9 0x440078cea8d77 0x6142bf850e8e4b 0xb4435d478b8a9a) (w 0x122c3cf879517e6 0x4dc1ae46bb8766 0x6142bf85108fef 0x9bc28a48238a9a)) (q (w 0x62431b8ba70c0a 0x26ae04987e28a2b 0x37c3ea83b303b2 0xacc4b54b658f5a) (w 0x183c34c4b818f12 0x208c35682b31146 0x2fcc3c482d11702 0x11fc1d984cb0916))))) (q (q (q (q (w 0x27525c0c7d50fbe 0x145c09949d59222 0x2b3c15988a31786 0x1f4a567c7890a2f) (w 0x2943b78917169a 0xf3416885150f62 0x1f7c3ea80930766 0x37c3f08b810c3e)) (q (w 0x1dba06fc7ad16ca 0x24c04e8515921a 0x1eb41d981d90ea2 0x2d7c5634b6581be) (w 0x2bcc59589909703 0x2d7c3ee49918caa 0x57439b8b811322 0xd743f0865f026e))) (q (q (w 0x1dbc0ab85169323 0x24c4c887b1014a 0x26463c487ad0fc2 0x2642595c2b503a5) (w 0x2d9406f847f0916 0x18cc43789029323 0x7c25c0c09310df 0xfd43178beb0ba2)) (q (w 0x7c627686550cf2 0x245c0f8829319ed 0x1ec4052876f1876 0x195423f80931702) (w 0x2f9c2de41f18fa6 0x13b41fa83790ba2 0x1f840f887ac8ba3 0x264406f8cd916ca)))) (q (q (q (w 0x1d7436f875e81bf 0x2c9a0b7c0a102de 0xb4456d869d0ba6 0xf241f384190d5a) (w 0x1d2c050878683e3 0x1efc04a85608ba7 0x264631f83b30e9e 0x16c1d685510645)) (q (w 0x26cc26b81550e5e 0x2b6e30f83cd05a2 0x8fc5b2c1811471 0x297c0b789909703) (w 0x25ac41181f10c16 0xb441c38343065a 0xacc56d86ad0036 0x121c245847f0ba6))) (q (q (w 0xecc1e68aa10902 0x106435687ad0c3e 0x5be26583c907ce 0x91c15982570e95) (w 0x2db20b7c48b02de 0x13cc1f981f19572 0x28fc18e879705de 0x28f435d805d0aa2)) (q (w 0xe1c1a18c890dae 0x2a843d680930916 0xecc31f83cd05a2 0x5bc26586ad0c3e) (w 0x1aec3fb84d68d77 0x37c0b787ad0126 0x68459e87be8d77 0x55c4508a4d032a)))))))) (q (q (q (q (q (q (q (w 0x1f1c3c385170566 0x122c23f8a5f84a6 0x19b255cc7ad0126 0x1aec55c4adb84f2) (w 0x266a0b7c0df02de 0x1d2c57482b31276 0x122c23f8257045a 0x5bc06f87ad0126)) (q (w 0x2ba40c089348d77 0x27a43ce805d0aa2 0x28f43f18c4b0f2a 0x11fc11c86bb045a) (w 0x187c3d680930916 0x9e433446bb82de 0x187c12b89910ece 0x261c4d987669277))) (q (q (w 0x68449d832d0686 0x1a6430786470492 0x6c55085d30566 0x1eb430f83b3079a) (w 0x122c23f86bb14be 0x1eb40498481090e 0x1aba0b7c16f01be 0x1e1404b81c115a2)) (q (w 0xd745f38157109a 0x1da462887e31086 0x8e41168c4b02de 0x1eb4049848b07ce) (w 0x187c55083b3079a 0x37c243848104ae 0x1aee12987c88d5f 0x5be06f86af02de)))) (q (q (q (w 0x2e2a357c54317b1 0x604110823f03de 0x1d942a886a315d2 0x1d6c3b4875d13d2) (w 0x24ee3f1822d0c3e 0x24ec4c8c25701bd 0x1eb4049816f08fe 0x29cc0c089f89367)) (q (w 0x17451f882d0382 0x8e430f8aa11066 0xfac3a180db045a 0x26cc0b7847f06d2) (w 0x187c3d6809313d2 0x28ec3a1882c8383 0x7045f3824d032a 0x24c4d9822d02de))) (q (q (w 0x1d0c41b41c18f5a 0x24c0b781c114bf 0x32320e0c9b30f5a 0x210c51e87950936) (w 0xf3404987e30382 0x36c3d6861f0766 0x5945a641c19366 0x90c31b877b1573)) (q (w 0x19b4137827f19de 0x26cc0e082d30696 0xf343d6809302de 0x8b430f83b301be) (w 0x24c12b893a8383 0x2ae4674493b8f5a 0x19a413f893b19da 0x8e40e084950846))))) (q (q (q (q (w 0x1eb4049816f08fe 0x1d3a0e0c61f01be 0x24ee12b842384a6 0x1d3a4d9c1c101be) (w 0x1d0c3dd4bf384ae 0x1eb404981c104a6 0x7064d980df02de 0x29024d9cb6b0e85)) (q (w 0x1d9a646c41700ba 0x70441a89911366 0x24c679416f82de 0x18cc3b486550f5a) (w 0x37c23f8257045a 0x17444341c182de 0x1b4e20b86d29323 0x2e7a670c3850265))) (q (q (w 0x195435c4b9f856a 0x338e157824e8d73 0x25340cc86b918a2 0x1eb404982431336) (w 0x8b4319847f07ce 0x33d4350886e99d3 0x2dac52f4ceb96d6 0x11fc0e08ce919d6)) (q (w 0x1a7c47641c182de 0x1d9405087c491db 0x1d24052874e96d7 0xad462949819302) (w 0x314e17e82ca856b 0xe54036831d00be 0x17e07c80fd161e 0x2354230806d161d)))) (q (q (q (w 0x1742a7805f0232 0xa2c0e9405f8e8e 0x1a7c5068823173e 0x1de202fc65500be) (w 0x1cba036c9191996 0x4dc0ac84d7071a 0x74c0328bfa91ab 0x47c08d80fb01fa)) (q (w 0xad42db888518ee 0x2dac46a8ce10caa 0x2aac159869f0d3a 0x195423f89810ba6) (w 0xad63d680930916 0x16de3c38ca70f89 0x2b322e9caad0f39 0x65a46acaab02ae))) (q (q (w 0x1bd446a85d30dbe 0x135c1a18c89000e 0x1204245847f026e 0x18fc1e6801b08e2) (w 0x1eb4052861f0766 0x1b7e476879c832f 0x1b7c555805f1599 0xd0c66284d702aa)) (q (w 0x17e168834105a6 0x251c1f985950061 0x1e742e9869f05e6 0x65c02f80070a2e) (w 0x122c23f85b7014a 0xf343d680930902 0xad430f83b30c7e 0x2d7c39a400784ae)))))) (q (q (q (q (q (w 0x1e1c28b815d026e 0x24c15a800704a6 0x11fc24582570f5a 0xc644283f4800f) (w 0x160c11085511715 0x20ac2cd81bc80bf 0x23b42a88221105a 0x20cc48885ab00ba)) (q (w 0x251c2ca8a6d0e86 0xb44049847f1836 0x187c1d983cf079a 0x5bc0e080071276) (w 0x5cc329419781be 0x29c427e82711486 0x172c2e482bd0686 0x1db439a80970432))) (q (q (w 0x11c409b816502d2 0xf343d6893b01b6 0x187c1d9863f032e 0x197c42884950936) (w 0x75414c8beb0b2a 0x1eec3508a6d1222 0x11fc0b780df000e 0x24ec3dd8b4d0382)) (q (w 0x24c0b781c1000e 0x37c12980df0f5a 0x31440ab835c800f 0x25c55c8836812f) (w 0xf3c04980a50f0a 0x704003832b0f92 0x1e30f83b307ce 0x336a04bc6b91299)))) (q (q (q (w 0x92206fc79b0b2a 0x163c4888331033e 0x262c33e81810312 0xa444b4896d1126) (w 0x5be3198655045a 0x37c0b782570e91 0x122c21a847f1892 0x1c2668447088a)) (q (w 0x33b45928c4a81bf 0x122c222844701be 0x2a2c33a40df800e 0x6fc2ee8510832f) (w 0x88c2a881bc8383 0x6242a781ba84e3 0x18dc0c486ae856b 0x1d6c12b87d28657))) (q (q (w 0x25a28bc0df092b 0x20d4319898b051e 0x36c5b28a7308a2 0x37c003847f0a2e) (w 0x24444b54097845a 0x166e4888b328a2f 0x16de116828d1326 0x2c42e9c8ef0e2d)) (q (w 0x8b42db88631702 0xa342cd89628ca7 0x194a146c22d1702 0x1cb2329c00708a2) (w 0x194c12b86df91de 0x8b414680b10186 0x1d2412b876e8ca7 0x8fc0f48a388deb))))) (q (q (q (q (w 0x194c37a411f823e 0x23c2329c00708a2 0x1bd6158891112c6 0xa3208fc5b7023d) (w 0x23645d845b78172 0x2f447780128f37 0x16dc116879b015a 0x37c00384510ca6)) (q (w 0x1e6e12b87de8ca7 0x1c62449ccfb19f2 0x1d0c05680bd11de 0x194c4498cf9045a) (w 0x1c21a80df012e 0x105c520409788fe 0x4cc0d0838481bf 0x86439a8159049e))) (q (q (w 0x1a743e285950b96 0x2aac15986550d3e 0x1e1c3e387b10eda 0x122c2228447099a) (w 0x4ce04b800708fe 0x1d3c0acc2570f61 0x2ae4449c0970ca7 0x4cc3dd84510eda)) (q (w 0x3c246ac097000e 0x23c602388ed882e 0x59405580b70f4e 0x1db444988d51233) (w 0x4cc3dd800708a2 0x17c3e24893812e 0x139a02fc7c70d42 0x1d0c07285cb070e)))) (q (q (q (w 0x5a439a805f0432 0x1f1c350843508fe 0x2fac44285d080bf 0x1a641588b870c12) (w 0x13aa2e8c6a10caa 0x24445f9805f082e 0x1a845f586990b2a 0x224c3e387b10caa)) (q (w 0x11fc04b81330f76 0x245a02fc007086a 0x94c3e9409784a6 0x87411081d28267) (w 0x23562a881b91127 0x9544b5c2530ea1 0x1e22538c05f1483 0x2a2e5678a7382ae))) (q (q (w 0x1e2438b82b311ed 0x1dbc54580ab016e 0x122c003844704a6 0x2a2e02f847f14e2) (w 0xe142de83370211 0x2a2c099805e8213 0x2a2e0ad8788870b 0x2d32556c1650edd)) (q (w 0x22f45344ab98126 0x2ab4567c4cb159b 0x94c1c28a7116bf 0x105c5724b6b80be) (w 0xe4462a85bc95cb 0x132c45e84e70752 0x1a5434c82b1170e 0x11fc3ef86550d42))))))) (q (q (q (q (q (q (w 0x1c5b58451086a 0x17c1298a71070a 0x18dc0c4898a80bf 0xabc15481d2870b) (w 0x2dae1168be694e3 0x2d325c0c4f316d9 0x1da45c5c1650172 0x20dc3e487e104ae)) (q (w 0x1c2288785088a 0x22fc5344b9f80be 0x312e12987e09837 0x1f825cfc05f173e) (w 0x17c3b4825700be 0x111c62d86ba98ab 0x2e7c42f8c550fc2 0x1d0a63bc00700be))) (q (q (w 0x8340384c898126 0x329e18d80410722 0x2db427982b51085 0x67c47b8ca705de) (w 0x1d0c0568721005e 0xf4416888bf00ba 0x20dc31f861f0766 0xad61168be7109a)) (q (w 0x1b6c0b48c231912 0x20dc0af87a11486 0x217c62d844f18ee 0x20140038c55173e) (w 0x2b9415a4a4380be 0x322409086d7106e 0x10d423f87030942 0x31dc41b8805083a)))) (q (q (q (w 0x308c0038c5b089e 0x17c62a8b9f10be 0xabc4a640079486 0x210c0ca8385049e) (w 0x126c3d088890a4a 0x213431f836906de 0x217c003822d17ce 0x1f8435d805f173e)) (q (w 0x22fc4c8400780be 0x3054624405f906e 0x8b44568a16883b 0x7661d9875103b2) (w 0x6c0198c97180d 0xf3455083ed09a6 0x76450b87ad010a 0x76631f861f0766))) (q (q (w 0x10d420e816f0edd 0x1d443d88447088a 0x10743b3449b83b2 0x1d9c0b78748883b) (w 0x111c24d82570e9e 0x1c0ec8435088a 0x126e12a875083b3 0x33c3eb44a183b2)) (q (w 0xecc452854905aa 0x22fe0538c688f43 0x7660ec82530941 0xf3c269814d0365) (w 0xc72250c61f0766 0xbbc02e8a438aa2 0x1a525cfc38705a2 0x301e184837d06fe))))) (q (q (q (q (w 0x1eb404987f709a5 0x269c1c184c48fef 0x118454244c594da 0x1f742c188709893) (w 0xe3439b4ac5958a 0x315609b816309aa 0x19f40f581e50369 0x1c5c0cf824d0c12)) (q (w 0xa4c07480b70156 0x145c5628c5500ba 0x111c3ef876f0caa 0x7643fb8435088a) (w 0x8144a64ac5800e 0xe7c63986770bda 0x2a1263bc6330b02 0x17a225dc4bb0986))) (q (q (w 0xa244a688930b66 0x160433a867706a2 0x1282261c6330caa 0x16dc3e344a184a6) (w 0x154449c46778f06 0xe1c1c687c50d3e 0x4dc0b184d50e6a 0x162416a87bc992f)) (q (w 0x35c33e87630d6a 0x9343c38609028a 0xf443d3819f1142 0xd7404980b70156) (w 0x5bc28b8293192e 0xcc06d84710c3e 0x19541d9863f07da 0xa3c0c0898a82df)))) (q (q (q (w 0x1db464bca390c66 0x1cd20b7c67702de 0x19de18e8155075a 0x111421a816f142d) (w 0x36c56284a1088e 0x25fa0b7c00703b2 0x79c1fa41d982aa 0x15441108583037e)) (q (w 0x94c0b741e78d3e 0x1f8c415416f958a 0x1c50b497f8f76 0x22b611688ac958b) (w 0x1d42662c7510f62 0x331456248ad915a 0x33164d987d2958b 0x42c48b80b9023d))) (q (q (w 0x1dbc2288ac8823f 0x331421a87d3023e 0x3e408c411f8f62 0x5bc08f8ac48233) (w 0x1d6c0698ab4823f 0x34c146876a956b 0x1eb40498a170366 0xa340e5841c851b)) (q (w 0x1d9a0e5ca17156a 0x24c0e5809d10de 0x7e415e441d8f5a 0x31a43ae875f0272) (w 0xa64371809d04fe 0x91c5f381d5051a 0x8b428b87e31146 0x1ad4049811f153a)))))) (q (q (q (q (q (w 0x6c04283ed0066 0x2a843d683b3079a 0x1c50b861f0c7e 0x274350876683f3) (w 0x2ad40fc81cb083a 0x5bc0038a170f5a 0x7e655a8a168397 0xa363cf80d30ecd)) (q (w 0x1d2405880c30e59 0x1ad63a486f5083b 0x63437a80b10f19 0x67c35a80d30ed6) (w 0x145c4518247049a 0x1ad650b8451045a 0x145c45185a70519 0x7e450b86b5045a))) (q (q (w 0x5bc00381cb086a 0x2c442fc89868397 0x541788a8d0a42 0x1a743d387bf0b2a) (w 0xacc0ca819f0342 0x183c11a84b51142 0x2144423878707da 0x285c06980d501a2)) (q (w 0x72c3d9874f0f76 0x1c31f861f0766 0x192c21241cb82de 0xa3602e8a3e83f3) (w 0x159c3a18833105a 0x19b41e6834b0de6 0x21406d84710146 0xecc1e7809304fe)))) (q (q (q (w 0x192c19682f10c3e 0x1af433686690696 0x2140d980a304fe 0x36c23883cf079a) (w 0x18fc30f83ed0066 0x1de20d9ca170766 0x8b447744b58b6e 0x2b405e80130b4f)) (q (w 0x16de22887430172 0x1443a089f30e71 0x12d235ac04700ae 0x12d60d984510b6e) (w 0x1d0a2dbc2350f4d 0x12d43dd876d1232 0x20d20d9c1b308a2 0x6cc4d984b5992e))) (q (q (w 0x1c0b7811f0396 0x1b8c4d987ba8dc7 0x91a371c16f0396 0x18cc3508207170e) (w 0x15442f546f38caa 0x67c38c47418752 0x6cc3a184b490a3 0x72c003816f023e)) (q (w 0x1bcc4288a1090df 0x10d443780ad017a 0x72c0d986e3096a 0x12d6003816f023e) (w 0x1a520f3c05d03cd 0x152426e83910b7a 0xf44168831f0636 0x1d0c20b809301e2))))) (q (q (q (q (w 0xecc1f682ef00ba 0x145c0e3863f0c3e 0x1a8432a851703ce 0x10d425a87bb0f8e) (w 0x47c0e581b30dc6 0x4ca08fc00702de 0x47a0d9c11f02de 0x152459841cb8936)) (q (w 0x94c0e541e78342 0x2ab455c41cb823e 0x6cc0e5811f014a 0x1a5611a8be6896b) (w 0x72c0d98a0b16bd 0x162c28b46e3896a 0x12c42538a8510e2 0x334c61d876f0ba2))) (q (q (w 0x251a2c5caad0fbe 0x15241c884dd0b7a 0x37c4cf831f0636 0x17428b81c70c3e) (w 0x152449740df882e 0x37c60381a1147e 0xf2402e8743001a 0x19540b483b307ce)) (q (w 0x42c56687df19a6 0x5bc25a86e30b16 0x72c0d9811f0472 0x16ac11085e481bf) (w 0x94c06f416f8a8e 0x11143fb40df823e 0x6ce06f87e0823f 0x37c0e5c2570ed1)))) (q (q (q (w 0x47c52f44b58366 0x24c06f84b5000e 0x1c2508a5e8b17 0x12d404980db0366) (w 0xf2c28345d181be 0x2dac42684f30ba2 0x1f8c122884302ee 0x162c42f8633045a)) (q (w 0x162e06f861f0126 0x316c42f45d18f5a 0xad2371c11f088e 0xfb417886ff0db6) (w 0x162c402863f0766 0x5a402f8b6b109a 0x113c21f8743017a 0x20dc60d81650f0a))) (q (q (w 0x37c00384b50dc6 0x6cc06f86bb0ba2 0x153c5b48b76800f 0x184c3f8405f98f6) (w 0xcb206fc54917ce 0x29ec62f8c9906c6 0x122406e809f09aa 0x285c3a880dd8586)) (q (w 0xecc00389570912 0xad628a87de8367 0x113e0bb85650a09 0x2c418f804b0e2d) (w 0x1f7c3b787a112da 0xad4168863f0ea2 0xf241f384cb0832 0x255c01982ef0586)))))))))) (q (q (q (q (w 0xd246738489142e 0xf3c223843707a2 0x187c00383b30366 0x15243f841b38f62) (w 0x216228ac72b096b 0x1f5a2c5c61f1932 0x27c2b085d196d6 0x1f2c3a88859012a)) (q (w 0x18fc30f80070766 0x3ec10381d28d77 0x1b8e11f811b0302 0x31643eb82290ac1) (w 0x7cc50086610ae2 0x1b8c13789930cce 0xecc3f187d505aa 0xb04324863f0c3e))) (q (q (w 0x1dbc24e8789086a 0x30c2e94229845a 0x2a2c11682290162 0x21643e987510ede) (w 0xf441e78a0b0582 0x12740d983b30d76 0x187c0038649130e 0x66467142298f62)) (q (w 0x240c333c94d0ba7 0xb5467f46bb8c66 0x1f5c279850705a6 0x5dc066808316d6) (w 0xe144c58a630faa 0x18fc30f83b30792 0x8b400384990926 0x56c33387cb0ea2)))) (q (q (q (w 0x12743c486bb0c66 0x22c09846e3800e 0x60453888f70e2e 0x4c6116898b14c6) (w 0x1bce4a68a71121d 0x1aec37186670261 0x1f4c3ef87890c66 0x1c24e847f0366)) (q (w 0xb1a098c7b10452 0x97c33086010a3a 0x192434385fd1026 0x180428e8c9a8367) (w 0x187c15380d70bee 0x1bfc37781ff0066 0xfb4343836b0582 0x1bfc0d983b30c7e))) (q (q (w 0xfb434382c106d6 0x285c226843d07a2 0xecc3248a070f5a 0x6ce003863f0c3e) (w 0xad4114cb4f140d 0x74a12fc093013a 0x1c5c0cc808b04da 0x29c463388f7049e)) (w 0x8b44c58a630302 0x199c045c6bb0c66 0x4db 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,567511834144989269),(5,119860593524869),(6,954862087519248519),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(16,118760477499525),(24,9445872506202152616093),(29,113260906021007),(47,11500864262373801198746692944210189872277833137083977117655046),(54,725163659088871452),(55,67102983767833649421090950),(69,1139514071965753408),(75,725165861937872949),(98,990910679572783237),(103,10779756655022886570788088330953265099869750607876),(110,2576128492271751886428165143453717),(111,1892550),(121,117108727029908),(132,39881687938962269401209586782764736658),(134,1182067457146084930987047853879083186602000390),(135,12839492374438441771036),(136,837758051981418645),(140,549711874266461908909560070291),(143,5645266689841166999637),(146,555361926702969179923416419251334754328599),(151,8191250673024489439367),(152,376365812314326048373110997044),(153,15033172021),(172,12080021529),(183,9445881516151260635309),(184,161631296610310),(185,1819486138784964626),(186,4685981960860727042128),(191,1315079681447600132),(198,99517413433477),(203,5192923331761572758825936777707600),(215,1044940128655818916),(216,628950012964681517978457833629),(217,2535563675180326993337802083958804),(224,72846340952470835795624072),(225,1159776240518482691496475560653879871967215620),(226,1769972931565568044),(229,139648178307137),(231,87971467567237),(232,38387748713329811161595942),(233,12483674284),(235,20605326119329653072614739004164243522),(236,508960090515578897),(243,140203907670214),(246,1293597046759004971236982133828322460260745252),(248,88860401641707632467689495),(250,508963937866604583),(251,572024230804594735),(252,4612109407376003186714),(259,1482927),(260,122057536045215),(274,18777597050402363529304283675741339692),(276,99514326163550),(277,1468220762757849127),(287,103366241058964),(291,1556661),(303,54708579233941790893744149),(310,139100368920640),(312,132502292406408),(313,572025879938302012),(314,563013732343963701),(322,262462633392378466706752110620),(326,140203907670169),(331,4353900032388126728239),(333,21104030009139818081447655068085469228),(337,572022030170808351),(351,80273342496835),(356,108311694327940),(357,109411205955716),(358,116008275722372),(359,124804368744580),(363,1747442840008957956),(364,1468229558850871302),(374,1026937276964839556),(378,13503584177088541343790),(379,172882053737945906179786646018786895183916),(388,1035945575865442438),(402,2353007127724150075320391033733124),(404,54710313543136693507530773),(405,127008962543797),(406,15053020595190753755202),(408,112709740839044),(410,113809252466820),(412,972894627769155717),(413,120406322233476),(414,14429659284),(415,125359158239381),(423,1044953874564694152),(429,77380587633871627382005948),(430,10738671764),(438,9408979014206442307691),(440,38387453479846891496267846),(441,572024230469492830),(445,8191295734861366821023),(448,38552277361872608387087029389998825608),(450,15369470133),(452,1010193228122421060965725913120),(453,42041906573270440252408935167459459104),(475,262468981064678267941168398340),(489,122060220833945),(492,815235655193903188),(494,990910679573102740),(498,77380587570808037050065044),(500,572010485164728400),(503,51682885550102),(506,1153060608667254972),(526,6678405983748827086872),(527,443749310352948405326617159597455720202246),(528,522469789684899860),(529,98966247579672),(551,8744499848655498158178),(554,77380661285673954311962688),(568,548888),(578,436899197338517535),(586,15033630816),(589,10201071669),(592,29319919527919615061008408),(593,30830597092504843537399812),(602,15503999174),(605,1148540514217484352),(609,9445881522748665733301),(610,633902378470176560832933511326),(620,436900846605934609),(626,77681785940487368946647176),(634,15503704236),(636,15436906723),(648,1062977070777794724),(650,8338820114316279185510),(651,2089132),(661,1071984270166999247),(665,96768164429861),(671,626456903884949910397247062068),(681,309522188201359284755134529580),(686,945843343459516563),(687,1148557008301703358),(688,8295797712875854511016283685928964),(689,76473782561672965406498973),(693,2292182188181463838263381710028846),(695,69823768117495883099267225),(697,13429788193594314358860),(698,33853944789819434383802372),(699,13429788193594314162220),(700,13429788191944442740780),(709,21104029996757999467983707289224929284),(710,1135039063399366828),(711,1080994217999302828),(712,623995533130310267332200071364),(713,633901471333153050184327233708),(717,140199679353004),(723,1482887),(724,15503589511),(731,810746348211044404),(734,1080995317645164718),(735,1144046262788145329),(736,1144045712428351662),(742,4169450606598088564753),(743,4320601433674871306972569562529860),(744,12147540032),(745,1433759),(747,345768427548032515388178234354764928950296),(760,68725651431484),(761,69826371108926),(763,21103887990178701400275674759837409298),(766,572022030170824763),(770,124806717800596),(788,468429892288651341),(790,562996688168853533),(808,9445872508951267090585),(809,12080840756),(814,1148555905836744852),(817,722992045628808589561739771908),(819,139100905971871),(827,40047699382332137422377658558294949921),(829,9408812373322977894598),(831,16040476847),(838,76473561164703735578198173),(839,127008492937429),(842,1892499),(855,1099005318040944804),(856,4280081520999218257940),(857,19948382936384840604368900),(858,815235654388318224),(859,563017029335293981),(860,9408979010355333554348),(861,139100368920724),(862,1842008532686258180),(863,945855437886095507),(864,14295670917),(865,3350805),(866,103915929854108),(867,3252503),(868,9482765963555997745204),(869,3350807),(871,3350811),(872,3252517),(873,132506252247193),(874,3350821),(875,3252519),(876,3285287),(878,3350823),(879,801724306354634776),(880,14352044320389790793794),(882,14905541226988472623148),(883,14499618272979467206722),(884,14794766178158820032578),(885,37783101295547713162223652),(888,35062686146509021792321613),(889,1139514621721673887),(890,1148522920487919764),(891,19276077838658044248479710739547332669),(893,3252551),(895,14942340130748496445506),(896,3318097),(897,14610298737421724516418),(898,572004985794191385),(899,80273342496875),(900,1026900988382969956),(901,152464114477142015958780054190553332850734),(903,954843394345042004),(904,2515281263158786803703400460992540),(906,1643872141999194156),(907,80273342496832),(908,1134987379439861884),(912,1143994578694602878),(914,981897982156111924),(915,1080944183911415920),(916,963850593599782998),(917,1035908187637710950),(918,684627416702812184),(921,1013398437112299536),(924,657604719426961424),(928,1153054011731746992),(929,15100747924),(930,68725584339004),(934,562997787881611289),(937,125908847091925),(938,1008886589873487968),(945,980480551227332701892322541600),(952,6161744005855072501830),(953,572019281996062758),(959,4612235521360380043309),(965,1099010815599329453),(966,711649014467035166),(973,16912449561),(977,14295441556),(978,1044931882184147077),(979,810728206269186100),(980,572025878662840349),(981,1071984270167023791),(982,50583374045204),(983,572017631654305817),(986,77078356138425126672310420),(993,1153061709319880876),(998,1139534415078260870),(1005,69826371084375),(1009,15369412756),(1010,1085493419378909320),(1012,1085493419378417797),(1013,5132053815797784654234915712122974),(1014,563017031214735420),(1015,67),(1016,127558852821190),(1017,77078319244940828349309135),(1018,633901773564567414846562664604),(1019,5645140587402198966357),(1020,1148541615004549255),(1021,38387748713329811161653342),(1022,981901280825409620),(1023,77380587633871627382128813),(1024,125908376821907),(1025,633901773896676373164203933900),(1027,5192923329948036532075826305982661),(1041,132506520682669),(1048,138546250604636),(1054,1139531666433941652),(1059,810745797917704222),(1060,131956831232101),(1066,19949416080169151068422148),(1068,8275537592843072004576358370549826),(1070,1144046262049292393),(1072,463924093772251215),(1073,103366241001605),(1074,572025880072405054),(1075,121502545084448),(1076,4353900032388126875727),(1077,69825297276990),(1078,1040445876421034120),(1081,1071984270166614182),(1082,572024230469492798),(1083,1153061708313116883),(1084,8302039248048467902494),(1085,9445881522748330311893),(1086,4612208489316315996180),(1087,572025879938170940),(1088,15101255887),(1089,972894631594729605),(1090,139100905914525),(1091,1013428674085724296),(1092,4353927054535982620742),(1093,977380085454241844),(1094,8117540287063797440665),(1095,51682885673030),(1096,12950091770787864870978),(1097,16174760113),(1098,9335097462319832735908),(1099,119307280056404),(1100,1148536666665402527),(1101,65288635654557348558962718),(1102,119307280056406),(1103,7969682565358747648030),(1104,17114120351),(1105,17114218655),(1106,15637184576),(1107,119307279958080),(1108,1099008066820260036),(1109,801728155047936024),(1110,6678405971101289545751),(1111,127008090284242),(1112,572025880072536158),(1113,1013428127752511641),(1114,9335178535359059173437),(1115,118210855846020),(1116,436895897662758937),(1117,9003024536647971258573),(1118,119307280056384),(1119,25691629156803867679301638),(1120,977367990826434590),(1121,9445881522748867313852),(1122,122060287959175),(1123,1148536666664984711),(1124,837769048171520100),(1125,9408979022453115945148),(1126,1026943867390058592),(1127,572025879736934462),(1128,689132662241525788),(1129,990910679573176468),(1130,1085469775919087752),(1131,9445818456959310102681),(1132,977366891314806812),(1133,1139531116677685405),(1134,9445872508951536042172),(1135,972894629648343176),(1136,139104663273524),(1137,9371635122109512581172),(1138,172884047579944536523232365190066219761692),(1139,508966138299416624),(1140,8855126288044705611828),(1141,262470492037476332793191841836),(1142,123705796796552),(1143,1458311),(1144,123705796796551),(1145,990910129817165977),(1146,1044944525963886727),(1147,1556615),(1148,108861181722759),(1149,9445872513898734067869),(1150,77380587606836832189685934),(1151,7969709598505209856136),(1152,9335025395928627650708),(1153,134153036538004),(1154,105015844151461),(1155,9445872508949925167261),(1156,1080989265095893016),(1157,15503777924),(1158,139100368904340),(1159,1556655),(1160,17114325164),(1161,118761685827763),(1162,4280113056093489889316),(1163,725165861937872960),(1165,8302007697010741903496),(1166,1013428677844189343),(1167,572022030372397118),(1168,1728678),(1169,9335052421375286984858),(1170,77380587521269540660576461),(1171,77380661308242536426627225),(1172,572019281996005438),(1173,1044961022799683748),(1174,1144045712428294318),(1175,9408920469056930316424),(1176,1153060608667254963),(1177,572019281996062790),(1178,1085495065156288648),(1179,9445818463007429755053),(1180,9445872508951737270445),(1181,12080840769),(1182,130857387729111),(1183,972894631258988692),(1184,972865490711117969),(1185,972865490979594373),(1186,9335097462319832473764),(1187,1153061709319880926),(1188,959376134184804486),(1189,11419342045013421804929676744779144666375417643014),(1190,139100905971886),(1191,139100369043604),(1192,35062686146509020650971141),(1193,262473514794756239832709087236),(1194,309520072839564499570345345060),(1195,572010484829143110),(1196,968373436022988947),(1197,76473561146694288360972484),(1198,851216067862069280),(1199,8560320698775009263749),(1200,9335151503865355395219),(1201,103915996954781),(1202,959366238379032733),(1203,139654352773268),(1204,139100368904339),(1205,10200981528),(1206,139100368904325),(1207,572010484829167686),(1208,572025879938302044),(1209,9335151503865624019122),(1210,4280059003001081602077),(1211,436895898602479645),(1212,9445818464106941382829),(1213,633901471333153050184327495884),(1214,140204578291884),(1215,1008887687103119412),(1216,810733705034899477),(1217,114905475416096),(1218,8191210155471317229725),(1219,4612235521359440683085),(1220,1080968925809049744),(1221,134153036538020),(1222,127006076666023),(1223,860257356004376686),(1224,123709554942105),(1225,851279847052804124),(1226,563013731270418492),(1227,563000536661000252),(1228,9408830389920510238877),(1229,1098977826827509908),(1230,7969952822025031950489),(1231,887272903971323924),(1232,85768416796697),(1233,127555161235591),(1234,436900846605959197),(1235,1153061709319880894),(1236,127008895303815),(1237,15369412629),(1238,563017031214735452),(1239,1148555359906676895),(1240,1126034062429560979),(1241,1013394034972614741),(1242,117108659953811),(1243,436896998315434013),(1244,1144046262788087982),(1245,8892267480221696008334),(1246,9335025395928627650713),(1247,436900847075713053),(1248,54168515574395879171352069337833160710),(1249,4169256928723025002513),(1250,702630265642000437),(1251,76171329507116654844412052),(1252,8302025743298779676831),(1253,9224471039423098011795),(1254,572025877991792671),(1255,113260906135695),(1256,4058752127208035762198),(1257,563012082607079492),(1258,1153061708514443436),(1259,139650795937950),(1260,1148549312122667180),(1261,8302007728900404797638),(1262,1040455223679320279),(1263,118761685827731),(1264,4353927054535982620710),(1265,4686036008453026578461),(1266,572025877857533981),(1267,13356122247),(1268,448179029088841898906497097820),(1269,563003286043746333),(1270,314470321470415540720478142508),(1271,1004372544080191591),(1272,972869339471618183),(1273,125906229338259),(1274,38387748713329811161399358),(1275,9445872500154570481824),(1276,17114218668),(1277,1040455769877504071),(1278,628949710179481965755464671256),(1279,118757994471557),(1280,127005539819679),(1281,69827377725500),(1282,121504558719036),(1283,69827377741886),(1284,123709958054101),(1285,562997787881611284),(1286,9445872513900143747260),(1287,8855473099851636269140),(1288,1482918),(1289,1044962122310688903),(1290,562996688168656916),(1291,51682885672982),(1292,125906699378869),(1293,572025879736934494),(1294,124807187701924),(1295,1148541614534877382),(1296,15503605895),(1297,572024228724351007),(1298,1556667),(1299,1031423832416747653),(1300,139105066721452),(1301,11946500231),(1302,1148541614534877394),(1303,1359935),(1304,516135),(1305,1085486271412355208),(1306,4685981960860727042096),(1307,572025878327336989),(1308,17114243244),(1309,56631627399206),(1310,17114243231),(1311,140203907670152),(1312,1245237),(1313,1085481872694739080),(1314,8855473082259450224692),(1315,572025879535558743),(1316,139100368830597),(1317,1080989266974941236),(1318,810733703222796349),(1319,14161166468),(1320,138553766846531),(1321,77380144799411771899838671),(1322,9408924968811891458255),(1323,15302295669),(1324,348491185633614272747359012979740235178194),(1325,1148557009375445173),(1326,95044101763248154378202649927988943824723844649902084),(1328,140203907670245),(1329,1098981675319574661),(1330,4612172464368527310884),(1331,508960089911697440),(1332,14496825497),(1333,56826191711672146827321412),(1334,1153061709319749822),(1335,968373436358566035),(1336,12819202207),(1337,725165861937610782),(1338,4685936918815998386255),(1339,522470889196527684),(1340,572010485097168925),(1341,572010485097603104),(1342,9445872510600199241915),(1343,887303695062114436),(1344,7969930302377627287687),(1345,1139529467276443853),(1346,119860593524800),(1347,1144034165945630846),(1348,995359295028215828),(1350,60480052568102),(1351,132506654728328),(1352,563003285440167968),(1353,572025879736918076),(1354,495453140528439366),(1355,68727262240860),(1356,572022031244599355),(1357,972895730905170079),(1358,563013731270271035),(1359,563013731270221853),(1361,307042983687519092713074475052),(1362,20605305834442053500828298921227198496),(1363,549710667369599468961901895718),(1364,1148557009375576286),(1365,1153061709319749791),(1366,1013398437112578076),(1367,522476387627212836),(1368,1148557009375445182),(1369,1139542110049312935),(1371,563007134804648013),(1373,35667149065323536439697440),(1374,77380661380308928101482672),(1375,4280131071041889673284),(1376,69826908086366),(1377,69825297129531),(1379,1157494381789184064),(1381,134702322122836),(1382,87971198664768),(1383,123705796796480),(1384,56631627014151),(1385,8892375587506359509128),(1386,4686022498754461556768),(1387,108312969494662),(1388,1026940575633997924),(1389,4612208495363965329461),(1390,1031448024491663570),(1391,1130501371528659038),(1392,118761685827679),(1393,122060287959219),(1394,8302034753243592204433),(1395,981902929958592644),(1396,1153061707239014572),(1397,68725181653069),(1398,563003286044188704),(1399,8892371098751481725124),(1400,1085495069049110703),(1401,1148557009375109293),(1402,981902380337037398),(1403,4219251282054889266484086431613062),(1404,1148548762098712766),(1405,118761685926023),(1406,522468140417458244),(1407,8892371093803612373128),(1408,9445872508951535780027),(1409,981897982156251301),(1410,563003286043754525),(1411,121502545199136),(1412,9445872508951535943856),(1413,1130537659036631188),(1414,959366236432547868),(1415,1080983771162443888),(1417,118211795656837),(1418,8560262142083711697029),(1419,563013732344234075),(1420,70126110225840184721735812),(1421,1044953874766020741),(1422,70126110225840185393381574),(1423,73752444949314404689027219),(1424,77380661420845722727334094),(1425,77380661434356521609445582),(1426,139100368904345),(1427,72241878047170970334658756),(1428,9445881522748665798861),(1429,1148522920823586975),(1430,66498779337639292866560134),(1431,562996688168656921),(1433,12752142511),(1434,1148538315999994054),(1435,1315111018065862660),(1436,1148550411634622662),(1437,454914145603756037),(1438,5172564151737207253092909745405990),(1439,4612235521360849805365),(1440,436899747228540953),(1441,6161744007504809746530),(1442,436900846606229533),(1443,1035950524204638342),(1444,4686036006804967432240),(1445,972877036053012613),(1446,123705796796564),(1448,76473782561672966145056988),(1449,9335065929974743072916),(1450,9445872513900143747292),(1451,1139514621720789020),(1452,77380144830940816776732848),(1453,118761685827750),(1454,950343643813716100),(1456,4685981958111477899295),(1457,1004356048922083357),(1458,17114243237),(1459,51682885648406),(1461,1892533),(1462,88860401641707632467689478),(1463,572019282331623472),(1464,436899747228942367),(1465,139100838862996),(1466,436896997979717663),(1468,572025878461734974),(1469,118761685950662),(1470,436900847075713049),(1471,436900846605934617),(1472,88860401641707632669016070),(1473,307042983687519092713074475045),(1474,1382804111938552931379938955723127713404846146),(1475,77380587633871626241040558),(1476,9408979020804116619421),(1477,123707206115481),(1478,1031423832416821381),(1479,4280153591239049781284),(1480,9445818456959444770976),(1481,5132046386948918436925387528782000),(1482,9003002018649834406021),(1483,1044953874766004377),(1484,70126110225840184721842312),(1485,4685909891720541642781),(1486,15504023750),(1487,1085451628272214085),(1488,8302025742199402438809),(1489,9445818456959444811991),(1490,1148545463832297679),(1491,125906699329684),(1492,9445881521099398504670),(1493,15100805273),(1494,9445881516150522241214),(1495,9335065929974743187652),(1496,14496768148),(1497,1031443076219551892),(1498,1148557009039925461),(1499,711647912471830561),(1500,118761685827716),(1501,4280027476153482846233),(1502,77379554490087314904318097),(1503,118761685926095),(1504,87971199090833),(1505,87421443276945),(1506,9002984002601856114836),(1507,436900847075991583),(1508,77380661308242536426627217),(1509,139102651064525),(1510,1139528917520195737),(1511,8560329700475564785799),(1512,127558852845703),(1513,1031445275444158612),(1514,77380144857966262831538351),(1515,1085493418707820751),(1516,9003056070092773687460),(1517,1139534415481462938),(1518,21103746035597721608254844369900052517),(1519,9408852908469007302810),(1520,1153061706366836926),(1521,1044953874766020761),(1522,122060489294039),(1523,1892530),(1524,123314344747336099095494722),(1525,1148557009174143198),(1526,77380144848956864486310063),(1527,65289927291495658212761735),(1528,4612208489316181639228),(1529,98966247579700),(1530,120411020517471),(1531,959366238378950809),(1532,118757524570133),(1533,981897982155882520),(1534,1360019),(1535,8892375602351109079176),(1536,117110136324243),(1537,127558852313224),(1538,118757994471559),(1539,77380661420840224095264902),(1540,123709689569415),(1541,13503584177088541343783),(1542,119688268305299409180672066),(1543,572022031244812375),(1544,76473561164703736517722269),(1545,572004986935042073),(1546,423386199433142297),(1547,1044930232447017093),(1548,1013431976379072665),(1550,1031423832416788613),(1551,563003286044024861),(1552,1148541614467629209),(1553,139100368871557),(1554,436900847075663889),(1555,12752216230),(1556,558481541655920664),(1557,9445746396616225054880),(1558,572010485164728352),(1559,38387748726837310703419442),(1560,9445818456959310536864),(1561,77380587593332632860598448),(1562,127008023134361),(1563,14430134404),(1564,5192923331761572830885178405175316),(1566,1153060607526084765),(1567,9224471041622993944754),(1568,9445818456959444811936),(1569,9408979022453182972082),(1570,9445872508950931742893),(1571,9445818456959444811989),(1572,9335047910078071152704),(1573,17046683701),(1574,127554355929223),(1575,436899746758762513),(1576,1144031963700273247),(1577,113812809334916),(1578,48665057206240840986116160),(1579,30830486412040401280090116),(1580,2576128491667288936085707345477676),(1582,633901773896676373163666931885),(1583,53332622811168),(1584,1248986026960085592082140470194289306891567136),(1585,15973802213),(1586,1148555359906676908),(1587,16980598956),(1588,1106912743459423043588),(1589,118757994471569),(1590,3910970977696532979718),(1591,572017632325853246),(1592,1008926177124515936),(1593,9445872508952140120269),(1594,262470492037476332790507159556),(1595,77380587633869977779019957),(1596,122060287959187),(1597,144296340892049234050952912644575064154118),(1598,5192923329947888899567644306800796),(1599,130857387319462),(1600,8781695141206178611372),(1601,38387896309805347112812623),(1602,1044962122311327879),(1603,163423802254450953630540414980),(1604,15100747797),(1605,572010485097619518),(1606,132506252263577),(1607,4612122919273994133535),(1608,120960574496901),(1609,8117540287063663362181),(1610,4612208489316181753876),(1612,15089828501747556081668),(1613,262474119257666047147430658054),(1614,37783433390990833404936269),(1615,896286152419237989),(1616,14429716633),(1617,10847941439271276672216461368946131623502024865663509887909911),(1618,4686004481607642964062),(1619,37388918872208647655806772432551870599),(1620,7859209275848755560580),(1621,972894627769245832),(1622,563017029469773901),(1623,68915413338628501955215492),(1624,896324638145159302),(1625,65289336770480575704268934),(1626,8275537590727082831315641160974398),(1627,1416257952161376883368071053313575678344970244),(1628,1139543212245418148),(1629,9335065929974877429893),(1630,122060287959206),(1631,7010294233245779025990),(1632,15100797081),(1633,995359295028215876),(1635,121501874036756),(1636,4280113054993776877613),(1638,1157564208629153856),(1639,1044934630493593733),(1640,8560257638483614703761),(1642,716158662683549841),(1643,563013732344225877),(1644,1157564200911634496),(1646,9445881522747389509662),(1647,9261364533069216522436),(1648,72544367756494956485935263),(1650,1153061708313116795),(1651,563003285574426644),(1656,563009332753956893),(1662,1035947774888738918),(1664,2150190464163941404825787998781465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7c1368c150f11 0x1c3a8825f0366 0x2b32098c7b10262 0x12743e9878902be) (w 0x6ce09880070912 0x8a60d98229000d 0x1f4a12fc4470fed 0x2dcc5ab825f0e86)) (q (w 0xb441778ca6856b 0xf441f688f7033e 0x5a431f861f0766 0x1c5c12f87d302be) (w 0x2f407280e30ede 0xad404980b9015a 0x6cc09882290fbe 0x47c12f8c2881cb))) (q (q (w 0x39456780db0fa6 0x64a072c1b30262 0x4c60da81bd0a9a 0x2cca072c0e50f61) (w 0x218c0c6896314e2 0x95c3ad41b3845a 0x1c24480e50453 0x25404f86bc84bf)) (q (w 0x18040438172856b 0x254c54e897109fa 0x192430f801b0796 0x6cc3a441738dfe) (w 0xb3c28a42c78e5a 0x6cc25a877c889b 0x158422681870c0a 0x11441638095013e)))) (q (q (q (w 0x187c1d98173079a 0xb0c24c84930c7e 0x6459b409585de 0x1d7c27985070a06) (w 0x8244b141b38eba 0x1df407c815b0236 0xad401782f3012a 0xf3421a84510366)) (q (w 0x124c23f83b302e6 0x19244c3825f0932 0x39416188590daa 0x1f8c30f863f000e) (w 0x23bc163409596d6 0xb5417986bd0106 0x8b4161875d0ebe 0x282c12b8b6b0fc6))) (q (q (w 0xb0c42c809507a2 0x1c07283b307e6 0x39204ac61f0c7e 0x127404a874b04ae) (w 0x266c3794095800e 0x8b43b386331206 0x212c486877c858f 0x24343bd44b596d6)) (q (w 0xb1c3a544fd9082 0x25428ac257058f 0x256003849d01ca 0x21640b986d50365) (w 0x126424983b308e2 0x187c31f80e5130e 0x162a0d9c0070c92 0x1c0d9809f0fde))))) (q (q (q (q (w 0x6ce04a8b6b0fc6 0x1d743af8ad11701 0x8fc07d88c88ac3 0x56c10489630236) (w 0xb543f1877b0f2a 0x216436e85610b16 0xf4450584350582 0x187c1d981b30f5a)) (q (w 0x1c24e847f0c7e 0x2dac3f183eb04be 0x12740728515012a 0x5d43af4095800e) (w 0x144c65c84f70eca 0xd2c3ae81890a9e 0x1af419682d30686 0x46e31982d10036))) (q (q (w 0x282c12b85a70839 0x165c3b241b38126 0x6640b888d5151a 0x298c144894d03e6) (w 0x20c0668187003a 0x18cc11682d90d7a 0x1bfc36d832d12a6 0x20e16086e70df2)) (q (w 0x1d74066c6670709 0xbcc3af41f385aa 0x1264249808301be 0xecc1e483f305de) (w 0x12743a581f30c7e 0x2f9c066856084bf 0x1d9c116825f07d6 0x1b6c24e863f0e96)))) (q (q (q (w 0x1c24c84930dfe 0x1c4408582570582 0x1eb41a484890366 0xf4416084990926) (w 0x187c00383b30126 0x5ca04ac0e5012a 0x187c4c3863f0766 0x2d344bf40cd8c92)) (q (w 0x1404389c082e7 0x6448a82d8810f 0x5cc04380a90002 0x1be432483f301b6) (w 0x36c23884990dce 0x122424e806d0926 0x36400080a8810f 0xf342288087010a))) (q (q (w 0x124c24e83b3019a 0x1b0c32489870932 0x36c23888590d96 0x18fc00380e5012a) (w 0x1b41ae40018c3e 0x12240008a0b010f 0x604a8007093a 0x243c15787430f25)) (q (w 0x2a63198903129a 0x122434083e713fa 0x25406d8007093a 0x29c412740018002) (w 0x1de44788012819b 0x29c20b9ca0b00da 0x253447b898b0302 0x253410181b48367)))))) (q (q (q (q (q (w 0xb4e660883484bf 0x1d520d9c6330365 0xabc0d942d99982 0x6ce16982d911ee) (w 0x28d4499827b0af1 0x8643cb82ef057a 0x1e7414c8b6b194e 0x67c09b81690e66)) (q (w 0x17460286d311ee 0x6cc3c988c10f1a 0x1c740b98711055f 0xf4416883490dfe) (w 0x2e405680bd0f5a 0x3941d980010126 0x124c24e84890c3e 0x36c23880070932))) (q (q (w 0x1d0c4154001812a 0x1b446c8a68812b 0x1b1c606894a82e7 0x192450380d9053e) (w 0xcc1618ac3139a 0x18fc30f83b307da 0x21a16cc007142e 0xcc16186b30146)) (q (w 0x36c31f83b307da 0x252043ca17010a 0x6c4a840958fc6 0x254378832d0d7a) (w 0x17e432785f306d6 0xb0c0438a230542 0x187c1d983ed0066 0x450b80850c7e)))) (q (q (q (w 0x13f2043c00701ca 0xd0e15e826f174e 0x17e4094850700ea 0x288c15080f7071e) (w 0x364367870d16c2 0x1b1c5f486e71936 0x6426a876306c6 0xd7464383cb026e)) (q (w 0x128408f8443086e 0x2b0c04280871736 0xecc1f680330586 0x450b863f0c3e) (w 0x21e06d800701ca 0xb0c30f843d14b9 0x2a4169879e87d7 0x35c35e8cb48153))) (q (q (w 0xb541f580a90542 0xfb401982c3012a 0x2561a483b30c7e 0x3184054ccc90579) (w 0x13cc2f985a313da 0x1a0c0b889e085a7 0x24a416943eb853e 0x224279860107d6)) (q (w 0x10dc1a480d918f6 0x168c630834287d7 0x2d8415085f305a6 0x1b1c36b8c9b07d6) (w 0x4dc26a876306c6 0x2e6c08f843706ba 0x1eb41e88349012a 0xcc1618ac3010e))))) (q (q (q (q (w 0x18fc30f83b307da 0x1c0728001142e 0xbc4370408781b6 0xabc0d9871b0f2e) (w 0x114421f82c316d6 0x268a04ac00702e6 0x5ce41587550a9e 0x23b40b48c8d0e8d)) (q (w 0x85c0b986b505de 0x27b413d82bd0426 0x1af464d82d51252 0x239465a836b0272) (w 0xa8406b864f0be6 0x2b0c04a89cd1446 0xecc1f680330586 0xb440038a170c7e))) (q (q (w 0x176452140958692 0x25345c387810cfa 0x2b7c14c820d1252 0x18cc47b88f90efa) (w 0x4c02e80df045a 0x2545cd811f0f06 0x1eb41e8843505a2 0x24c05c80ad017a)) (q (w 0x41f682ef010e 0x187c00380e50766 0x27c64c40878c7e 0x261c16c843d065a) (w 0xf341f682c30c92 0x18fc1d983d1010a 0x2560038a170c3e 0x25208fcb6b0ebd)))) (q (q (q (w 0xecc1f688b106d6 0x145204ac63f000e 0x187c1d983d10126 0x6ce27986f082e7) (w 0x4343af875d11ca 0x2dac0b987050542 0xfb401982c30fc6 0x21404983cd010e)) (q (w 0x187c31f83b307a2 0x404a8007142e 0x24343b3410d81ca 0x4345cd80dd0e92) (w 0x285c1e88093012a 0x3941d9800107da 0x21c31f861f000e 0x2141e5894a821b))) (q (q (w 0x180404485f682e7 0x1eb421e8c9b0a3a 0x261c14f836b02e6 0x2b0c3248a071162) (w 0xecc1f680330586 0x39450b863f0c3e 0x30bc6804173800e 0x12d427e82f109e6)) (q (w 0x18fc30f83b30fc6 0x24c0198c69013a 0x193c178811a841b 0x1c145118767023e) (w 0x83208dc2c3000e 0xcc08d801b0796 0x285c04283b307da 0x6c42a80070c7e))))))) (q (q (q (q (q (q (w 0xcc1618ac3010a 0x285c31f83b307da 0x5cc043800701ca 0x2f6208dc001021a) (w 0x7cc3a5420d8312 0x1aca0f9c2570ece 0xfb401982c304ae 0x7ca109c3b30c7e)) (q (w 0x285c0b98213010e 0x7ce08680e50002 0xb543528b550eb9 0x32d449486bd0eca) (w 0x1d6c3b3811f0c8e 0x7cc3828a230542 0xecc1f680330586 0x5cc0438a170c7e))) (q (q (w 0x1eb41a484350002 0x43400380e50236 0x158c327808283e7 0x1fec27987650c02) (w 0x20e1168adf0c66 0x1d743b281891971 0xb1c1788083196e 0x2243ad8767023e)) (q (w 0x7cc00180d101ae 0xfb401982c30792 0x285c31f861f0766 0x40b982d1010e) (w 0x1c08d87ad0692 0x70c3594003821a 0x20e30f83b3064a 0x22616a82571945)))) (q (q (q (w 0x1a041168adf0bad 0x18fc1d983ed05de 0xf241f384cb0832 0x34404480828387) (w 0x132c20c81c30e0a 0xb4408d87ad0006 0xf9c1e48087021a 0xecc1f680330586)) (q (w 0x3940008a170c7e 0x31043e24001800e 0x318a001c7bb0d92 0x1eea041cb9d1372) (w 0x12743c384891982 0x3945f98001000e 0x9bc0d840878002 0x1d43de81d503be))) (q (q (w 0x4a4169857313da 0x1cd41508b610be6 0x5c38e80f701b2 0x1b3c36581630032) (w 0x13543b68c870dfe 0x2e6c221843717d2 0x1efc3dd813714ea 0x17406f874301d2)) (q (w 0x2b0c3d9868101b6 0x24c1f6803305de 0x10d450b83d1010a 0xecc31f8007079a) (w 0x21c04a87c70c3e 0x1c9200bc00101ca 0xa00cc4a90966 0xd341a2801902ea))))) (q (q (q (q (w 0x315c20f80cf0682 0x1bf4389815b021e 0xad43c387bb10aa 0x1c1406e809f013a) (w 0x1f1c00b874f1302 0xf3404a8085086a 0x2b0c00087b307a2 0x187c1d983ed0066)) (q (w 0x3940438a170c7e 0x1fdc3dd4003800e 0x5e04983cb0e86 0x1fec607838703ad) (w 0x105c3e28a450636 0x1743d9863f191a 0xfaa00cc0df0f7e 0x1f1406b85510cee))) (q (q (w 0x2b0c16a87fb0d7a 0x1b7402e80db0066 0x643dd8be90d96 0xbc416881730692) (w 0x285c17780df0f7e 0xfb400b87ad0f66 0xc31f861f0766 0x1c0728001010e)) (q (w 0x1d402f87bc80eb 0x1eb41a480190f76 0x37c3df82f1002e 0xcc17780db00ba) (w 0xfb40b982d1142e 0x18fc00380e50766 0x2fcc04380030002 0x1fc2000c0e50002)))) (q (q (q (w 0x2f9c30987dd0a8e 0x94c00040038fae 0xf440508751002f 0x66000861f0766) (w 0x17e538898503a5 0x12240af80171599 0x94c3c44075800e 0x1d4003849d0002)) (q (w 0x1d4099800080eb 0x203ac0070912 0x954396408784aa 0x2562cf85c88113) (w 0x1d600080751481 0x5e00b80870ea1 0x187c1d98c8907a1 0x27e64687dc810f))) (q (q (w 0x49404bc0970ef1 0xcc1ae86b30d7a 0x24c04c80a5014e 0xecc50b83d107da) (w 0x4003863f0c3e 0x21c06d847100ea 0x1fec45240198032 0x37c18f87dd0fae)) (q (w 0x94c45e805d191a 0x18fc1d983ed05de 0xb4403a8001000e 0x337a043c4cb0032) (w 0x2d542a6857b0c5e 0x29e36987dc8133 0x37a043c087002d 0x37c3eb40cf9216)))))) (q (q (q (q (q (w 0x268c154890481a3 0xcec3c488f7189a 0x2a1405b80ab0286 0xe4c1cf835d0e6e) (w 0x135418e8137075a 0x1f743b78b9f0aa2 0x17417782d10fa6 0x376055871881b3)) (q (w 0x364072c9770fa5 0xbbc06840d98766 0xfb412980d9194a 0x4003863f0766) (w 0x2904043801900ea 0x1b5c38140078002 0x1c4d9401982e2 0x29404b835c810f))) (q (q (w 0x43d687f70126 0x5c0038075010e 0x1d8412b87d88003 0x6842908844800f) (w 0x5e2ac8557032a 0x180400b82270499 0x187c2ac83b30ab6 0x3b2000c63f0002)) (q (w 0x78c488407582be 0x26e2043c249036a 0x2f9c63f824f041e 0xa1204bc1a101be) (w 0x97a052c1ff03ba 0x6144a240d1847a 0x37e02d827081b3 0x2f1a086c5af0a59)))) (q (q (q (w 0x66c0de410f8916 0x16d42f4411b843a 0x4964a68673043a 0x143a094c6a516a9) (w 0x74a0b9c57b0a9a 0x25140e941758b12 0x32342a888f48337 0xccc26441b180ba)) (q (w 0xea427382ed06fa 0x70e35286d3191a 0x1b4c0e1846905d9 0x286450e819a8387) (w 0x6ec0df8201129a 0x62402e854f0337 0x2e44b1823e83bf 0x66e0c4819a83e7))) (q (q (w 0x74a04ac1f70129 0x90c11f822f0302 0x8063128c9483ef 0x84e22d846b0021) (w 0x49210bc2071299 0xb742884125872e 0x11a439242278afa 0xdd4184425f88b2)) (q (w 0x16fa142c31f0646 0x1442154c1bd05f6 0xabe2a7818b05ca 0xb2a15ac155071d) (w 0x55c0e742d393ce 0xb661cf85ec85ab 0xc9617982f118e9 0x19f4608860b01b1))))) (q (q (q (q (w 0x276443943438c5e 0x2f421a2c2490466 0x86c0e943498a9e 0x1524601421b843e) (w 0xdae3048b86869b 0x18bc094860b02e5 0xf2e1508928871f 0xa2c442889317d9)) (q (w 0x8cc08681d287a3 0x43653882510c26 0x195c1cb83a31605 0x4a41c787f50132) (w 0x35417989d08133 0xfae23a8c4881ab 0x29b21f9c6431949 0x106632a86970706))) (q (q (w 0x107e40186571509 0x17aa249c5ad0a61 0x64428944a18b5a 0x1740de419185ca) (w 0x14b227ec1a1096b 0xcc25145158b72 0x285c26880850146 0x187c1d983cf12ae)) (q (w 0x1aba042c4470912 0x17b2051c2e50316 0x15ec46e8c7d06a2 0xea458442e58c5e) (w 0x147611a82488947 0x158641f853b1071 0x1dbc26984350239 0x9a43e989770286)))) (q (q (q (w 0x1e2412480a7093a 0x8cc0128029005a 0x224c39b8193019a 0x300c0de82710442) (w 0x13ec29c87d70342 0x1ec400085350766 0xfaa012c7dd00ba 0x128c2f682e50726)) (q (w 0x2c042bd88dd1126 0xf243ee80250faa 0xb600087510a6a 0x6845ce82a918c5) (w 0x14f429d87d50fae 0x1d4402e802d0b86 0xb634080010a6a 0xb208ec2fb0925))) (q (q (w 0x922016c7b104aa 0x996449826504c6 0x1d4402e81a1037a 0x14f43ee802d0a6a) (w 0x95400085390fae 0x242c00142718f62 0x66409840038fae 0x4c64428293043a)) (q (w 0x27c1d4892d0bc5 0x1dbc36280e50b86 0xabc00185190262 0x14d41d985c30af6) (w 0x1f5401686810f62 0x43a8805d04e2 0x14ec04b87d68007 0x1a0400080030fba)))))))) (q (q (q (q (q (q (q (w 0x1f82001c7b104aa 0x1d4402e8003147e 0x3961e883ea805b 0x10d407289750edd) (w 0x1f5422a857b141a 0xecc01687d70a72 0x1ec429a861f0cbe 0x400187e10caa)) (q (w 0x160c0b7402d8b86 0x1f5c072c5ab0f86 0x400187e10a72 0x18bc2bd8c3882df) (w 0xb4050816f0faa 0x19543d8861f0766 0x1452016c0030fc2 0x256a0b7c1d3131a))) (q (q (w 0xf1c542827185ba 0x5bc154c2370c2e 0x28c38b80d9174a 0x1f5c317834909ee) (w 0x1f7429e853b0faa 0xc3f08655005a 0x21b2001c0010a6a 0x14c42ea88fd067e)) (q (w 0x1c5c18181a30b52 0x2a3c0fb80bd015a 0xb6319875100ba 0x17ac0ce81ab0651) (w 0x2a141c985ad023a 0x2743b78c3d120e 0x6761c984a0823b 0x2a141cf85810bd9)))) (q (q (q (w 0x195c32c8893033a 0x4746638678833b 0x67427d8633005a 0xc29a85390fae) (w 0x2143e9402d8002 0x2d5c2d7821d0e82 0xc3e5802d129a 0xb600085390fae)) (q (w 0x1f8457985ab0f85 0x429c87d7005a 0xc4446a402d8006 0x8742f285ed1566) (w 0x182c506894d0512 0x15ec0c48cb90a1e 0x429a802d0faa 0x14b2016c0030c66))) (q (q (w 0x2a140e9898d0b76 0x1d42042c6570cb2 0x330c33c411d83be 0x18cc10682d10c3e) (w 0x62444a8945010a 0x2eec5ab419d89ee 0x834168811d033a 0x14f429d87d50fae)) (q (w 0xc319802d0fba 0x429a861f0766 0x14f401287508007 0x25dc3b740258002) (w 0x9402e8a8f110a 0x1f5c66682550ea2 0x14f429c87dd158e 0xc000865f0766))))) (q (q (q (q (w 0xecc1e640258f62 0xc2c640402d8c3e 0xa2c2d7821d0bce 0x111c33e876f110a) (w 0xb74042802d086a 0x13dc06c850d05a2 0x333431780010a6a 0xb600187d50af6)) (q (w 0x10d41e68b9f09a1 0xecc4ab851b0fd6 0x122430f80010c7e 0xc2e18ac7199a) (w 0x36463340858cbe 0x61449a419d8c16 0x15ec31780848347 0x9401687d70faa))) (q (q (w 0x4c44db876e805b 0x9543a8805d005a 0x1f542bd87b1055e 0xb60018ccd004a) (w 0xc0c107851d0e2d 0x6845ce8c630106 0x14ec3eb80a30d02 0x1c5a042c0010fba)) (q (w 0xd245d2816f0552 0x36404287e10caa 0x14ec3eb84f70146 0x1f54317802d0fba) (w 0x960008535004a 0xb63ea85390ba1 0x2692042c0250002 0x262c1488b571342)))) (q (q (q (w 0x18cc0428189023a 0x2b1c6668489004a 0x21632f80030b86 0x13dc28786710709) (w 0x14ec3ea87d70312 0x18cc04287dd0a7a 0x429a8003004a 0x962c181d28007)) (q (w 0x182c32c8af107ea 0x40421940858cf2 0x14aa080c6070c06 0x16cc3e1411d8b5a) (w 0x19f20b7c8850526 0x2caa0fbc65708c2 0x16f44d3420d855a 0xe4425984e68517))) (q (q (w 0x5d632c81748527 0xfd2154c3531005 0x5d6442867902ea 0xa52145c4190515) (w 0xaa433a42ad84c6 0xb960a6876c8553 0x8920bac46d02e9 0x33844d742258b32)) (q (w 0x1841af42fb8566 0x161c16e84750742 0x9e0138a7e8623 0x3072194c40b13b9) (w 0x101465d4349845a 0x89e2a58226878f 0x32aa1e8c6a51865 0x18ec45843eb8812)))))) (q (q (q (q (q (w 0x115630d89708833 0x2b92236c6a50ca1 0x18bc0b9449382d2 0x64631b819082e7) (w 0x472250c6a50945 0xb141db411d8a8a 0xede32f853e858b 0x2b6a251c627167d)) (q (w 0x1a7c26145158c4e 0x28605088be8987 0x5d20b7c69f02dd 0x18945f841758c5e) (w 0x14ae16089528a3b 0x22b2296c4af0add 0x71c35c453f8d02 0x158e2aa856a8a8b))) (q (q (w 0x742161c2c30649 0x155c11241d18c82 0xc962508b92844b 0x4922b5c61b0cd1) (w 0x315448b41258d4a 0x15ce30e89e88adf 0x70a0f6caaf03d9 0x46c2c741c3882e)) (q (w 0xf7c1ab83150626 0x2cb40f5822f03a6 0x19f430a83e30a16 0x18cc23982430c1e) (w 0xa4614880c7047e 0x462189c40d0a59 0x14f42b941198156 0x20b45cd877c862b)))) (q (q (q (w 0xfd432c80248a17 0xf2a296c8850cf2 0xd5433a43cb893a 0x15e630782508ae7) (w 0xc822bec60b0cf9 0xd6c461458b8092 0x1b4c01081c286b7 0x80c213869a8043)) (q (w 0x152c63b85e508f2 0x16cc5c48b550af6 0x1a7c32a8a0d129a 0x224c0cc81bc88f3) (w 0x18cc4818289129a 0x25342d985e28b1f 0x1a7c23c8a0d0752 0x92a23cc57b0caa))) (q (q (w 0x83c27a45a98c26 0x13d600085350f56 0x3922d6c3030595 0x94c3e480e58d3e) (w 0x8620b80208b6b 0x21322dac5b50005 0x1efa2dcc8430a72 0x94c2ddc7bd0a72)) (q (w 0xc00085b50b7f 0x1746466882c8b6b 0x165412882990be5 0xbbc29785310c26) (w 0x1eec298c48912ae 0x68400085350766 0x175600182530b6a 0x4322ebc2530005))))) (q (q (q (q (w 0x14d40d083a91272 0x4362ea86a50002 0x1e1c01087050e9d 0xc1e483e70bae) (w 0x4342ea85b50d02 0x8600180010b7e 0x145a086c05d1269 0x16d602e81a38346)) (q (w 0xc2eb87c917e6 0x175601080010a6a 0xd0a2ecc51b07d9 0x2e6c3b681311512) (w 0x1eec29a861f0766 0xabc12b874f00ba 0xc01085d50af6 0x1db21a1c5d70002))) (q (q (w 0x10d4223867d0262 0x24c1ae8137185a 0x1d3c02e819d0686 0x1754317853504ae) (w 0x415787bb0006 0x4c6010857b0bae 0x97c1bf8c8d17e5 0x178c10e81750132)) (q (w 0x1a942eb83a90942 0x14d4010857b0262 0x33f2010c0030002 0x130c3e18383085e) (w 0x266579869f14b6 0x1f0c1c1842f15b1 0x26429c8a5b0986 0x16e4621869f15e6)))) (q (q (q (w 0x18cc1168b6b09f2 0x1d7429c875e8133 0x8404c80008263 0x14d41d985308133) (w 0x820bac1a10002 0x14e43bd419d96d6 0x95c0988b250a16 0x42e880031736)) (q (w 0xd0e0ce80990042 0x841a182170709 0x253453e81d2842f 0x95c09843438c66) (w 0xc000819d0987 0x308c66081c2833b 0xf9c04c8681033a 0x26610b80210792))) (q (q (w 0x3c008800b059d 0x182c5068125033b 0xe3c0b9845908d2 0x85c35280990312) (w 0x21242b040218042 0x49612b89088133 0x8400182531495 0x8404c8b6b0002)) (q (w 0x24441a241738002 0x1efa10bc1a10387 0x20a1a2c7c50a76 0x429a84f5042e) (w 0x429a84f701b2 0xd12041c1730042 0x84000808304a6 0x6bc12440038006))))))) (q (q (q (q (q (q (w 0x19c433983430332 0xa3c11681890a22 0x1743b24021870a 0xecc4cf80208107) (w 0xc0b985350c3e 0x5cc00189ab0002 0x19543ff887a8007 0x32c1ef41738c62)) (q (w 0x195c1df89b1172a 0x80c0e941af8c62 0x13d612987ce871f 0x24ec285c2550f61) (w 0x13dc0c5895e8ac3 0x165443982508bab 0x17ec43586870532 0x1fc2298c4890a62))) (q (q (w 0x24c22ebc2cf0596 0x1796307861514b2 0x1604541860d16a1 0x17de4888c268bd7) (w 0x15862b0893b0ea1 0xf92305c41117a5 0x18c448083dd100e 0x4416443e588e6)) (q (w 0xb9e17582e7001e 0xbae32181a10a61 0x152417545318a8e 0x104430583e48c1f) (w 0x11bc39243e588e6 0x99c14a460b88ba 0x17cc4fd83ec8c4f 0x2fc3aa465190d6)))) (q (q (q (w 0x275c4c44661815e 0x1ee035807a8ccf 0x684042826509f9 0x1a9423286310a8e) (w 0x1a9423288d6810b 0x25c042856084cb 0x2143dd44fd8266 0x13f62b0809709fa)) (q (w 0x13f4338c2530f6d 0xc27e87cf0006 0x11741df83da8cef 0xddc2f446838c62) (w 0x2ca425d86988bd3 0xb4455f44bb8caa 0x5cc28b46af8aca 0x78c2f446b388ba))) (q (q (w 0x2e1c48889470ce6 0x195454284c50b62 0x244415885831186 0x18c41f386b3098a) (w 0x12ea262cb290996 0x2d5225dc4c50566 0x311453844c58cae 0x200c1ab83dc8b07)) (q (w 0x17a632a863110f6 0xc82339c4a71751 0x1fe465446b38726 0x129c53646b58f6a) (w 0x2ca40b9891117f6 0xc2235cc4650ed2 0x24e40c98085189a 0xea42a88c8d1922))))) (q (q (q (q (w 0x21623283e70d72 0x1cb20acc25502b1 0x2e840e546b984ae 0x16cc54387e1077e) (w 0x8742a8874107a2 0x72e2328c450686 0xb2a35ec50b0ea1 0xefc1ef80af0362)) (q (w 0x323464884c90326 0x1c5a361c41102be 0x22140b546c791ee 0x323410e822311fa) (w 0xa4c1c1837d0e82 0x18c42088c31188e 0x1054541429388ca 0x104c06085e88d97))) (q (q (w 0xb345d746cf88ca 0x2e844de86268db7 0x119446583bf17be 0xab2313c4130c62) (w 0xde45f088771742 0x104c61584e702ca 0xab412546e38962 0x1b3c2f285e90176)) (q (w 0x18c40b988cb0826 0xe4427345e588ca 0x4541f246f18822 0x139a1f2c41113ee) (w 0xa2a379c411073a 0x5cc08a82ad0d8a 0x45623286311196 0x162a1a1cc450685)))) (q (q (q (w 0x3045d8458b882a 0x229c1ee46f9882a 0x98415346fd8182 0xf6a130c92906e6) (w 0x2eca386c2e1082a 0x1b643764711882a 0xbcc0fd826102e2 0x24cc54689290f5e)) (q (w 0xbc444441fb8b2e 0x2b0442b42618b32 0x1bb605d83dc8db3 0x10ee240843b09a5) (w 0x197c3f08ac70975 0xee45ee44818b86 0x13cc1f688890a0e 0xc8c3eb82ef05a2))) (q (q (w 0x1742a8860f0642 0x36c23887d5114e 0xee626a838718be 0x154425dc0c10b1d) (w 0x29a22c7c7b100ba 0x1054534460f914e 0x87c29985068e27 0xf6c3f0891105a2)) (q (w 0xfcc279819f11ee 0x2bc3eb8717149e 0xe3439b80ef019e 0x1f7430e805d1922) (w 0x3ba299c7d5114e 0x20c474871d882a 0x2f0c3b5408381b6 0x153c19147338e62)))))) (q (q (q (q (q (w 0x1d1e170841500ba 0x163c2994763870e 0xc26a84d3086a 0x3244527458f8c62) (w 0x134c39284350d96 0x1a0c18f819b06ea 0x1d1c17088010a9e 0x105402e858f0337)) (q (w 0xb2c44989a28b1f 0xee419080af04b2 0x3244240855101de 0xc453853300ba) (w 0x10d426a83870c62 0x18fc2c7862109a6 0x295a12cc4d50ec6 0x1dc39a43b98df2))) (q (q (w 0x6d455188f9071a 0x2db40bb81db05de 0xb4436e85070a06 0xf6c017819f065a) (w 0x1e9c21d84f31576 0x2bc46887bf149e 0x1ef407780cf01e2 0x94c06d84710f82)) (q (w 0x324402e84150c7e 0x317c20a805d11be 0xc32f83b909aa 0xbe58382590c62) (w 0xbc20a805d0335 0x1c4a017c25904a6 0x253a017c02f026e 0x1e1a03bc7870182)))) (q (q (q (w 0x66e34f8aab14b6 0x1e1c03b822d0a89 0x122c23f878904a6 0x94c66e4077805e) (w 0x4220cdc69f0336 0x243c0d089b10466 0x26bc12785a90496 0x195403b819b0566)) (q (w 0xbc245847f0c62 0x426308827080ef 0x1f84077825311c5 0x122403b841500ba) (w 0x1cb2017c003005e 0x1d4203bc0b511ee 0x966129819b805e 0x13e44d88a4f1885))) (q (q (w 0x2532196c6550c62 0xee6116828f0b36 0x6040d089110491 0xee41c2898b065a) (w 0xcb611686c10c62 0x67c4a780b50e59 0x1206360824f121e 0x1c2c4f6827b0579)) (q (w 0x21842d184d518be 0xa64645886b0be6 0x1d842388ac30902 0x1da414887490336) (w 0xbc12c874f065a 0x9ec298875e84f7 0x1d3c19687690eca 0x47a13dc02f04b2))))) (q (q (q (q (w 0xcb43b4827b07e6 0x47e01782590e9e 0x966017893b0335 0x9643608077058d) (w 0x122c3b4874b0566 0xbc32f811f0912 0x1d24148825880ef 0xbc0cd8077029a)) (q (w 0x47e017856080ef 0x13e462183b116cd 0x8b41dc853f070a 0xbc08f851904ae) (w 0x1e22017c0770c62 0x382069c0d304da 0x6f416180430136 0x2d9c1dd855107de))) (q (q (w 0x253444981990087 0x19f204dc0d30512 0x224c47e86590bb6 0x1c5c0cf8043043a) (w 0x34c04d8903016a 0x18c43f0876f14f2 0x47c14886c100ee 0x1f74269843518be)) (q (w 0x10c1f987e08087 0xbc31f86d9005e 0x1b1a017c07704ae 0x1b0435d82b3016a) (w 0x24aa021c7e10f12 0x95c021409b8a9e 0x47c01784890916 0x47c5b587d700ee)))) (q (q (q (w 0x2682017c07704ae 0x1dc017811f0522 0xb842d6831e805f 0x175420a805d1002) (w 0x1de12a83448087 0x34e3af853b0ec9 0x3863eb85390fa9 0xc2400781090d95)) (q (w 0x1d1c341831f06ea 0xb84318841500ba 0x1df429d87808213 0x26408480d2823f) (w 0x384017419b8a6a 0x14d41f3810904b3 0x8435e426d805e 0x14d4136825905c2))) (q (q (w 0xbac3f04259805e 0x964072802f0a6a 0x9662ea80ce81cb 0x12ec01785bf01c9) (w 0x9b6017853500ba 0x130a13dc00b0599 0x9b6072802f04da 0x14d41f381091275)) (q (w 0x39613680e5005e 0x224c148c199036d 0x6241c28289129a 0xbc29a826d01ca) (w 0x11cc066816c81cb 0x2fc648818301e6 0x17406f85d7069a 0x132c2b086951352))))))))) (q (q (q (q (q (q (q (q (w 0x3940d0802f0a6a 0x39412c80e516d6 0x1f5a066c02f0a6a 0x1da06fc7dd0a76) (w 0x2640cd82e10042 0x334017853507ce 0x1f7429e87d48043 0x396066802f00ef)) (q (w 0x60c10b82eb10b9 0x1744d48c030bae 0x8429a86950df2 0x39409280cd005e) (w 0x8412c80cd005e 0x1322010c02f0a6a 0x1ed41df858b05fa 0x3045d0815f0f9a))) (q (q (w 0x311c61883a90822 0x1bb2017c6a508ca 0x18c42f540cd882a 0x1f4a072c41108ca) (w 0x45427840f38042 0x1a842f486cf0552 0x45623286310caa 0xc62092c3bf1331)) (q (w 0x1da20cdc3230072 0x1ad4361425991c6 0x3244017893906fa 0xea40728c47191a) (w 0xf9c20982650aa2 0x8466684650c62 0x32ba136c0f30ea2 0x67c47b89d71312)))) (q (q (q (w 0x5a407780af0e2e 0xc11c860f02be 0x1194648805d0826 0x185416885ce858f) (w 0xb1c3d88ba10dfa 0x1f5408a861d09e6 0x3cc23280030826 0x9b63a8826d0132)) (q (w 0x1d042f686af164d 0x9543d88343043a 0x18742a884110752 0x3cc23287d501c2) (w 0x9b401083e7199a 0xbae11c850a858f 0x232c17583b90f61 0x843e984650c62))) (q (q (w 0x1bc4379841e85d7 0xbac3f081fb08fe 0x1f4c23287dd0c62 0x620fdc7d50042) (w 0x662e381f50ad2 0x12c47b80d10115 0x1ec435d80b50e2e 0x641c38c9304aa)) (q (w 0xbcc0ca87890822 0x27843d787db05de 0x7ec66c85971266 0x1f743ea846504c2) (w 0x2643e987cb0fb2 0x8431f826d058e 0x94c37c87ba8117 0x346010808b0eb6))))) (q (q (q (q (w 0x21635282930109 0x21435282930395 0x72e064872c810b 0x7d66238b471919) (w 0xbc49c82fd0d85 0xea46238c8d03ea 0x18c41f3802f8aa2 0x99434086a508ca)) (q (w 0x1194318802e83f7 0xc62017c2650d4a 0xea45a882ef0d5e 0x191c1f684110aa2) (w 0xa8424e8a2310d6 0x1202132c4650c62 0x9943a584230b06 0x187435284650c7e))) (q (q (w 0x22c04281fb0eba 0x9644b341fb81a2 0x45412986310f92 0x34404580030826) (w 0xf94362411583f6 0x2444401828b0772 0x195435088cb02e6 0x119431881150ed2)) (q (w 0x20a08ac1fb01a2 0x1e1a041c3cb04a6 0x330407780c104a6 0xc209808300ba) (w 0x7b40bc874e8107 0xa7414f848118da 0x5ce3b084710532 0x86415e88b516dd)))) (q (q (q (w 0x13a409b81610e5e 0x21d4494864708fe 0x1d2c00c838702e6 0x27841e587db05e6) (w 0x18fc318893304c2 0x18743b0846508e2 0x1d94208859709e6 0x7ec08a80830eba)) (q (w 0x7d200cc0d10116 0x394623802f0ff2 0x6404c81310d4a 0x661f380d108ca) (w 0xbe1c9839f0015 0x6604582570031 0x2d4a041c54f0211 0x104c371862705ce))) (q (q (w 0x119431888cb0d42 0x1b6a045cbb50b12 0x2bc05f800f05ce 0x104c04586e30c4e) (w 0x119431888cb0d42 0x22e5da85890b0e 0x20e00c83e70105 0x25fa068c2530ea2)) (q (w 0x13ec3ad87bb0182 0x396010801901a2 0x62456e86110135 0x1194041874f022b) (w 0x20e00c80d101ca 0x1ec2068c25701e5 0x3442328255022a 0x20c12b80190106)))))) (q (q (q (q (q (w 0x1792041c7d70033 0x94c04140d18d42 0x20c46f87be8107 0x20b43af841300ba) (w 0x1f5a041c0210032 0x66041801904ae 0x3cc1298b6b0f75 0x342041c0190042)) (q (w 0x20c06d8681010a 0x642b080210cee 0x3460e68342810b 0x2160428b6b0031) (w 0x842b0808b09f9 0x8604180850032 0x284c43982050371 0x8bc164898d03a6))) (q (q (w 0x1f8c01040838462 0x19bc30b408b810a 0x62419580830a1e 0xe1427b854301b2) (w 0xcac2ea808b07aa 0x21401085430c62 0x55439840198032 0xdfc2de4021829a)) (q (w 0x15e4201820b0a52 0x20e34c869b0c1a 0x1f02042c2530fb1 0x14ba042c08516d6) (w 0x2112045c2ff0a92 0x14c19c4085810a 0x65431e852681cb 0xbbc2ac8557197a)))) (q (q (q (w 0x1e92079c4ad1842 0x289a08ac0550aa2 0x2c38341618192 0x181c5c38469001e) (w 0x195463c8a2d17ca 0xdfc15884ad14da 0x12b45f586a114da 0x128c3e04173943e)) (q (w 0x934158836a83db 0x20ea0fac655049e 0x1484546853b06da 0x15642ab81f5032a) (w 0x5143ec41f58c7a 0x11fc58381f483f7 0x7d6260879903f6 0x213c127863d1685))) (q (q (w 0x155c0fa869f0d26 0x103c5ad41f58ab2 0x14ec28f801705de 0x18f42ac8557109e) (w 0x296c12987c0802f 0x215c3ec81f5002e 0x20bc2068172802f 0x3ca00bc857002e)) (q (w 0xbbc3b840f3881a 0x15642ab8401197a 0x23cc0f641738c7a 0x134c21a84451022) (w 0x1f642ad8555028a 0x5cc23f84c10f32 0x5ce079882f10a6 0x204422286251061))))) (q (q (q (q (w 0x3cc41781730812 0x214003801710a6 0xff200bc82110ae 0x3ce23f8085881e) (w 0x1a0436c824b0c2a 0x155c2ad898f0c76 0x11fc2f941738c76 0x7b61278cbd0532)) (q (w 0x1a0fac60707f5 0x1e410801702e6 0x1efa00bc2a10be5 0x115c274417385fe) (w 0xdec27441fb8952 0x17fc1f6420b8966 0x2c8a117c86906ca 0x2b7415442658d42))) (q (q (w 0xefc22c86570752 0xa2e12b87ce84db 0xc00c82938eae 0x9b6318826c858f) (w 0x1f44175c2570eb1 0x13ac0af82c717ca 0x86447342c788b2 0x15945f2881d104a)) (q (w 0x181c219811307ea 0xc1c383331006 0x2f6c17542f38cae 0xbcc31786790226) (w 0x5ac1d480030cae 0x116427584e70756 0x14243024113858e 0xaa462e8617052a)))) (q (q (q (w 0x195c19986790cea 0xbce12987b885d7 0xbaa195c0030c66 0xa5408881050462) (w 0xccc33c8c5d04ce 0x116419584310cae 0xbca088c3a902ca 0xa52144c0030512)) (q (w 0xaa462e828903be 0x44421986070cf2 0xccc089816517ca 0xea416384eb0cae) (w 0x1f42088c45909ce 0x4445f281138006 0xc1fe873c8223 0x1cf41e184e70756))) (q (q (w 0x116427383ab0222 0x643e841118006 0x23ec0ac42898f9e 0x19c214ac75702d6) (w 0xaa414a87cf03be 0x9b416384eb0cae 0x116427383a90756 0x13d447041df8222)) (q (w 0x1164273826d03be 0x181c5c341118222 0x9b601f825083bf 0xa563db80030f71) (w 0xb1e00c80030e1d 0x12ac20582f907f5 0x31e458d82cc85d7 0xe4417c82eb118a))))))) (q (q (q (q (q (q (w 0x2bba179c4ab0816 0x2c3c67e82c915ce 0x102c00780110016 0x2bd400187fc8657) (w 0xce62558bbc865b 0x1eda1a6c4a50221 0x19b21b5c61f0c42 0x131a1b6c66b0bde)) (q (w 0xdee20083ff085e 0xee6246859d0be5 0x92a092c45f0249 0x12b42af43bb94e2) (w 0xf9602c873487ab 0x107e173846307b5 0x1f42211c56506d9 0x2344121442f8002))) (q (q (w 0x10c611c826f04fe 0x6ec62680510bad 0x202a239c6950342 0xc8a240c0030032) (w 0x1540df85e10056 0x12f425b8724891b 0x1ee400c82948977 0x13f6526887e8987)) (q (w 0x2faa24fc891093d 0x10d41b64509895a 0x1406168850107ba 0x23aa285c61f0d61) (w 0x17c41e7436986d2 0x1484115851e8a4f 0x14a612b87168457 0x32a298c439162d)))) (q (q (q (w 0x274293453388ce 0x159422a453f8c36 0x11442f88a148a8b 0x149e30f85268aab) (w 0x2fea2acc40d1239 0x1304201455b881e 0xe2624283888abf 0x156a2b0c2a1140d)) (q (w 0xcec19a833104ae 0xb3416584028ab7 0xb2c2ad83fe8ad3 0xcec19a8a85059a) (w 0xb2c1ff455b8662 0x1bec1154579859a 0x18e41ed422b8e06 0x14f42c88ad88b07))) (q (q (w 0x2b622c3c5c30a6a 0x161e29e85870c6e 0x16422c5c5fb1359 0xb3c31a854f058e) (w 0x166e20a80888b1f 0x5e432584530449 0x9d43f6836d0b8e 0xa042b3862b171e)) (q (w 0xe1c2a4872b02f3 0x33418d831f0026 0x14f412a8bfb00ba 0x166c1ed86310e32) (w 0xafc2e1858f0e12 0x2bd416682cb0592 0xcc419a833b0ab6 0x159c28a8a8484eb))))) (q (q (q (q (w 0x18d431887090e32 0x10d419883350676 0x16c1d7451584ea 0x2222c7c319063e) (w 0x2bd4163847b0176 0xcc419a833b0ab6 0x5e4384408984ea 0xc7c1c385350a9e)) (q (w 0x4c065805d0636 0x2245d784670e32 0xb2c16482bf07c2 0x145413a8239059a) (w 0x32e2a785908113 0x14ca044c59b0111 0xc7c2c783e100ba 0x1cac2a485150b36))) (q (q (w 0xb242e182750112 0xcc419a82cd0596 0x14ec22640898472 0x2bd438782cb0002) (w 0xcc419d855b0112 0x2c341f14089866a 0x5e631c84350896 0xdb40bb826f1315)) (q (w 0x1c2413ac56714ca 0x18e42e18591057f 0x104463882cd02f2 0x1e9c2c380010e1e) (w 0x1c6416782c90112 0xcec2ad8af5058e 0xafa1f1c331066a 0x31c40bc83e30a9e)))) (q (q (q (w 0x18e438c82cd0822 0xb1c2c380010e1e 0x156c57a82cf0592 0x1e9c19d8331066a) (w 0x32c56c41798112 0x5e41ed843504ea 0x1c64000870f0c72 0xb3c2e182c70b0e)) (q (w 0x156c57a82cd0592 0x1e9c19883350676 0x25447540898112 0x114c22082770506) (w 0x32e294872c812b 0xcc419a82531509 0x182447741798676 0xafe0cf81b484eb))) (q (q (w 0xf82088c6a10221 0x2543f642c7817e 0x159c32484551906 0x18f45b5881e812b) (w 0x2024228831487c7 0x32343518c06889b 0x11fc1558b3c8a2b 0x224c28a881b09a6)) (q (w 0x11344128551037e 0x7cc3bb84510272 0x21c30181950332 0x8fc122882704de) (w 0x61c0288c231012 0x1e4411680090d82 0x1f8c40e8539147a 0x94c3dc8b6b103e)))))) (q (q (q (q (q (w 0x6fa043c2570eb2 0x7cc0b680570aa2 0x81c1ae81810442 0x28f411680ad13f2) (w 0xaac47787288557 0x219441342ab845a 0x1e4415089670c66 0x94c3dc83e318a2)) (q (w 0x28da226c6811036 0x55c4138777088a 0x11342e9835d129e 0x94c3dc82570eb2) (w 0x1ca2226c8091036 0x113428ac0ad017a 0x94c3dc82570eb2 0x94c3dc822d11de))) (q (q (w 0x1d6405e8086889b 0x21e12987b904ae 0x111c4a78315104d 0x81c0c081f30eee) (w 0x209440e822d13f2 0x1ca415580ad13e6 0x113441485a7010e 0x1ee412b87591012)) (q (w 0x2fda155c81b04a6 0x1c7218ac22d16ca 0x2a92226c0c1008e 0x141455d8b61123e) (w 0x13cc30e8a07057a 0x31443c881450a72 0x74c48785d30532 0x11343948c0104ce)))) (q (q (q (w 0xc544148b6b103e 0x5dc0c0881d04de 0x18e436087e30486 0x206c15580c117ee) (w 0x1ee41f1822d0fce 0x99e12b875904a6 0x90411f82750a29 0x199c15f4241845a)) (q (w 0x2b439488f70362 0x33045d5874302d2 0x27943bb41b180ba 0x8b45fb88091716) (w 0x308c413824104de 0x9320d8c8290362 0x2272120c22d035a 0x327c41242ab8996))) (q (q (w 0x67c47b86d3194e 0x3c405681690e52 0x90415580ef110e 0x14e4279850705a2) (w 0x207430e8b6b103e 0x6c40bb8189030e 0x1d6412987b91052 0x1d0a0d8c26704ae)) (q (w 0x169c0438729015a 0x1d643dc82670362 0x1ea043c25704a6 0x12e45f24045808a) (w 0xdfc1c1840080f7 0x90618289da8363 0x99e1de84a507f9 0x1f82155c639163d))))) (q (q (q (q (w 0xf0415542bf84ae 0xc1620884e88557 0x462013c1e9004d 0x18e44b3411982ae) (w 0x206412987c904b2 0x2f920f4c7e1057e 0xbfc5774259894a 0xb1e17182c6857f)) (q (w 0xc1218ac45f07bd 0x2d41ef430588ce 0xb2a1efc6390782 0x3b2046c029011a) (w 0x1a8c55e43e382ca 0x141602487a6889b 0x14ce197833708f5 0x161e26b814d0f61))) (q (q (w 0x163e57382f90015 0x22c3d389611319 0x13dc0518c8501b2 0x14d452583450c5e) (w 0x28e2e182950117 0xa562e1868f0689 0x109c1bb83510e49 0x167622b87248b37)) (q (w 0xe661d283990e49 0x9421d2c46f07b5 0x147c0ca82ef1226 0x6543b945ad8a42) (w 0x2aec11545bf96b6 0xe6c392422b94ce 0xe5c1d187248737 0x13c42528398872f)))) (q (q (q (w 0x11ac39244f189d6 0x59c278845b0672 0xce6177888882cf 0xbbc17f89330f7d) (w 0x171e2228b4089e3 0x2422e7c39f16b1 0xb6c3924091846e 0xef412082bf0652)) (q (w 0x2f5c45d859c846f 0x8dc2dd86350ea6 0x1c9211bc405077a 0xc6215fc635083e) (w 0x107e34782ff0b36 0x167618c859b0801 0x1c9422f8c4f0ed9 0xe1c1d6839f0e6a))) (q (q (w 0x17563a98bd7086a 0xc8c02a8c790f4d 0x1d4c2ce83010baa 0x309439a459d85c2) (w 0xc8c3a3805b0e9e 0xd142ce847f0b36 0xb843a98435083e 0xef4457441f8a6a)) (q (w 0x107e203841f0b76 0xa5412084a5057d 0x8dc3e283451496 0xef420f87bb080a) (w 0x90625d83fc846f 0x1eda14ac3a90689 0x104c15fc7b90002 0x5543d8441f881a)))))))) (q (q (q (q (q (q (w 0x175620784008b3b 0x26a0a8c1510e9e 0x544433409b8316 0xe441ca87bb0e6a) (w 0xdd4261859b070e 0x10d41c385868bb7 0xd4439284610eda 0x176e2ed825f0f76)) (q (w 0x17861d68c4f0e69 0x17963dd84351305 0x1d3c2f4c1530f61 0x16ea2f2c7bb0bca) (w 0xeba146ca4b051a 0x1a5410b85d7182e 0x2e741818a610342 0x17ae1a8828d0a6a))) (q (q (w 0xa342f585b50689 0x2143dc45b58a6a 0xe1c2da87c907d2 0x17943dd859b086a) (w 0xd4423b83370852 0x2eac5f945b58bb6 0x138e3d885b509c6 0x16d61c883290e49)) (q (w 0xd4422b83910e49 0x13dc2c845e589c6 0x14d452582e10c6a 0x10d41c385e10b23) (w 0x17943dd85db06a2 0x17ae271845f0eda 0x1db42f585e10689 0x1eec21a838708be)))) (q (q (q (w 0xd122f0c4e30bca 0x178439283930b22 0x138e2ed835109c6 0x1eec39a859d09ad) (w 0xe1c3928391072a 0x1db22c8c351086a 0x115c22f87bb0b0e 0x161e21a83870b22)) (q (w 0x1d3c2c8c5e909ad 0x10a41fd840f0b3b 0x16d417f87bb08ee 0x161c3db80010f72) (w 0xd442cd8435070e 0x1f2223bc4e30bb6 0x29343d845879406 0x17860a184d68b6b))) (q (q (w 0xd442c784290109 0x166c20784010b36 0x10d41c385908853 0x149a2f2c4290e9e) (w 0x116c3db89810b6a 0x1eec1c8872508ae 0x1f1c1a884350bca 0x19ea214c4290bb6)) (q (w 0x10ac17d45b590ee 0x2dc423d81370f0e 0x170c21a84cb09ae 0x17965f087248857) (w 0x1c94334837919c9 0x13842338457149a 0x1edc1a8859b086a 0x138c21487b90002))))) (q (q (q (q (w 0x1ec42ed87c70c36 0x117c15985e486f3 0x1ab45b8842b0f0e 0xe1c2e183790f76) (w 0x176c1a8859b086a 0x1ee400087b708ee 0xe6a1bcc4e30852 0x1e1c39a876d024a)) (q (w 0x135c5b88155029a 0x1edc1a88435070e 0x138c21487b90002 0xe5a092c3790f8a) (w 0x4943d8439b88ae 0xde43e2839b0f76 0x10a43dc80010f6e 0x85462c412589c6))) (q (q (w 0x1cd41b9856d0b96 0xe643e28a45153e 0x119c22b839b0eda 0x11540ee83e90f76) (w 0x4943e486491406 0x10a43dc80010f6e 0x186c27184770f7e 0x1f043d985db0f8e)) (q (w 0x1cd2092c435070e 0x1c342ce42159386 0x18d41df8125070e 0xde456e87ba86f3) (w 0xefc09285670f7a 0x3343b643998f6e 0x135c4e9814d05a2 0xe1c2c8874f024a)))) (q (q (q (w 0xde61bc87bd09e6 0x1eec1d585cd0e69 0x1edc1c3853b06f2 0x159c2e643798732) (w 0x2b741d587bd0e6a 0xe6629d8125070e 0xe621cdc16918d5 0x274a1f4c7b7077e)) (q (w 0xb4417087bd09e6 0x112c3b6893b019a 0x4941bc83e90f76 0x99c26140cd8f6e) (w 0x1aac3a982a884cf 0x101413343798cae 0x130c2e1812506f2 0x1a0c1858b3484cf))) (q (q (w 0x23842618267080e 0x3363db80cd0f8e 0xe1c1c683e50635 0x2604168840f09ae) (w 0x5342f88527079a 0x114413f810b0c36 0x852133c0010f72 0x3c412581690532)) (q (w 0xff4044861500a6 0x102c13f813918f2 0x43dc84ad0602 0xf144ff82cc82d3) (w 0x5a43c3815f1132 0x43dc83010816 0x5a443f87c882d3 0x5a6228827f0c36)))))) (q (q (q (q (w 0x308423f8a1b0f91 0x43dc81691832 0x260429341698f7e 0x19a43238b20842b) (w 0x11fc3e4826705f2 0x1ab40a684d31406 0x197c2e181690f76 0x85400087b90c36)) (q (w 0x5a6085827f08a2 0x1ee40b482ff04cd 0x30842c342678002 0x5a417f82670f76) (w 0x114410a80010f72 0x24ea0b4c10b04fe 0x1ef426b83870e8e 0x1edc13f836d0ace))) (q (q (w 0x8560a6844b02d2 0x99e31e8c350f7d 0x140c28385c51705 0xd9c21a83db05a2) (w 0x4ec26a84d318be 0x2f341de82370eda 0x1ef43d984090c62 0xc2e3e384c314ae)) (q (w 0x2a8c2bb85a50e29 0xee42cf856286f3 0x140c28381db06f2 0xde62a88b9683b7) (w 0x12443b688db0f0d 0x1f2426b84d5088e 0x1db21dcc4c30d3e 0x111c219878701fa)))) (q (q (w 0x135426b847f0922 0xfa625d8ba881fb 0x50c0a884b90f0d 0x1db444281f682a3) (w 0xb4461a874f1172 0x15ec49e83b70b5e 0x14641e184fb0c5e 0x8dc3db808b0146)) (w 0x7de26183290f76 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,16979255381),(3,876630),(5,119860593524869),(6,954862087519248519),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,572017632124346399),(12,16980287575),(16,702640713217089569),(18,1139543212782207150),(19,108312969576589),(22,125356473131072),(23,132505782591621),(24,9445872506202152616093),(29,113260906021007),(33,1044962122512638105),(34,7674566198024459092103),(47,8191138089630942093469),(54,725163659088871452),(55,67102983767833649421090950),(58,1013428674085724308),(59,131956697014336),(61,120411020517535),(65,9445881515600565166270),(66,122060220809369),(67,14362001473),(68,80273342496881),(69,9335133483417182478388),(70,896314743211597958),(72,945858736420978835),(74,2576175540341064609140986591330333),(75,17047617767),(76,131956832239721),(77,125909249728645),(79,1013418778078085184),(80,3136185199805092503558),(81,9335007363381666324532),(82,2251617368972795316747496375877660),(83,1013417678566457408),(84,2353017036080757928150957761601568),(98,990910679572783237),(101,83572682702980),(102,542280910222408254704012763188),(103,1892484),(104,9445872508950931792053),(105,1080990364607520792),(106,4058752127208035393543),(108,1139538264443338925),(110,76168119602493448403320956),(111,131956831232064),(112,126459138875456),(114,118761551241349),(121,118211594100831),(126,340318925133190241072442937234765140885536),(128,9039904516195933970589),(132,76473118415829319271751833),(134,1085495065156288665),(135,436899747228819487),(136,9408979012007554146520),(137,139102582906944),(138,132502963724421),(140,8191345248066774179987),(141,1085495065290276999),(142,132506655146191),(143,1080990364875956252),(146,121510062096436),(148,9335178533710396661980),(151,8191250673024489439367),(152,1035953268822188056),(153,15033172021),(168,542282724275522201175669874705),(172,1474585),(176,1031441424804364421),(179,633893310161429836368423559220),(180,445696197244032437878606168093),(183,1148557009375174813),(184,161631296610310),(185,968383333372051508),(186,1040401339421220949),(188,80273342496821),(191,1315079681447600132),(198,99517413433477),(200,1044961022799421573),(203,5192923331761572758825936777707600),(205,1044953874766004359),(206,124809201172684),(209,1148550411701756040),(215,5132009245120630334746427953217688),(216,131406136795343),(217,35062686155517870314504269),(224,72846340952470835795624072),(225,1148545463831855270),(226,1769972931565568044),(229,64381978300462753186365464),(231,87971467567237),(232,4685981958661636603942),(233,12483674284),(235,20605326119329653072614739004164243522),(236,508960090515578897),(237,778600533172947110715081399085234777320967560874336698426),(239,77380587633858431497527470),(243,140203907670214),(244,17046683732),(246,972895728153124974),(248,88860401641707632467689495),(249,815247201072816281),(250,1103503968993730758),(251,76473081517832072384553012),(252,4612109407376003186714),(253,68010158000121807321170079),(256,563003285440184340),(259,1482927),(260,122057536045215),(261,68010194893606654997430431),(262,140200551743647),(265,1013431426018943123),(266,445696197244032444475675934749),(267,140203303690412),(269,12483698833),(274,279808000370424893023302664236),(275,132506520756388),(276,123155503644737),(277,10779834717160981827742390518693961323023272788000),(279,35667149065317488052002886),(283,968391029953470516),(287,103366241058964),(288,77076990962261834711072820),(291,1556661),(300,123709756735703),(303,9335065932723052249140),(304,35667481111223211886567503),(306,77078356133924276428062926),(307,7933045806583170129972),(310,109414159106183),(312,9335151507164830122189),(313,572025879938302012),(314,2007175),(317,8043730788922128744582),(322,70126184012817578937352326),(324,139102582898752),(325,14227767321),(326,9408866397273226813492),(328,127555161415844),(329,14228324436),(330,8486515698733597663284),(331,4353900032388126728239),(333,21104030009139818081447655068085469228),(337,572022030170808351),(340,633901773896676373164203933905),(341,972894630655205523),(342,860291444757594268),(343,15839568005),(346,831929559901757939104627564577),(351,963886880570277940),(353,262474421489161483201370275844),(354,32039670540121858879045636),(355,9002984002601855688837),(356,108311694327940),(357,109411205955716),(358,116008275722372),(359,124804368744580),(361,109413353537668),(362,87421711753349),(363,1747442840008957956),(364,9445818463007429730480),(370,6641530481407984828449),(371,1031444175731146949),(373,123709488251087),(374,1026937276964839556),(377,127558450077903),(378,13503584177088541343790),(379,172882053737945906179786646018786895183916),(381,77078245453459833968918687),(386,8302034749398522790045),(388,1035945575865442438),(389,2542574903119841098578589574425321292547129375),(392,1139536613564719249),(393,1040455223410417817),(394,73752555643291296035217556),(402,626470506219336878835851903152),(404,127008694296791),(405,68010121102126211715170406),(406,9335034403677772824780),(408,112709740839044),(410,113809252466820),(412,7342335626572550955109),(413,120406322233476),(414,14429659284),(415,125359158239381),(417,9445872508950931742894),(418,1080990366486569012),(420,125906229338245),(422,9445872500154771898583),(423,1044953874564694152),(429,77380661434362020106969276),(430,10738671764),(436,2150170653798176453410861072367660),(437,14228553845),(438,68726725247036),(440,38387453479846891496267846),(441,572024230469492830),(444,1085486271412338841),(445,76775054659769705311027358),(448,38552277361872608387087029389998825608),(450,15369470133),(452,8275502924778873331428477901209631),(453,42041906573270440252408935167459459104),(455,105015844151468),(459,8892344073304956895284),(460,37388858054694326246545332785098793012),(461,123709554892945),(466,76473561074627897156280516),(476,42706581410973440555094016348681306144),(477,11946786975),(483,1139534415213011077),(485,4685981958110806810655),(488,9335137996365679403184),(489,122060220833945),(490,1148557008301646014),(492,815235655193903188),(494,990910679573102740),(495,990910679572979859),(497,1013428673951506580),(498,810732054760554512),(500,5192928283521619269478271419842612),(501,968391028141875336),(503,51682885550102),(505,4685981958661636603991),(506,1153060608667254972),(524,69827377872990),(526,6678405983748827086872),(527,8302012213254752632884),(528,522469789684899860),(529,130300517253180),(535,117654724190272),(536,604169449632333145829630550077),(541,436899197472735261),(550,77077913376038260135559344),(551,8744499848655498158178),(554,69827377856604),(566,1139543211976663193),(568,548888),(569,127558852313241),(572,77078356138428975835414709),(576,139103254085719),(578,436899197338517535),(582,77682376285837324291580037),(585,1013431976714248337),(586,15033630816),(589,10201071669),(591,2150173131189928875084353894891550),(592,1139543212245655728),(593,563017030878896181),(602,127555161342105),(605,9408843898519966613556),(609,139102583685172),(610,9445872508951536042203),(620,436900846605934609),(626,77681785940487368946647176),(632,64987105419145414041182260),(634,14227767349),(636,15436906723),(638,54407417838835190180053057),(640,534854477731978009061391564837),(642,6641516997551970091060),(644,1148557009174143191),(645,436895898602283028),(648,1062977070777794724),(650,7896021699202881994838),(651,2089132),(654,563003285440069692),(659,563000536660934676),(660,80273342496793),(661,32040223973969267557703684),(662,77380587606848379209236637),(664,563013732344275035),(665,1135030266232430748),(671,4612100396326376939545),(674,130300651741276),(681,309522188201359284755134529580),(682,562996686692261908),(684,1013428126947205273),(685,118207298977924),(686,945843343459516563),(687,1148536116573946015),(688,572025878461554719),(692,999917324575228036),(693,68727664771132),(695,5940558740996196384832),(697,77380587633871627314897093),(698,33853944789819434383802372),(699,13429788193594314162220),(700,972895726811005060),(702,9335151509363719110844),(705,8117540287063797563573),(709,563012082607030355),(710,1135039063399366828),(711,119861197504711),(712,6641264766282197532697),(713,633901471333153050184327233708),(723,1482887),(724,1859774),(726,534855083744382798320341147746),(730,633902377916765230322947842246),(731,810746348211044404),(732,1144040764491153513),(733,1035953270701236276),(734,1080995317645164718),(735,65289927250924223333195877),(736,1144045712428351662),(739,4612122915425703157785),(743,9445818460808205148336),(744,1035953273654026336),(745,1433759),(746,122060220711065),(747,1044962116941955204),(748,35667407328750516205969490),(752,436899746758778897),(761,69826371108926),(763,140200283308198),(766,572022030170824763),(770,124806717800596),(773,9335047913926496256052),(788,468429892288651341),(790,562996688168853533),(808,571996608583544968053508464702),(809,12080840756),(814,1148555905836744852),(816,8265100695865148883040),(817,722992045628808589561739771908),(819,9372026958370261155984),(825,77380661420846272550281435),(831,16040476847),(838,76473561164703735578198173),(842,1892499),(857,8892375597402702790792),(859,563017029335293981),(860,684627416702812225),(862,12080840768),(863,945855437886095507),(864,14295670917),(868,9482765963555997745204),(872,3252517),(873,132506252247193),(874,3350821),(875,3252519),(879,801724306354634776),(880,14352044320389790793794),(882,14905541226988472623148),(883,14499618272979467206722),(884,14794766178158820032578),(885,37783101295547713162223652),(888,9445746397716005167311),(889,9445746397716005167309),(890,1148522920487919764),(891,19276077838658044248479710739547332669),(892,14295670937),(895,14942340130748496445506),(896,3318097),(897,14610298737421724516418),(898,572004985794191385),(900,1026900988382969956),(901,152464114477142015958780054190553332850734),(902,9003042553245503996057),(903,954843394345042004),(904,1031441426750316692),(907,80273342496832),(908,1134987379439861884),(912,1143994578694602878),(914,981897982156111924),(915,1080944183911415920),(916,963850593599782998),(917,1035908187637710950),(918,684627416702812184),(921,5756073283106241740816),(924,657604719426961424),(929,15100747924),(930,68725584339004),(931,125908377272473),(934,562997787881611289),(937,125908847091925),(938,1008886589873487968),(959,4612235521360380043309),(965,1099010815599329453),(966,711649014467035166),(973,16912449561),(977,14295441556),(978,1044931882184147077),(979,810728206269186100),(980,572025878662840349),(1009,15369412756),(1010,1085493419378909320),(1012,1085493419378417797),(1014,563017031214735420),(1017,77078319244940828349309135),(1020,1148541615004549255),(1022,981901280825409620),(1024,125908376821907),(1041,132506520682669),(1054,1139531666433941652),(1059,810745797917704222),(1074,572025880072405054),(1075,121502545084448),(1084,8302039248048467902494),(1086,4612208489316315996180),(1087,572025879938170940),(1088,15101255887),(1089,972894631594729605),(1090,139100905914525),(1091,1013428674085724296),(1092,4353927054535982620742),(1093,977380085454241844),(1094,8117540287063797440665),(1095,51682885673030),(1097,16174760113),(1099,119307280056404),(1100,1148536666665402527),(1101,65288635654557348558962718),(1103,7969682565358747648030),(1104,17114120351),(1105,17114218655),(1106,15637184576),(1107,119307279958080),(1108,1099008066820260036),(1109,801728155047936024),(1112,572025880072536158),(1113,1013428127752511641),(1115,118210855846020),(1117,9003024536647971258573),(1118,119307280056384),(1122,122060287959175),(1123,1148536666664984711),(1127,572025879736934462),(1128,689132662241525788),(1129,990910679573176468),(1133,1139531116677685405),(1136,139104663273524),(1141,262470492037476332793191841836),(1143,1458311),(1144,123705796796551),(1147,1556615),(1151,7969709598505209856136),(1153,134153036538004),(1154,105015844151461),(1155,9445872508949925167261),(1156,1080989265095893016),(1159,1556655),(1160,17114325164),(1162,4280113056093489889316),(1163,725165861937872960),(1165,8302007697010741903496),(1167,572022030372397118),(1168,1728678),(1169,9335052421375286984858),(1170,77380587521269540660576461),(1171,77380661308242536426627225),(1172,572019281996005438),(1173,1044961022799683748),(1174,1144045712428294318),(1175,9408920469056930316424),(1176,1153060608667254963),(1179,9445818463007429755053),(1180,9445872508951737270445),(1181,12080840769),(1182,130857387729111),(1183,972894631258988692),(1184,972865490711117969),(1185,972865490979594373),(1188,959376134184804486),(1190,139100905971886),(1194,309520072839564499570345345060),(1196,968373436022988947),(1198,851216067862069280),(1201,103915996954781),(1202,959366238379032733),(1203,139654352773268),(1204,139100368904339),(1205,10200981528),(1206,139100368904325),(1207,572010484829167686),(1209,9335151503865624019122),(1211,436895898602479645),(1212,9445818464106941382829),(1213,633901471333153050184327495884),(1214,140204578291884),(1216,810733705034899477),(1221,134153036538020),(1224,123709554942105),(1225,851279847052804124),(1226,563013731270418492),(1227,563000536661000252),(1229,1098977826827509908),(1230,7969952822025031950489),(1232,85768416796697),(1233,127555161235591),(1234,436900846605959197),(1238,563017031214735452),(1240,1126034062429560979),(1242,117108659953811),(1245,8892267480221696008334),(1247,436900847075713053),(1250,702630265642000437),(1251,76171329507116654844412052),(1252,8302025743298779676831),(1253,9224471039423098011795),(1254,572025877991792671),(1255,113260906135695),(1257,563012082607079492),(1258,1153061708514443436),(1259,139650795937950),(1263,118761685827731),(1264,4353927054535982620710),(1265,4686036008453026578461),(1267,13356122247),(1269,563003286043746333),(1270,314470321470415540720478142508),(1271,1004372544080191591),(1272,972869339471618183),(1273,125906229338259),(1274,38387748713329811161399358),(1276,17114218668),(1279,118757994471557),(1280,127005539819679),(1281,69827377725500),(1282,121504558719036),(1283,69827377741886),(1284,123709958054101),(1285,562997787881611284),(1287,8855473099851636269140),(1288,1482918),(1291,51682885672982),(1293,572025879736934494),(1296,15503605895),(1298,1556667),(1300,139105066721452),(1301,11946500231),(1302,1148541614534877394),(1303,1359935),(1304,516135),(1305,1085486271412355208),(1308,17114243244),(1309,56631627399206),(1310,17114243231),(1311,140203907670152),(1312,1245237),(1314,8855473082259450224692),(1315,572025879535558743),(1316,139100368830597),(1318,810733703222796349),(1319,14161166468),(1320,138553766846531),(1321,77380144799411771899838671),(1322,9408924968811891458255),(1323,15302295669),(1329,1098981675319574661),(1331,508960089911697440),(1333,56826191711672146827321412),(1335,968373436358566035),(1336,12819202207),(1337,725165861937610782),(1339,522470889196527684),(1341,572010485097603104),(1344,7969930302377627287687),(1346,119860593524800),(1350,60480052568102),(1352,563003285440167968),(1353,572025879736918076),(1354,495453140528439366),(1355,68727262240860),(1356,572022031244599355),(1357,972895730905170079),(1358,563013731270271035),(1359,563013731270221853),(1363,549710667369599468961901895718),(1364,1148557009375576286),(1365,1153061709319749791),(1366,1013398437112578076),(1368,1148557009375445182),(1371,563007134804648013),(1373,35667149065323536439697440),(1375,4280131071041889673284),(1376,69826908086366),(1377,69825297129531),(1381,134702322122836),(1385,8892375587506359509128),(1386,4686022498754461556768),(1387,108312969494662),(1390,1031448024491663570),(1392,118761685827679),(1393,122060287959219),(1396,1153061707239014572),(1397,68725181653069),(1398,563003286044188704),(1402,981902380337037398),(1403,4219251282054889266484086431613062),(1404,1148548762098712766),(1405,118761685926023),(1406,522468140417458244),(1407,8892371093803612373128),(1410,563003286043754525),(1413,1130537659036631188),(1417,118211795656837),(1418,8560262142083711697029),(1420,70126110225840184721735812),(1422,70126110225840185393381574),(1424,77380661420845722727334094),(1426,139100368904345),(1431,562996688168656921),(1433,12752142511),(1434,1148538315999994054),(1436,1148550411634622662),(1437,454914145603756037),(1442,436900846606229533),(1444,4686036006804967432240),(1445,972877036053012613),(1446,123705796796564),(1453,118761685827750),(1454,950343643813716100),(1456,4685981958111477899295),(1457,1004356048922083357),(1461,1892533),(1466,436896997979717663),(1468,572025878461734974),(1469,118761685950662),(1470,436900847075713049),(1471,436900846605934617),(1474,1382804111938552931379938955723127713404846146),(1475,77380587633871626241040558),(1477,123707206115481),(1478,1031423832416821381),(1479,4280153591239049781284),(1480,9445818456959444770976),(1482,9003002018649834406021),(1484,70126110225840184721842312),(1485,4685909891720541642781),(1488,8302025742199402438809),(1489,9445818456959444811991),(1492,9445881521099398504670),(1493,15100805273),(1494,9445881516150522241214),(1496,14496768148),(1497,1031443076219551892),(1499,711647912471830561),(1500,118761685827716),(1503,118761685926095),(1504,87971199090833),(1505,87421443276945),(1506,9002984002601856114836),(1508,77380661308242536426627217),(1509,139102651064525),(1511,8560329700475564785799),(1514,77380144857966262831538351),(1515,1085493418707820751),(1521,1044953874766020761),(1522,122060489294039),(1523,1892530),(1527,65289927291495658212761735),(1530,120411020517471),(1531,959366238378950809),(1532,118757524570133),(1533,981897982155882520),(1534,1360019),(1535,8892375602351109079176),(1538,118757994471559),(1540,123709689569415),(1541,13503584177088541343783),(1545,572004986935042073),(1548,1013431976379072665),(1551,563003286044024861),(1552,1148541614467629209),(1558,572010485164728352),(1562,127008023134361),(1563,14430134404),(1567,9224471041622993944754),(1571,9445818456959444811989),(1573,17046683701),(1574,127554355929223),(1576,1144031963700273247),(1577,113812809334916),(1583,53332622811168),(1586,1148555359906676908),(1587,16980598956),(1590,3910970977696532979718),(1591,572017632325853246),(1592,1008926177124515936),(1593,9445872508952140120269),(1596,122060287959187),(1601,38387896309805347112812623),(1606,132506252263577),(1607,4612122919273994133535),(1608,120960574496901),(1609,8117540287063663362181),(1614,37783433390990833404936269),(1616,14429716633),(1622,563017029469773901),(1624,896324638145159302),(1625,65289336770480575704268934),(1628,1139543212245418148),(1630,122060287959206),(1631,7010294233245779025990),(1632,15100797081),(1636,4280113054993776877613),(1638,1157564208629153856),(1639,1044934630493593733),(1640,8560257638483614703761),(1642,716158662683549841),(1643,563013732344225877),(1651,563003285574426644),(1656,563009332753956893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7c2d58c7307d1 0x130c04585350caa 0x195c0a880fc876f 0xeb401787350786) (w 0x2c643dd8387024a 0x103c646805d0642 0x8dc3db808b0a6a 0xedc3e484c305fe)) (q (w 0x1c92017c6530b76 0x17b40928393098a 0xbc2bd85350b9e 0xee21dbc4c30116) (w 0xeb4392873502aa 0x1ec41c3839f0726 0xbc04584a10f76 0xedc26182370f6e))) (q (q (w 0xfa625a893a8773 0x4d42018103116d 0x5a081c3c30972 0x40c3c340178922) (w 0x84410782af002e 0x1eec19b81f70b82 0x1a7c3e487b10942 0xee42f38595076e)) (q (w 0x130c045802f0af6 0x30dc20141038a6a 0x130c045857b055e 0x163c3928383005e) (w 0x15ec1dc85e70206 0x14d4261808b005e 0x13dc33f85c08207 0x40c19782710c26)))) (q (q (q (w 0xedc34f83b90bce 0xbc2bd862f0a6a 0x1c92081c4c30116 0xaba0fbc4b9097e) (w 0x130c045802f0af6 0x1b24205834c8423 0x1c92138c4c30f76 0x9c409484691102)) (q (w 0x196411b80a30f76 0x130c045802f1126 0x6ac126402f8206 0x1acc39240a3844e) (w 0x2ac0b641298b1e 0x23bc650833d0f4e 0x132c11983bb1276 0x8841118893005e))) (q (q (w 0x22c3d881030422 0x9640b6402f8986 0xcf409487a70156 0xeec05188ef1942) (w 0x884207854b0466 0x22e02e88930446 0x22a051c1170d19 0x22e2bd84c3055e)) (q (w 0x130c3a98bd70c15 0x1ec4045893a8207 0xc4446d858e8117 0x1d3c3b683ad19a2) (w 0x54c0a687350f0e 0x152c2618155028a 0x45e04584a10f76 0x28c63c8b630ed9))))) (q (q (q (q (w 0x328419e87a7030a 0x268c15781bf0332 0x24ec1f4840f00ba 0x152c2bd862f0986) (w 0x12843dd81030f6e 0x14aa045c1170116 0x22c3d840a38036 0x165449e8a448117)) (q (w 0x45e2488b7c8207 0x8461e680a3079d 0x17cc2fc82990b59 0x18f401784c306e6) (w 0x130c3058752855f 0x17fc26682108623 0x1a1c533822b03ae 0x29ec11585f915aa))) (q (q (w 0x846207893a83af 0x902115c7b10986 0x614308851105ba 0x153c28b858901b2) (w 0x1f2406cc22b0986 0x40e04584c30206 0x17fc1fd82ef0a3d 0xabc3df43838762)) (q (w 0x76439a8cd10a82 0x22c3e284c315c2 0x1f24081822b0f62 0x133c1b942af81b2) (w 0x75c15d85cb0bf2 0x1edc1b589f50a3e 0xbe417f83110f7e 0xf9c3e087b305de)))) (q (q (q (w 0x1ec427d802f0986 0x18ec081808b0f8a 0x75e32f80d90f92 0xe843928657032d) (w 0xe1c0928735072a 0x130c57082af03b2 0x8ac3e2862f005e 0x1ec404586ab0206)) (q (w 0x24ec3dd81d701b2 0x5cc20041978f62 0x17e43c384af0b5a 0x17cc34382990542) (w 0x654571825083af 0x7664fa85250532 0xabe17782ff0f7e 0x11fc1578c191275))) (q (q (w 0x1f2431d819703ae 0x1ec4115810301b2 0xbc261808b0f8a 0x1ef427884c28117) (w 0x16fc3df40d98116 0x1ef449d840f012e 0x130c34085c30116 0xeac5e4409781b2)) (q (w 0x59a06cc40b0d42 0x1eec3b687350d42 0x130c0a281390282 0x1e1c06c87348207) (w 0x54c09e814f0f76 0x2f2c12040d98986 0x4f626183bd080e 0x53e3b689810a15)))))) (q (q (q (q (q (w 0x15ca0b3ca950f7d 0x181c1fc831b06ae 0xffc19c87be832f 0x1ef40178c3504ce) (w 0x75e261840f0116 0x2d72115c1250551 0x8ac0cb426780a6 0x195404584c30d22)) (q (w 0xbfc0b342a98c0e 0x99c154840105de 0x75c1e283c30e4a 0x1ef401785950362) (w 0x130c20785c30116 0xe2a0b3c0970f92 0x6c61c6821912ba 0x32cc3b68bf90a15))) (q (q (w 0xc0413381b10e6a 0x181c1d883c50532 0xbc1fe869d0802 0x1edc261840f0caa) (w 0x59c04b87c9027a 0x92a0b3c1590e9e 0x19540cb81b18d26 0x25c3e484bb081e)) (q (w 0xf1413381670c2a 0x65e0ac874f0986 0x18540cb81b10455 0x19542e1808b0c0e) (w 0x65e04b87c902ce 0x1db439a83e51965 0xc0426a89a5071a 0x59c23f819707fe)))) (q (q (q (w 0x25c3e4813d0f6e 0x130c0ac874f081e 0x97c10781de82cf 0xf543508881145a) (w 0x103c0b387bb0a12 0x195426181590e9e 0xb920b3c0970f92 0x99407587bb016e)) (q (w 0xbe417f82670112 0x22644638401078a 0x103c08187870982 0x59c09b80d90e9e) (w 0x170c26180970f92 0x7dc20040978f62 0xb7c031835e81b3 0x332451782bc80c7))) (q (q (w 0x10dc56182f70e16 0x130426984d50f92 0x6540fe806f08fe 0x5544448abb0a46) (w 0x1f043d989c90f76 0xbe41778a57005e 0xbfc3df84f30c7a 0xd0439a808b0f7a)) (q (w 0x3e43d88bcb0f6e 0x160423a80630f4e 0x163c04b87c5073e 0x18e261830111b6) (w 0x1ec403181571275 0xa42468c7280c7 0x31e45278be50252 0x2142a8805d067a))))) (q (q (q (q (w 0x1f14261893b081e 0x97c2734029812e 0x1eec36483a90816 0x1be04b87c50986) (w 0xa62ca847f0051 0xf6c2c78cb11245 0x1edc47083bd1796 0x1ec207cc4c30602)) (q (w 0x1ef401788890052 0x1efc31e82ef0116 0x20f2014c4c305fe 0x1edc21a840701f2) (w 0x1bc0a589a509a6 0x1eda07cc4c305f2 0x12bc5e587bb09b2 0x1db401480f903ee))) (q (q (w 0xa639a84c300c6 0x26943db830b035d 0x13cc27c865f0eda 0x18e20d87bd0f7e) (w 0x1403480f7024d 0x42c291817103e2 0x1c0c36686d700c6 0xa8c62f85a30dd2)) (q (w 0x106c21388891576 0x1ecc2658143098e 0xbe4177802f0f82 0xbfc3df84f30c7a) (w 0x1e1c39a808b0f7a 0x130c1fb847f0052 0x11b415640058d02 0x24ec12585511272)))) (q (q (q (w 0x16041fa89310f62 0x9c41d4825f0b1e 0x1f1400287bb0d92 0x1626182f9012e) (w 0x26943b6816f120d 0x4f43dd87b70286 0x1f2434f84ad0976 0x1f14261847f000a)) (q (w 0xa43c38735012e 0x27b438580a8800b 0xa8c62f84d5123e 0x2aa43e484910542) (w 0x2aec291859503fa 0xbc3e087b31112 0xbbc04b87c514ae 0xbfc3df84f30c7a))) (q (q (w 0x1bc0a1808b0f7a 0x1e1c26182f9000a 0x163d887350052 0x16c2f3844f0371) (w 0x16540ca85510446 0x295c01788890a46 0x1efc279863d05de 0x22c3de84c305fe)) (q (w 0x25c3e28005075a 0x1ec4646893a800b 0x1eec04b87c5000a 0x18e2a883188053) (w 0x1459a872506aa 0x49404b87c50986 0x2a3401a82c480d3 0x53c59d8abb1112))))))) (q (q (q (q (q (q (w 0x103c3a788670c52 0x10d430587b700d2 0x1654014802f0f82 0x13cc31e84c31552) (w 0x1a7c32a8ba90f7e 0x22c3de80970f8a 0x7d42078652806b 0x1db409d8035170e)) (q (w 0x2ac41078029000a 0x1a7c32a84c31552 0xd63e480970f8a 0x14b41fa81010049) (w 0x2214483872508c2 0xd45558786804b 0x2ac4554820f004a 0x25c3e287c90d3e))) (q (q (w 0x10d4018876c804b 0x31cc10284d3134a 0x16041cf869f0bda 0x2f2c3db80970f8a) (w 0x5142a880290986 0x130425d87870f62 0x130c3e4802508fe 0x9601480970f8a)) (q (w 0x1d3c018c40f15c1 0x2d14018893a806b 0x24ec2078be28063 0x1f14261839f0aa2) (w 0x2c72034c005012e 0x1f1426185510422 0x22c1e48005012e 0x1edc2038bb880df)))) (q (q (q (w 0xd2054c4c3000a 0x110c31484d10b22 0x1be03780a8806b 0x143de80350985) (w 0xd6045802f0052 0x1efc16884f303b5 0x2bfc18d82a1002e 0x2b8402987871586)) (q (w 0xd449d840f01b2 0x1ef426187c10f66 0x106c00280970f8a 0x22c52b802f0052) (w 0x101c5ca40358cbe 0xd43db88e100a7 0xd626183c300de 0x1edc47080530151))) (q (q (w 0x54407e84c30786 0xd41c383ad0e6a 0xa400280970f8a 0xd632b84c30786) (w 0x11843db80310ed9 0xa400284c30c16 0x1c9401a80690e4a 0x963d8802500d2)) (q (w 0x5643a7840f177d 0x2afa018c0250986 0x12f45544035970a 0x29dc01a40538b62) (w 0x103c133831b05a2 0x1efc27981b30ca6 0xf141de811d0f6e 0xe4c01883b10c22))))) (q (q (q (q (w 0x14014802506c2 0x1ef452b80970f8a 0x130c3d9802f0116 0x29420c40058cbe) (w 0x281c501825b0cca 0x49427540258c92 0x101c57d402989de 0x154c4d6402f877a)) (q (w 0x14041ee8cc9086a 0xbc2ad403185a2 0x2e3a017c0bf015e 0x1f1c2b38abf0062) (w 0x16640178bc50c62 0xd0411b87c10f66 0x13cc20483bd0482 0x71454e87b0805f))) (q (q (w 0x10e4334866503ba 0xbd438f86e70c96 0x4dc55d87c10f66 0xc631e834101d6) (w 0x1f1c01889eb11a1 0x28ec0fe802f000a 0x17431e84f31112 0x1a0444d8241046e)) (q (w 0x28b43dd83c907ce 0xffc17783fd08fe 0xffc0b983bd0812 0x26fa017c3bd0812) (w 0xf841ed88d1086a 0xbc3de863505ce 0xf241f386811136 0x11fc51687bb177e)))) (q (q (q (w 0xef420483fd096e 0x1f1c17383a4805f 0xbc30c861b14ae 0xff41208bbf096e) (w 0x246a017c409077a 0x11fc2b040318176 0x234447f40358f92 0x9fc3d440698eda)) (q (w 0xf2401a878700d2 0x143e387b100ba 0xbc3e483d30812 0x1e1c1508864806b) (w 0xd43dd88b300df 0x11fc00287c70f62 0x1f2431d83bd07a6 0x143e3402f805e))) (q (q (w 0x22e2318724806b 0x9204bc02f0ca5 0x186c2698153028e 0x23ac13e82a6804b) (w 0x1a2c45881ff0bfa 0x29637f86ef0c92 0x742012c44b0049 0x9ca054c9291462)) (q (w 0x16a428640d98c36 0x3de32d8b2081d7 0x19a045c4570115 0x19e03e807f02c6) (w 0x11f203fc5370b91 0xcdc3f98a550fca 0xea41908309065e 0x3f61b1822e81f3)))))) (q (q (q (q (q (w 0x40613181e3071d 0x343a14103836a 0x1161d08044801b 0x3ec128803b0259) (w 0x188c298403b8466 0xfb42ff81f081f7 0x7bc4c5410b87de 0x18dc27b818f0a1e)) (q (w 0x98c481411d8a82 0x23e31b808f048e 0x23c30b826b048d 0x23e31b822d09ee) (w 0x23c0d3811d03a5 0x279c297408f9422 0x175c11684f70352 0x23e27b8191011e))) (q (q (w 0x25ca044c0890e4d 0x150c047411d8786 0x266c4fc8966811f 0x9fc2934125845a) (w 0x114429f412788a2 0x2c406180888253 0x1cfc0a08792825b 0x18d4173850c8277)) (q (w 0xed421e81f8827b 0x18d42a680ea8283 0x8cc48240eb85c2 0x2f9c1278147837a) (w 0x52e2a4847300ba 0x3920a7c0b50395 0xe7c1914151882a 0x52a0b3c2db02a7)))) (q (q (q (w 0x302c444414b8342 0x25f20b7c63d1476 0x5c62268ba90406 0x4420b9c4af1411) (w 0x3040a74111894e 0x65e23186f2829f 0x10a0d3c6350e19 0x104445d40438a9e)) (q (w 0x6be2a585ce8353 0x335a018c4130061 0x191413041b18c4a 0x71625e85b48367) (w 0x4220e5c54b08f1 0x191407e40438086 0x42632089f481fb 0xe0a0e8c47f0ad1))) (q (q (w 0x14f404a41d78bea 0x68e2a681a2812b 0xc82052cac10149 0xddc0edc05d082e) (w 0x77e000853506fa 0x1da40f1c9cd0e95 0x12c4259825703be 0x77c0ed876683bf)) (q (w 0x14d4001837d06ee 0x1f1a0edc2570002 0x145a0efc003139a 0x7d614681f1830a) (w 0x1c941ce82dd0645 0x77c3e484a7051a 0x105c02e85350f0e 0x412981db1982))))) (q (q (q (q (w 0xd2407c808883f3 0x105c02e89f3011e 0xc220fec5a71716 0x80e02e8b190296) (w 0x80c005839d1629 0x17425385a703fa 0x25ec04c41fd882e 0x68426f84dd0b82)) (q (w 0x14d46678b4b0332 0x13741914203882e 0x14d410182ed1756 0xcea101c41700ba) (w 0x27cc1a48189189a 0x7f426483330406 0x76c29a8cc103f2 0xf9c1e480010006))) (q (q (w 0xc2451f890883f3 0xd3c19189e705ba 0x79c09841fd8a6a 0x79e18782dd1212) (w 0x79c18c80cf0611 0xe740fe804b00aa 0x95c29a84a717f6 0x1da20f3c93b045a)) (q (w 0x41f381e7139a 0xc0fc876703b6 0x12c08d41e784ae 0x1d9a08dc41d12c6) (w 0x34a0fec003139a 0x80e0478189044e 0x4c42268221042d 0x129c5fd82031212)))) (q (q (q (w 0x79c26d81fd0ed2 0x76c12b80010a6a 0x4c20f3c1f91276 0x2fec10181fd96d6) (w 0x40f3874b0952 0x7e449d81db04ae 0x1e5c29c879483b7 0x212c29c884083cf)) (q (w 0x16e42d380f883f3 0x2e2c0f381f9139a 0x14d40a585bb0132 0x330420b805d04a6) (w 0x80e1f380010006 0x27cc0c48c4d0595 0x68c3e442058692 0x2220d1c05d068a))) (q (q (w 0x6241028c4d191a 0x11ca102c34913e6 0x77c3e481a303ea 0x330410182050f0e) (w 0x68e00082530a6a 0x2ba40efc57f126d 0x46c3a441f58d46 0xea40fa876913c6)) (q (w 0x23c1c280d304de 0x8b412b85350fc6 0x24ec3b381fd1276 0xc12b81db0346) (w 0x1d4408dc0010c3e 0x264c10e82908347 0x23c1c280df0e9a 0x429a80030fbe)))))))) (q (q (q (q (q (q (q (w 0x68c016811b0312 0x46c35e811b0002 0x27c1818ad6805b 0x11cc34a85c3014e) (w 0x68e29a80e100ee 0x3424e80f90fc1 0x227c0788165111e 0x22f404f830f05de)) (q (w 0x52c06f85c3014e 0xc1e483e70996 0x46c01680010a6a 0x14d410281a2801b) (w 0xb408d8001001a 0xb629d884a801b 0x27e3cb853b0f39 0x28a016c02d10b5))) (q (q (w 0x28e1e683cf152e 0x1d140d886f715f9 0x187c1d98327087a 0x1a8c32d8672814f) (w 0x46e2ec88b081f3 0x2bf2051ccad0145 0x10f40d880a709fe 0x222053c61f0002)) (q (w 0x1a8c49341a38016 0x7d6001880c83b7 0x196032858506bd 0x7240e685bd18c9) (w 0x1f3c00687d08393 0x116030804483fb 0x207c0018019101d 0x81612987d68407)))) (q (q (q (w 0x83e1b383650831 0x243c108c78b03a5 0x8cc10842178b52 0x8cc10b42118c26) (w 0x50c5ba42178496 0x12245764143871a 0xc641aa8b1c8457 0x8de23380c4845f)) (q (w 0x96e1df845715b9 0x20d212fc0550f49 0x5d642f800d02ea 0xb5447b80dd06b9) (w 0x31bc3cf829902ae 0x2e6c28d8783002e 0x4006883512de 0x5d4425879b0ece))) (q (q (w 0x1c6200bc7df10be 0x3762d380bd015a 0x31344d181e10a2d 0x43401641758e32) (w 0x7e2016c53508e6 0x60c0c281750d2a 0x428b8535005a 0x5e00b879b0ece)) (q (w 0xb61df84571741 0x8b405e80ad05a5 0x209c06e833c821b 0x37637c8817002e) (w 0x30120bac6031615 0xf1451641f9881e 0x23440774261881a 0x17400287c70896))))) (q (q (q (q (w 0x228c0a885b684cb 0x43c3c382b311ee 0x76a135c7b704ca 0x9ac3d841db8752) (w 0x1eec3db802f0f72 0x1ef20edc88b03b6 0x332406c426b9476 0xe342f042718ae2)) (q (w 0x9ae3c5826a84e7 0x343db82db0da5 0x129c25887b90e4a 0x25e40b8427d895a) (w 0x16ac07c869b072e 0x1743f240f98d46 0xb3412041718f6e 0x1ee416e830104c2))) (q (q (w 0x105c0068379191a 0xa542dd87e902e2 0x1b4a07cc53501f2 0x9642bc847d05be) (w 0x141d484e7118a 0xa40b2802f04c2 0xa6351841f095a 0xdb42b387470f79)) (q (w 0xa363518c468483 0x1efc49d8c91019d 0x139c0cb8725019a 0xafc208800d0de2) (w 0xc3449740cd87ce 0x9d40cf804107b6 0x71c52787a700e2 0x1740778517015e)))) (q (q (q (w 0x24ec66084931922 0x89403f40418822 0x7543f685670c9a 0x114c22087bd0f7e) (w 0x1d1c10c814b0a2e 0x124c1c887350482 0x170c3d9893b0082 0x1c637082d68083)) (q (w 0xf7203fcc8f0f0d 0x6940e940cf85d2 0x132453882510076 0x65e1bf897a8077) (w 0x32ca0d2c0551629 0x166200830100b2 0x163c3d3839f1629 0x2f941e282670602))) (q (q (w 0x1dfa10cc3fd0802 0x182410842258c46 0xa462558c188423 0x18ec23f84af00dd) (w 0x5640a5874e80df 0x130403f87ba852b 0xa203fc47f095a 0x278a014c93b01f2)) (q (w 0x27fc0b2876d149a 0xa43e4861f149e 0xd420683fd18f2 0x1bc01a40299276) (w 0xa601484ad0f92 0x1eec0028c8f0f8d 0x154410c40298052 0x24ec207802908fe)))))) (q (q (q (q (q (w 0x1eec222810e8053 0x1ee4261800d002e 0x103c02c40298052 0x111413987351276) (w 0x5a43b683c9057e 0xa414a83450f8a 0x59420689fe80b3 0x30841fe861505a6)) (q (w 0x1eec49d840d04c2 0xf2415f807f00b2 0xd143e281690eda 0x16601a82950052) (w 0xbbc23f8c190f75 0x1efc084892916c2 0x1f2449d82a1052a 0x1f141a282bf00b2))) (q (q (w 0xa61e482950052 0xbec3e48a4503b1 0x57c2ac860d05de 0x18f420688b3095e) (w 0xa543df853b0b86 0x14ec31e8cbe80b3 0xa542e18a450f7e 0x14ec23f80a880df)) (q (w 0xafa03fc2950f7e 0x1efc1e4853b0baa 0x1ba03fc07f052a 0x1fc17781090532) (w 0x1be14a87bf0a76 0x130404180050d59 0x16403787c90566 0x1efc2e1853b057e)))) (q (q (q (w 0xa43c383c9052a 0x1be30a88a280b3 0x92c0ca826b14e1 0x185430882ef197a) (w 0x1e1c1fe84010c0e 0xafc02c87c50052 0x103c14a87bf0792 0xd203fc3c9057e)) (q (w 0xd60aa84d3088a 0x18411180570101 0x55c01a8735074e 0x7dc3dd8b450eda) (w 0xafc03f847f095e 0x1f1401487870792 0x335456b403580b2 0x2040df8381004e))) (q (q (w 0x26ec1118ca100d6 0x9e02e815d075a 0x3284125812b0431 0x211c11587b9081e) (w 0x9c39a81550422 0x1f1c66085d30f76 0xd429a85bb000a 0x1e1c14a80590f8a)) (q (w 0x13b2002c93b0052 0x1f1c233815b0732 0x9e3db80970986 0x9c5268a050199) (w 0x25c26187c70f72 0x19243df89ef0f6e 0x1a9c1a287c50f8e 0x1a043db80970986))))) (q (q (q (q (w 0xa65228a46804f 0x1eec01383cb0f0d 0x1ee43df87c50052 0x1edc04b84c30f8e) (w 0x3ac21a8544804f 0xa542dd802995ba 0xd604b84c30f8e 0x13cc1388c6d13c1)) (q (w 0x1d3c06a80290f7a 0x1efc31e87c11982 0x1f1c30d87b9052a 0xa601a80970986) (w 0x1e1a01ac43509f9 0x2a643dc89cd0052 0x9c344829f0532 0x192414a87bf0c7a))) (q (q (w 0x1edc04b84c30f8e 0xd42744029800a 0x194a01ac411060a 0x2de423f803502be) (w 0x1f1c4e687870c36 0xd604b87b90986 0x2b7417b877f0f79 0x21fc21a844108a6)) (q (w 0x1ecc3e0876d149a 0x130c3e386490c36 0x19401d4057812e 0x6a416d80450c12) (w 0x7ec10587a710f2 0x26d40ad80c5060a 0xa64342805708ce 0x168420883a9006a)))) (q (q (q (w 0x27343c380290b46 0x1f1c3dc86810f7e 0x170c3db80970986 0x9e14a8005004e) (w 0x105403489430a09 0x26d43b681570f6e 0x1d3c4e687870053 0x122460f876d04ae)) (q (w 0x25c26187c70f72 0x1eea01ac0050f6e 0x1db2013c035004e 0x852014c7b70052) (w 0xa540ed87c5068a 0x1edc01784c30f8e 0x1f243c38029000a 0xa63a78005004e))) (q (q (w 0xbc3dc8265021d 0x1d3c014888b0f6e 0xa63dd8159000a 0xa3404585510fe5) (w 0x90201dc7b702e2 0x11621a8467149a 0x1043fc82750351 0x23440578a4d0f4e)) (q (w 0x324402e87a30062 0x1f1c01480270f92 0x143db802f0986 0x1f141cc80450f8a) (w 0x1f1c01482950f7e 0x143db802f0986 0x1f2413e803a8063 0x24ec01784c3004e))))))) (q (q (q (q (q (q (w 0xc400287b70052 0x39452740279276 0x143db80270782 0x24ec00287b70826) (w 0x1f2403780268053 0xbe01487bb006a 0xfc421c80d70585 0x514245810f18be)) (q (w 0x1ef451d802f0f0e 0x67c3d380150136 0x1efc31e87c1032a 0xf0430883b1052a) (w 0xef426187c70f72 0x1eec00287b7004e 0x248401340058052 0xd1c3324005800a))) (q (q (w 0x1ec200ac44909a2 0xcdc07b4005800a 0xa66288864804f 0x2492017c447102d) (w 0x181c09240318d4a 0xee00c81f4806b 0x12020c463019d 0x8b45fb40458cba)) (q (w 0x209c00b881680af 0x18625b802680b3 0x19600c80031029 0x2f92034c34b0ae9) (w 0x118c469406b896e 0x1fe20b80c100df 0x216a040c2fd0631 0x12b44ea408380ca)))) (q (q (q (w 0x25e14080d88117 0x26e31f863d103d 0x3363bb800d0ee9 0x33e57a800d0ff9) (w 0x102c4ef82590b1d 0x1be208806e81ab 0x35e40f800d101d 0x1dd206cc0dd0ecd)) (q (w 0x206a06ec4450896 0xec40e40e58902 0x3de224829a81d7 0x3e63ba80030eed) (w 0x4262b3862312a9 0x4ae235845b0015 0x5a019c0330141 0x1e3a050c00319ce))) (q (q (w 0xc520adc0030032 0x9bc28e415d877e 0x5c62228a6b02d3 0x4ae09582130595) (w 0x7661ce83911509 0x68e008800f0345 0x9ea089c1130f9d 0x11bc0d141db801e)) (q (w 0xe740d141f588ba 0x46e320811a83ef 0x27b20fdc2e30509 0x4bc184420b84ee) (w 0x8465318004825f 0x23aa109c2f91535 0xa94091820f0282 0x134c268801503ba))))) (q (q (q (q (w 0x192422a88650ad6 0x124430f82a3088a 0xbe45f741238c76 0x31e06380048283) (w 0x1a5a018c3a30061 0x120eec5b317aa 0x8c400240b98172 0x104c05f8040842b)) (q (w 0x214c00c88108083 0x86629d83f2817f 0x120c0c1810009 0x6340024231848a) (w 0x9061238004831b 0x12121c2430009 0x8fc00240c18182 0x30e0618004847f))) (q (q (w 0x12058c0b10009 0x2d400240ad815a 0x2f605e8004816b 0x12064c0c90009) (w 0x18e400242458c66 0x99631b8004848f 0x120c3c1870009 0xa1c002422d845a)) (q (w 0x6260c4800484d7 0x64a0c7c18f0009 0x8f400241938472 0x9d61478004847b) (w 0x1213bc88d0009 0x25b4002427b9316 0xa064b1800484fb 0x12142ca3d0009)))) (q (q (q (w 0x266c0024287933a 0xa564e38004851f 0x1214dc94d0009 0x28e4002429f92ce) (w 0x81e10380048543 0x12151c6050009 0x292400242a594de 0xaa65658004854f)) (q (w 0x12156c8830009 0x2e8400242af92ca 0xaee4ac80048567 0x1215ecb8d0009) (w 0x1afc00242bf87b2 0xb1658980048587 0x1216ac7e30009 0x1b0400242d79292))) (q (q (w 0xb9e1a4800485cb 0x12174ca290009 0x284400242ed964a 0xbde20e800485eb) (w 0x1217dcb6b0009 0x1bd400242fd870a 0x7ce0f980048607 0x12182c9690009)) (q (w 0x8e40ac41918322 0x72e0e5800482b3 0x12068c0d10009 0x10c400242398686) (w 0xc361ef80048617 0x12187c5830009 0xaac00243118b4e 0x49609280048557)))))) (q (q (q (q (q (w 0x120a7c14f0009 0x584002412d825a 0x23e047800482c3 0x12016c02d0009) (w 0x434002417582ea 0x15e02b8004821b 0x1206cc0d90009 0xd400243158a2a)) (q (w 0x1fe03f8004806b 0x149a002c1710009 0x108424f417184de 0xcde2ff8520864f) (w 0x9a0fbc39103ed 0x13bc5c881f70652 0xa8c2894027895a 0xce620983e28547))) (q (q (w 0xcc219ec4ad0519 0x2bda059c0c50166 0x16340b5821b038e 0x12b419e84e90392) (w 0xd7c2b280970fc2 0x324c00e802305fe 0xbac0b987530082 0x6a4301830f073a)) (q (w 0x1dbc5e587df05b6 0xef457d806f0166 0x2bc24d40418816 0x1bc57d80410662) (w 0xef420582db061e 0xc3406a82530083 0x94c187406f8816 0x1041de840b05b6)))) (q (q (q (w 0x177c0e486a68083 0x13a4191816b00fa 0x1a9c275409789ce 0xea41d581c902d6) (w 0x4140e68073012e 0x1294219801d0046 0xf1c005860307ba 0x8dc6488b9505c6)) (q (w 0xbac2058afb02e6 0x15e4020806f077a 0x1bc20583bd15f6 0xcac2e181a2803b) (w 0x10400e85190652 0x35200ec3bd05d6 0x68a011c01d08c6 0x118c22b83bd05d6))) (q (q (w 0xef41754041803a 0xb2c164806280df 0xea4037800f0016 0x115c23180230082) (w 0x163a00ec40b003a 0x21fa011c45908d2 0xc00b4041886a 0x18e51281d2802f)) (q (w 0x6944ef804b0bad 0x152420581d9069e 0x12ac2528a8505fe 0x1ce01a83fc80df) (w 0x25e2c786b31509 0x2ce2a781890a21 0x65412684a30459 0x19042cb864913c2))))) (q (q (q (q (w 0x21c3e840c58ace 0x5ce05d8710820b 0x11ea0d2c0c101dd 0xdd40ed41a986a2) (w 0x153c454831f06a6 0x184420a82e10c6a 0x1d1c4008267077e 0x302454081a2838f)) (q (w 0x69c170825b08c6 0xb1c40080890092 0x68e31a8415038e 0x6a20e4c541179d) (w 0x100418d81f5084e 0x12420a83010282 0x3c403c81bc8283 0x14cc1a8803f075e))) (q (q (w 0x153c0218747063e 0x2240d181410092 0x18d420a82c71002 0xb840e38173034e) (w 0xc6402482ca8087 0x94c3e840798646 0x30b4129889e8283 0x83409b81e90282)) (q (w 0x4be0908135025e 0x208c097816d01e1 0x10d40b982870792 0x10b421383ad0752) (w 0x1e41c98351001e 0x69c4008635058e 0xc7c180803d038e 0x1240e480430a96)))) (q (q (q (w 0xc7a01ec2e1082a 0x152c01e82cb00ba 0x10540e382c70086 0xf617086351002) (w 0x11ec0ce857b0279 0x95401e896a8087 0x3c1c980808093 0x1e40c8833480f3)) (q (w 0x2ecc0ae861103b6 0x152c31a80c7127e 0x20617080490556 0xc6418783a90085) (w 0xb2c1988335059a 0xb8402482ab0a96 0xe7c0cd40438102 0x1844156407980f2))) (q (q (w 0x1e402140818322 0x152c024808105c2 0x2cc2ee81bc8087 0xcec0cd8039007e) (w 0x12402182ab0102 0xc7a01cc2e10a96 0x10c19d80390096 0x152c02482ab0102)) (q (w 0x55426a403985c2 0x1d6439787510912 0xe1c203803d04aa 0xfe0c48039075a) (w 0x208c31a8911042d 0xf2401f81e905c2 0xb8418b854b0382 0x1e6c3b3403f8072))))))))) (q (q (q (q (q (q (q (q (w 0xf041df81da8087 0xfc01e849480f3 0x125201fc0390822 0x20601e80390822) (w 0xde18e803704a1 0x2ce2bf818f0a21 0xb52097c4230a21 0x4d601c804907ae)) (q (w 0x1f8201bc26d006d 0xa614c8a710052 0x10a09ec04905a9 0x8f42be4043807a) (w 0x18d42bd8cb90a1a 0x12409a854b05c2 0x1240c44135827a 0x219460f878482bb))) (q (q (w 0x24445388c510052 0x24ac16780370532 0x32409a804302ba 0x26c09e80c7016a) (w 0x124059808f045a 0x152c170803f0102 0x2eb2014c039080e 0x7dc27340378d46)) (q (w 0xfe20683fc8073 0x75a021c3c50805 0x1262cb85fb13de 0x5c31283b30145) (w 0x163c2d881c48103 0x1a8408880388137 0xaca01cc40b095a 0x2ec2051c0c1006a)))) (q (q (q (w 0xc5c4ef40b38182 0xbbc2ca80870bce 0x4c451d89e10002 0x67c0d0872d0ebe) (w 0x97c0db81bf032a 0x1d7412981810442 0xba44e541118aa2 0x84427c81810e5a)) (q (w 0x91414d82fd04f6 0x81c11688ef17ce 0x24c2938766826b 0xbdc3ab827f08a2) (w 0x8b44778125029e 0x1d4412981350ece 0x24c09382f6827b 0x4420aec253024f))) (q (q (w 0x74c0c0823f03de 0x1d5c0ae82c304d2 0xf1409e824704ca 0x23bc5f3875f0c7a) (w 0x1d9c103822d0496 0x4463a88253026a 0x98c080811503a5 0x454093823e822b)) (q (w 0x1cb41728757030e 0x81c09a87670222 0x94c11688ef0496 0x21f43ad41118ea2) (w 0x45630f8017001a 0x67c0db8101049d 0x24c08a8757029e 0xbf416a81890a9a))))) (q (q (q (q (w 0x15440db411584a6 0x8f40cf824f0202 0x4c40008757029e 0x94c1168be7022a) (w 0x4943a881110eb2 0x4c40008757048e 0x1d641168be7022a 0x49e3a882530222)) (q (w 0x1da41278a7103c5 0x6040a789f9033e 0x1d9c093827b0486 0x43ab8019048e) (w 0x4443ac81150262 0x1d44129822d17ce 0x6645fe86de8223 0x94c172822d0536))) (q (q (w 0x155409a8766822b 0x9bc0698001010e 0x44411682fd17ce 0x94c17b80930eae) (w 0x9fc67841278ea2 0x4d43b381318ace 0x1d744848001010e 0x1d4412982f7024e)) (q (w 0x49e3ab81110eca 0x23e069808f1211 0x1d22081c1030491 0x40c0cc82810262) (w 0xa9c11f876700aa 0xb543ae822d030e 0x18406a86ac8207 0x22ac18181070666)))) (q (q (q (w 0x1d9c13480c50ed2 0x4d412583c50586 0xbec3af81030e5a 0x23bc09382d50eba) (w 0x8b43ab8001010e 0x94c088808f0eca 0x4243b340618ea2 0x1d74137811502ee)) (q (w 0x8b416a82430462 0x91c088808f0eca 0x23e3a8825300c2 0x1840478311029d) (w 0xdc2030c75104a6 0x23e10785a10932 0xbe06e802f0f05 0x31605682150461))) (q (q (w 0x356405848b0f1d 0x206ec247053d 0x8b451041038a76 0x45605d8338820f) (w 0x49e3c8800d0f1d 0x4c63aa814d0025 0x2b400981390f19 0x4e40934135817a)) (q (w 0x49e209840d019a 0xbd209ec13701d9 0x49c09e813513e2 0x3439d4127826e) (w 0x8b451541358e7a 0x53e09b88f0827b 0x10340aec00d0629 0x5ce07480f1057e)))))) (q (q (q (q (q (w 0x39c15f857902b9 0x4d2073c0bd015a 0x103406681491786 0x5cc07380750826) (w 0x33609b8127029e 0x81c12681ad03e5 0x2e45a640e7845a 0x1e3a066c137019a)) (q (w 0x4ea093c00d139a 0x5243bc4135976e 0x81c0f980210e7e 0x2f4074804d003e) (w 0x1d5200fc0cd026e 0x3a401a813d0aba 0x2f0c39f40218172 0x7c01087790292))) (q (q (w 0x4c2026c0cd026e 0x8402680ad11de 0x33409b822d0f26 0x2843bb4021803e) (w 0x2e4468809303f2 0x4dc05c80ad0262 0x1360a6801f019a 0x1340aa814d0e65)) (q (w 0x157439c41318042 0x4c45e08135027a 0x55402680e9006a 0x7c06681370042) (w 0x2e407380e8803f 0x7c09c81450ef2 0x18200fc137019a 0x7e00f802184ae)))) (q (q (q (w 0x15e201ac65506b5 0x1c6400c87290812 0x2fa026c7170d72 0xea40fb40bf802e) (w 0x39e2078212819b 0x6ca074ca0b002d 0x102c01341318a6e 0x4d65768016804f)) (q (w 0x5a09cc0290395 0x1a8c045413b8b8e 0x4f613282a28117 0xc2a00ec01d0649) (w 0x29c00b414584f2 0x52630e8270814f 0x252038c2c100e1 0x95401240958c76))) (q (q (w 0x53e29c816e804b 0x42a047c2f1011d 0x10342bc410b8c8a 0xcd419d832d02bb) (w 0x5be38c804d0662 0xbb40e88b450025 0xcc419a833b065a 0x13438781790e2e)) (q (w 0xcec0b78c710e32 0x1c5c35c8331066a 0x13623f8c8e8027 0x5be13281890a25) (w 0x5ce2a8805b15a5 0x63e3ea803d0f9d 0xc7a0cdc19f0e2d 0x6fa0cec05d0aa2))))) (q (q (q (q (w 0x1343c640e381c6 0x1ca4207855f07f6 0xb2c16680130002 0x14e40b78708809b) (w 0xb2438b804d0a6a 0xb3c1658b390e56 0x672026c1790112 0x224026870f082a)) (q (w 0xf82026c2cb0592 0x91c06082cd082a 0x30b20b7c2c902f2 0x1ce4390872902aa) (w 0x2240b9804d0ab6 0x1d5416587170592 0x2242ad80ce8113 0xcd419d833102de))) (q (q (w 0x1d540ae80ce8113 0x5bc3878089088a 0xcd419d83310026 0x24c0b840138196) (w 0x8840c281b88113 0x55612987de8197 0x4a0aec05d0375 0x67c5ad416f833e)) (q (w 0x2420a81fa82e3 0x5ce02e8a328013 0x6763b380190ead 0x93414c86130ca1) (w 0x2420d1c1a1049e 0x94c0d2409181fe 0xd6403e40ff80ba 0x88c0de8323139e)))) (q (q (q (w 0x1f61d0832f0aa2 0x88c0df41a582da 0x5de0bb8108834f 0x12632080490c01) (w 0x7b423f8195154d 0x3ba054c5970152 0x224a0d4c19f0cc2 0x6b612681bd0466)) (q (w 0x54a0b8c8b702e1 0x8fa0a9c2dd0a96 0x9320d9c0bd030e 0x6da0a3c24f028e) (w 0x225c07f41b98442 0x6f207fc0011016 0x3fc3e941a98352 0x17c0cf80ca81ff))) (q (q (w 0x73c08c82090eaa 0x10d4228877900da 0x11fc24e80810f26 0x1924053811b011e) (w 0x14d41f380e5106a 0x17429d88330a72 0x174401e880b0766 0x20b202fc0ff0a32)) (q (w 0x17e099805f05f6 0x2e440580e90ef1 0x6a2036c0930182 0x202c44b805d0aa2) (w 0x7c40df40818002 0x14d40d085d100ba 0x20dc0408535096a 0x145c41b408180be))))))) (q (q (q (q (q (q (w 0x17e040822100be 0x20ac099806d05a9 0x15c0a2817680db 0x202c1298247045a) (w 0x20cc036853d0002 0x39441a87d300be 0x17e114805787ce 0x12c036c1470375)) (q (w 0x4040db4081833e 0x13c0d3408f8492 0x22c414b8368809f 0x13cc4f686891112) (w 0x772053c6490c82 0xd433a829b06a2 0xd612286550b02 0x2e60d585f71125))) (q (q (w 0x21625b83c30109 0x4a065c55105b1 0x2e005800f0022 0x294a007c46908b2) (w 0x43403940118956 0x178c10e85c080e7 0x3082065c5510196 0x77a01cc0390046)) (q (w 0x21423e40e58a9a 0x17445b8bff05be 0xea4205855102e6 0x66a042c16504c2) (w 0x1440bc40e9846a 0x7ac0df4047808e 0x60c0b7405183ca 0x60413d40ff828e)))) (q (q (q (w 0x81c150829b0233 0x2b40924147848a 0xbd405e816e82cb 0x4620b7c165024a) (w 0x1f3a08cc24504ea 0x15c40d4177885e 0x5e60c081f280af 0x5a20c1c26502dd)) (q (w 0x62409e823f05a2 0x111417e80890a9a 0xec43168aac8113 0xfe206803f01e2) (w 0x15bc026847f1189 0x13620780ab016e 0x25dc4d283b101e5 0x1f4c3ee804d0ede))) (q (q (w 0x3c45d88253026e 0x692026c40f00ba 0x8d4055858f1146 0x38c0c280ff1732) (w 0x1ac02685510442 0x1740788bb10a2e 0x3a026ca41081e 0xfc3ef406b80a6)) (q (w 0xe602e84ad0072 0x2e8c277806b0109 0x12b401c83a90d46 0x2904129804d0816) (w 0xea404284ee8073 0x1a8c5d1806b0816 0xe427a403f895a 0x1a40ea85168073))))) (q (q (q (q (w 0x1474050836d0036 0x8ec050401b888a 0x14ec29c80590036 0x5dc08987d10fa6) (w 0xe412987d703fa 0x2e4113401b89ea 0xdc25380cf035e 0x1a8c072891113aa)) (q (w 0x2b42ad40398752 0x103c1888bb1017a 0x1a613f8128809b 0x13600d804d0041) (w 0x13e4005822d0239 0x14c34f8139006a 0x4345cc4035848a 0x17420781831762))) (q (q (w 0x2f4056819a80a7 0x8b42078bb1049a 0x1bac59d817e80d7 0x60410f81bf114a) (w 0x11fc36a8ae903aa 0x1cdc02d8aed0712 0x1f7c356844504e6 0x8b43e585c3028e)) (q (w 0x1f4c1428789027e 0x10c02a852880b7 0x1c8c0a782ef063a 0x123c00286ff05a2) (w 0x1f541c38aeb08fe 0x1f7c0448a9115da 0x16c3ee8551006a 0x1ac3a8813f090a)))) (q (q (q (w 0x1f4c18882850f12 0x1c02687cb0fae 0x16000801b0d02 0x14021c08702ed) (w 0x1cc61040058002 0x102c030804d895a 0xbcc2de8af880b7 0x664256854f0322)) (q (w 0x12039c22d0492 0x6fa02dc01b00b6 0x153c17e80730202 0x31e4009818700aa) (w 0x1ce20584ad0622 0x8fc632867f0501 0x8b4096818d02ea 0x16e12b805a810b))) (q (q (w 0x1dbc59784510b15 0x156c3ea8187010a 0xc4463c80730ea2 0x170c20584ad00d6) (w 0x6c0a3805b0fbe 0x6c0a3405b800a 0x136026876480d7 0xb4c095804f02d5)) (q (w 0xea42a887f3045e 0x22c63c818101ca 0x9c188822d050a 0xfc1d486a31746) (w 0x1ac20584ad009a 0x61c042404d8036 0x1e041888c790ab6 0x12b43ee885b00d2)))))) (q (q (q (q (q (w 0x26c00540698816 0x2e8c205846b08b6 0x156a042c4ad0d46 0x31e40b58181009e) (w 0x12b418882850116 0x9e3518027010a 0x13406d80690aa2 0x6c205805b00d6)) (q (w 0x6641404005800a 0x153c0c482fd011e 0x14021404d845a 0x14d402940058002) (w 0x14069801b000a 0x14d402981108087 0x10e00d8043000a 0x10a027c25701bd))) (q (q (w 0x2654100405384ae 0xb541378093088a 0x1f4c3ef80e105fa 0x13c01a805300b7) (w 0x1430f801b0086 0x10e0398098806b 0x6c021803f004d 0xd420580050a6a)) (q (w 0x80c29d8824804f 0x13404c40358006 0x265c168812e807f 0xfc08f845104fe) (w 0x2640c4803500b2 0x9c00285350036 0xfe29c881c806b 0x8410381790541)))) (q (q (q (w 0x4e401f40438036 0x82001c0030406 0x43c043403f8306 0x1744017828503ce) (w 0xd40218003007e 0xe01380050036 0x6c001811300b5 0xe01380050c3e)) (q (w 0x14e441280391039 0xc00680d70a76 0x2ec2001c005004e 0xa4c2078311057e) (w 0x1f3a002c0030036 0x10ea013c0030086 0x307c154402f829a 0x202c14280d502de))) (q (q (w 0x1440487cf0036 0x1600180270eea 0x4c4325845300e1 0x3bc0cf82be804f) (w 0x174002841705ea 0x1f3c01080030036 0x94c0fe40038006 0x6f40f081c2800b)) (q (w 0x6842a4805d02ba 0xc12981590ea2 0x6c17d80028037 0xd61f588b68037) (w 0xe600d83d31481 0x1740a8803507fd 0x6fa01ac407077a 0x94c3b7403f8316))))) (q (q (q (q (w 0x49416b84028087 0xe41888247077a 0xd452040398036 0x1740b3404d8036) (w 0x9e44e2404f8aa2 0xaac45b8b7a80a7 0x13420382c505b6 0x12f425b800b0036)) (q (w 0x94c3ee40398072 0x6b45fe8046809b 0x6fa02dc5470342 0x29c40314069830a) (w 0xd34008800a80c7 0x1f7a008c6a50062 0xc63e787d3088a 0x1ae0de81e10325))) (q (q (w 0x2a038c07b0015 0x1ce205888104b2 0x1540df8ad717fd 0x7203dc5510026) (w 0x1a941a683d10b1e 0x8c117401d8816 0x21605780468047 0x1442044c6410151)) (q (w 0x1a2028c051030a 0x2340da40698a9e 0x11c333830701de 0x161411085e6808f) (w 0x6b40cc80630b82 0x22e073855100ba 0x103c1c982f902e5 0x23e231800a811b)))) (q (q (q (w 0x26e0ab80890f09 0x1d4042c08501e1 0x14203ac41302be 0x12c00940518a9e) (w 0x25e4488404b80aa 0x134201bc0370b62 0x80c4254055856a 0x1f8401c87d08153)) (q (w 0x101423280108173 0xc841e2804a8023 0xca4066806f07f6 0x12e17f85490816) (w 0x2062037c0bf000d 0x3f426a40bf8036 0x12c3e840cf890e 0x115c047404b8fae))) (q (q (w 0x1544014828d0fe6 0x23e1d9811a8053 0x2902069c0170339 0x136102804d00b6) (w 0x9345ad8047049d 0x6841898bfd0736 0x170c520840d0072 0x94c3eb8141009a)) (q (w 0x1d43c440478266 0x52c520404d9482 0x290404280ec80b7 0xdc3fc830880eb) (w 0x13c35180290642 0x17420983a90aa2 0xde02d82048053 0x21602c82530225)))))))) (q (q (q (q (q (q (w 0x48c0508033142d 0x122452080db08e2 0x103c07380708067 0x228c0a880e880e3) (w 0x2ec07740a19142 0x1f7c2458b050ede 0x105407881370032 0x5f401340d59482)) (q (w 0x274c08487ed06da 0x14c3ee856709e6 0x15c48b8029155a 0x3c4050878901aa) (w 0x1f843ef80e1031e 0xf2402d87d70fb2 0x17401e84150032 0x9e0a082531482))) (q (q (w 0x2c143b780d514e5 0x4dc02e82530912 0xa6520841500ea 0x2bc0cd806b02b9) (w 0x1f742a8800901de 0x1054026849d1436 0x15c01b805d007a 0x290402d80270052)) (q (w 0x50400c815504a6 0x240018c4a8013 0xcc4b7400380b6 0x5da013c845101e) (w 0x94c24487cf011e 0xc004805b004e 0xc00280568007 0x240428a410012)))) (q (q (q (w 0xd5c06540038282 0x15440468323012e 0x16206805d0752 0x10c12989a50f9d) (w 0x3c409b80350922 0xc520840f00ba 0x9e1cf808a8013 0x1df404d80710f02)) (q (w 0x3c401c805b0ed6 0xc520840f00ba 0x9e01380708053 0x269403e8bf50b1d) (w 0x9c3c7816d06f6 0xd402d8039011a 0x103c02e80f1026e 0xa426580031482))) (q (q (w 0x203c04488148067 0xc01a840f00b6 0xec428540379482 0xdc4d2847f07fa) (w 0x4dc00480290066 0x174077809301e2 0x265208003081e 0x2ac05b81710af1)) (q (w 0xa6207805d01de 0x163e98ccd0009 0x96400280890fb9 0x16c12987df0fa6) (w 0x24023840f0072 0xc1f38a410052 0x1f3c35b876e800b 0xd4002864904a6))))) (q (q (q (q (w 0x160018a410052 0x2441258199056d 0x2611a83c517fa 0x2e2019c54d007d) (w 0xc1f3800504a6 0xc0148a40800b 0xcc03480668053 0x88c1d689cf0067)) (q (w 0x38406f8153011a 0x16c090816d04a6 0x17403680f10052 0x1429a80031482) (w 0xeb403e8032806b 0x273c0b681e70446 0xe402d808d004e 0x17403680f10052))) (q (q (w 0x1429a80031482 0x1c416e8050804f 0x9c04f809900c6 0x1740368199006a) (w 0x14d40018a4100b6 0x137c63c4027800a 0xd5c04c87090bc6 0x66449682dd0056)) (q (w 0x1b4077834f0646 0x1cc04080cd01e2 0x14d401c805b00ba 0x11c29c8a4104b2) (w 0x9c00183e70996 0x103c5204005800a 0x2502001c0050006 0x160b180bb114e)))) (q (q (q (w 0xb540b080b50025 0x9e001822d0622 0xa600180c101b9 0x632015c0030461) (w 0xc12040338006 0xde0018242806b 0x31a01ec003047d 0xc056403f8006)) (q (w 0x11e00180b48087 0x322026c0030179 0xc12240518006 0x15e001824680a7) (w 0x8b202dc00304c9 0xc13540638006 0x1a6001827680cf 0xa3a035c00304f9))) (q (q (w 0xc14a406d8006 0x1ce001829a80e3 0xa9203ac003040d 0xc022407d8006) (w 0x20600182a8808b 0x842042c003055d 0xc15d40898006 0x23600182bc8117)) (q (w 0xbb2047c00305cd 0xc17a40918006 0x25e001829e8127 0x34204cc0030609) (w 0xc11c409b8006 0x286001830c813f 0x198a055c0030249 0xc08640ad8006)))))) (q (q (q (q (q (w 0x2d600180d8815f 0xb203fc00300fd 0xc058402d8006 0x2de00182be8163) (w 0x30a05cc0030181 0xc0c440bb8006 0x3060018106817b 0x7a061c003030d)) (q (w 0xc051401f8006 0x2ce00180b28147 0x312063c0030301 0xc17e40c58006) (w 0x32e00182d48193 0x592066c0030365 0xc08c40d18006 0x366001831081ab))) (q (q (w 0x4a001c00305f5 0xcdc59740bb8176 0xed407a842481b7 0x3763278497087e) (w 0x4a06fc01b1051 0x2f402d808f018a 0x234058801280b7 0x82046c0cb00c6)) (q (w 0x1f7a047c0d900b6 0x1dbc03a80730252 0x16c04687510f9e 0x324137802701b2) (w 0xc0405b4027811e 0x1742a880ef1732 0x8202dc027081e 0x4a014c6810052)))) (q (q (q (w 0x9a404580d9019a 0x1d44eb81d304c6 0x144009408b806a 0x16c010408d808e) (w 0xaa02dc029102a 0x15c028802b8186 0x16e02d808680a3 0x14400980470155)) (q (w 0x11e02b806301b2 0x16e02d808f8f9e 0xc4078a0f1519 0x18c2e1824d032a) (w 0x16c0238027101a 0x10c026801280b7 0x364207805d01de 0x29c2026c0210087))) (q (q (w 0x1f412580130066 0x4a019c0d900c6 0x1d42035c09900d6 0xc408b407d8086) (w 0xf24019806b0f12 0x36a018c0d90fa6 0x1f7c31481290416 0x3840ea80d509ae)) (q (w 0x6540d08a710fae 0x120c3c480930496 0x1dbc2238b7f0922 0x1f4c03e80311342) (w 0x18ec02687d50f96 0x414013806300b6 0x13605880ba8063 0x1a40508c5300f1))))) (q (q (q (q (w 0x10540278c9102e6 0x2e0cb800a809f 0x245455f817b0aed 0xbbc18e82d1015a) (w 0x1b4436b871b0216 0x17438186e1070e 0xbc62f84d50aa2 0x122429c84f3019e)) (q (w 0x187400f806500de 0x6404880f90076 0x2a2017c02707ce 0xa24031802f17ce) (w 0x5c23883e701a6 0x12d2017c031016a 0xee0cc821d0aa2 0x134a02dc063010a))) (q (q (w 0x1b9407b870100aa 0x155c2d08149002a 0x13cc5038419053a 0x186c32484890a72) (w 0x1d7402d880c80ab 0x20fc3bd801f0456 0x122460f847100aa 0x3440094055804e)) (q (w 0x15c41c80c102a2 0x1d4042405b804e 0x1c4124406580c6 0x1943be80630342) (w 0x307c32f80570172 0x68c41c40658912 0x1a601384890c86 0x68c2448135101d)))) (q (q (w 0x1942448643003e 0x2ca00fc05500c2 0x14e40008177114e 0x15601387d507ce) (w 0x1d4402a81a30fad 0xbc2448643003e 0x643cd401f8062 0x2a2017c0170516)) (q (w 0xbc00f40558346 0x8742c9402f8062 0x165401f808500da 0x9420c85510ede) (w 0x1f64031865f0912 0x96018802700ae 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,231),(2,7859020124664137154624),(3,876630),(4,9371914350236292776083),(5,5192920853160968408161230264041671),(6,15100207189),(7,139103322218702),(8,9335137992517187461333),(9,9798992004),(10,4612235521360111845453),(11,8322211925),(12,16980287575),(13,2089172),(14,9335137996365679485104),(15,1008876143036342296),(16,1245249),(17,5132024102819174781987519360303312),(18,5192893613341467965243510422503449),(19,229),(20,14295228481),(21,134152365179013),(22,123709756711065),(23,1008876143841771617),(24,15033426006),(25,14429708445),(26,190),(27,134153036513428),(28,2089175),(29,16174669977),(30,12617810068),(32,995365345026801724),(33,1761433),(34,140204578144404),(35,213),(36,35893516918731160173682364340828389426),(37,123701903933504),(38,10537312390),(39,1085488470771237017),(40,14295646341),(41,2072821),(42,64682217380888614898745431),(43,2007253),(44,138552828133500),(45,117108256850020),(47,123151745474625),(48,1245208),(49,179),(51,12685107357),(52,572013234480750679),(57,16980091054),(58,175),(59,131956697014336),(61,8892344072203230396550),(63,123709353992345),(64,16442687572),(65,131949717749847),(66,117109935161501),(67,14362001473),(68,134153036513413),(69,139652406427801),(70,14295408774),(71,688192),(74,38388006967747942472499229),(75,17047650452),(77,1153060609002799291),(79,1153060609002799278),(81,123709823819929),(82,21104030026468258290026874974685863966),(83,172884213733463819398723349341585698930732),(84,126458199507046),(85,1998996),(87,13355917461),(90,16912449560),(91,84122639843412),(92,14295441557),(95,14228111444),(96,1892487),(97,1351813),(99,1417381),(104,16375816339),(105,83571205922840),(106,2072749),(107,1035951623716372582),(108,135),(109,2535593387555027578825409908940825),(110,572007186159624221),(111,117661972283478),(112,126459138875456),(117,139103523487844),(125,563009333828001883),(129,62129319895125),(130,1753174),(136,16174481432),(138,123709353599129),(147,68009899484448712429330497),(148,562996686692261913),(157,436896998315253785),(161,508960090045538321),(162,73751042726502088359551037),(164,4686036001857030864941),(173,139098824826910),(185,1085486271412355225),(187,117661972103232),(209,1040401340830564439),(216,68726725238869),(220,1085495065156305060),(254,123709421158464),(268,572019281996005463),(274,563017030409134125),(328,1013428127551504537),(403,157908632469606153735387795772670807883796),(415,125359158239381),(485,4685981958110806810655),(524,69827377872990),(568,548888),(626,77681785940487368946647176),(636,15436906723),(732,1144040764491153513),(745,1433759),(766,572022030170824763),(898,572004985794191385),(1091,1013428674085724296),(1097,16174760113),(1127,572025879736934462),(1141,262470492037476332793191841836),(1143,1458311),(1147,1556615),(1224,123709554942105),(1240,1126034062429560979),(1280,127005539819679),(1283,69827377741886),(1287,8855473099851636269140),(1320,138553766846531),(1336,12819202207),(1353,572025879736918076),(1359,563013731270221853),(1371,563007134804648013),(1433,12752142511),(1444,4686036006804967432240),(1489,9445818456959444811991),(1523,1892530),(1534,1360019),(1535,8892375602351109079176),(1545,572004986935042073),(1551,563003286044024861),(1567,9224471041622993944754),(1587,16980598956),(1601,38387896309805347112812623),(1614,37783433390990833404936269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x92453880c70371 0x14d407087890342 0x943e781770276 0xf9c03182570fba) (w 0x197c3548031003e 0x7e0138681005e 0x1f7a012c0190169 0x3ac420402f8032)) (q (w 0x86402a403f804e 0x7c244864307ce 0x86402d40558062 0x16e01384890eba) (w 0x50c3a880050e6d 0x25405282250ede 0x3ec2fe801511d6 0x10640ff85571526))) (q (q (w 0x190c29e8c83140e 0x11c41e486490912 0xc402d85670c46 0x20e2002c055003e) (w 0x1e543bd80851402 0x1c1460f80630432 0x16e01384890faa 0x2940a485ff1825)) (q (w 0x3ec2fe801511d6 0x10640ff85571526 0x294429e8c83140e 0x192432f84890c86) (w 0x16c01385670c46 0x15400f8031000a 0x20340818068800b 0x68c5074015804e)))) (q (q (q (w 0x190c29e80010832 0x1400a85c30912 0x1600f803100aa 0xc4002805f0fa5) (w 0x15440118ba2800b 0x44352840b0752 0x3c04d4011804e 0x7400888930956)) (q (w 0x2bc148800e8023 0x1a0403a8097013e 0x3e00286a500a6 0x207400780210fa9) (w 0x3e013883f1082 0x3e00783e7007d 0x9c40e80430eb9 0x5601387d504ae))) (q (q (w 0x10200ec2570fa9 0x4543bd80a304fe 0x3c30d87d50eba 0x54002800d101a) (w 0x3e013801d004e 0x30fa00ac40d1321 0xf145fe8c670342 0x36406a80890026)) (q (w 0x76013805300c6 0xf2008c6a50021 0x4c44980c300ce 0x134004804d00f6) (w 0x154400887de8013 0x36434080088023 0x442004c0050816 0x1200fc6810116))))) (q (q (q (q (w 0x29c02540118022 0x4a455b8a9f0506 0x1f2c06e801108a2 0x143c4876f011e) (w 0x1c12b800f0c3a 0xc9a003c009003e 0x1f5c06d836f156e 0x68414c8011140e)) (q (w 0xd43b7809d032a 0x18c019808f049a 0x8403087d90f96 0x3c265863b0c3a) (w 0x1c00280150242 0x10c0884007820a 0x2412b804a8013 0x1c002800f0a72))) (q (q (w 0x540454007820a 0x209400286810013 0x95c3ee4011800e 0x1e00380110eca) (w 0x29c401b88f7016d 0x16404080d500e6 0x1f3a008c5d300c6 0x5ca00ac00d005e)) (q (w 0x84016807f0016 0x9c20885510752 0x174272804e8017 0x44420883a90172) (w 0x95c012865f0016 0xda005c005000e 0x1a9404f8073067e 0x9c00b8081016a)))) (q (q (q (w 0x221c0938006802f 0x5c002841700ba 0x105c02e8bff0076 0x18c00280070aa2) (w 0x35a005c1110016 0x95c005401797ce 0x7e02381fc8017 0x2c002800707ce)) (q (w 0x28c0a280408017 0x187404180630047 0x3440a8057001e 0x840058007000a) (w 0x82003c00b0fba 0x21c00286810012 0x2e46780068013 0x1c00582b91691))) (q (q (w 0x7403a80728017 0x29a007c0090fbe 0x12454981b104ba 0x13cc2058c9d0292) (w 0x1f2c30d86490b2e 0x159c2e180770fb2 0x23c00780070faa 0x3e0138009000a)) (q (w 0x2400780030fad 0x56a004c0090fa2 0x34c00c80110796 0x1c002800d016a) (w 0x5412b800907ce 0x12003c009000a 0x4a007c009002a 0x30406880b70056)))))) (q (q (q (w 0x2a4031800f0042 0x341f38081000e 0x8a003c009000a 0x24006880d00ae) (w 0x8400280070c36 0x5a006c02700c6 0x18c006800b0052 0x14003800907ce)) (q (w 0x241f38005003e 0x1d6401c8768800b 0x10c06f4007800a 0x1e0028007008e) (w 0x2600980451361 0x15c03080b90155 0x6c2dc80008017 0x1464003800b017e))) (q (q (w 0x2cca000c005004e 0x22003c0630562 0x2004c057011a 0x23bc004400184ae) (w 0x1c0318051010a 0x2134005801a800f 0x95c0318be7000a 0x600287e10002)) (q (w 0x2fc00184f9000d 0xe00280270002 0x400183c90035 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h64 h75 h81 h84 h91 h96 h100 h123 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4099,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1156 85),(R (R Z2221 u75 75) u123 123),(R (R u57 Z2929 57) u185 185)⟩,⟨Z405,Z1519,Z2383,Z3211⟩,⟨Z654,(R u100 Z1800 100),Z2560,Z3663⟩,⟨(R u84 Z920 84),(R u101 Z1997 101),Z2793,Z3957⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4127,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1221 84),(R u37 Z2287 37),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z475,Z1563,Z2406,Z3293⟩,⟨Z724,(R u100 Z1869 100),(R Z2616 u179 179),Z3823⟩,⟨(R u91 (R u84 Z971 84) 91),(R u100 Z2050 100),Z2823,Z3980⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4146,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1336 u92 92),Z2339,(R u57 Z3010 57)⟩,⟨Z501,(R u37 (R u1 Z1666 1) 37),Z2427,Z3412⟩,⟨Z785,Z1905,(R u100 Z2676 100),Z3910⟩,⟨(R u21 Z1050 21),(R u121 Z2100 121),Z2858,Z4044⟩⟩,⟨⟨Z288,(R u21 Z1462 21),Z2365,Z3166⟩,⟨(R (R Z587 u44 44) u140 140),(R u100 Z1752 100),Z2475,Z3519⟩,⟨Z812,Z1958,(R u101 (R u85 Z2745 85) 101),Z3934⟩,⟨(R u85 Z1103 85),Z2167,Z2905,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1167 85),Z2253,(R u121 Z2934 121)⟩,⟨(R u1 Z420 1),Z1533,Z2388,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z669 u69 69),Z1817,Z2574,Z3670⟩,⟨(R u84 Z924 84),Z2019,Z2797,(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1254 57),(R u101 Z2307 101),(R u57 Z2954 57)⟩,⟨Z480,(R u91 Z1591 91),Z2412,(R (R Z3313 u96 96) u124 124)⟩,⟨(R Z748 u143 143),(R u37 Z1879 37),Z2639,Z3866⟩,⟨(R u91 Z982 91),(R u100 Z2054 100),Z2830,Z4001⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4150,(R u100 Z176 100),(R u100 Z176 100)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2343,(R u57 Z3106 57)⟩,⟨Z505,(R u101 (R u65 Z1692 65) 101),Z2434,Z3427⟩,⟨Z791,(R u37 Z1910 37),(R u100 (R u84 Z2683 84) 100),Z3918⟩,⟨(R u85 Z1062 85),Z2117,(R (R Z2881 u64 64) u184 184),Z4049⟩⟩,⟨⟨Z305,(R u85 Z1487 85),Z2369,(R (R Z3181 u64 64) u190 190)⟩,⟨(R (R Z612 u75 75) u92 92),Z1756,Z2483,Z3560⟩,⟨Z821,(R u37 Z1969 37),Z2765,Z3939⟩,⟨(R u85 Z1108 85),Z2181,Z2909,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1171 85),(R u100 Z2260 100),(R u121 Z2942 121)⟩,⟨(R Z455 u75 75),Z1545,Z2392,Z3245⟩,⟨Z698,(R u100 Z1857 100),Z2590,Z3746⟩,⟨Z929,(R u100 Z2042 100),Z2803,Z3971⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1271 121),(R u101 Z2320 101),(R u121 Z2978 121)⟩,⟨Z491,(R u91 Z1597 91),Z2416,Z3318⟩,⟨(R Z773 u75 75),(R u101 Z1890 101),(R Z2645 u123 123),Z3896⟩,⟨(R u84 Z1021 84),Z2064,Z2840,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4155,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2348,(R u57 Z3118 57)⟩,⟨Z516,Z1712,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3491⟩,⟨Z795,(R u101 Z1933 101),(R u100 (R u84 Z2692 84) 100),(R Z3925 u96 96)⟩,⟨(R u85 Z1073 85),(R (R Z2141 u44 44) u170 170),Z2888,(R Z4069 u96 96)⟩⟩,⟨⟨(R Z350 u69 69),Z1503,Z2373,Z3199⟩,⟨(R (R Z616 u75 75) u92 92),Z1782,Z2487,Z3613⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1974 37),Z2771,Z3947⟩,⟨(R u85 Z1112 85),(R (R Z2193 u44 44) u171 171),(R u57 Z2917 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4123,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1202,(R Z2272 u124 124),Z2946⟩,⟨Z469,Z1553,Z2399,(R Z3260 u123 123)⟩,⟨Z719,(R u100 Z1865 100),Z2594,Z3773⟩,⟨(R u91 (R u84 Z967 84) 91),Z2046,Z2812,Z3975⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4141,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1288,Z2332,(R u121 Z2982 121)⟩,⟨Z497,(R u28 Z1611 28),Z2421,Z3323⟩,⟨Z780,(R u101 Z1896 101),(R u60 Z2649 60),Z3905⟩,⟨(R u84 Z1038 84),(R u57 Z2076 57),Z2850,Z4040⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4161,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1447,Z2358,(R u121 Z3138 121)⟩,⟨(R Z533 u27 27),(R Z1735 u36 36),Z2465,Z3503⟩,⟨Z805,(R u101 Z1938 101),(R u37 (R u21 Z2719 21) 37),Z3930⟩,⟨(R u21 Z1081 21),Z2161,Z2899,(R Z4073 u96 96)⟩⟩,⟨⟨Z399,Z1513,Z2377,Z3207⟩,⟨Z645,(R u100 Z1796 100),(R Z2537 u81 81),Z3644⟩,⟨Z901,(R u101 Z1987 101),Z2778,Z3952⟩,⟨(R u21 Z1133 21),Z2207,(R u57 Z2923 57),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4100,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1157 85),(R (R Z2222 u75 75) u123 123),(R u121 Z2931 121)⟩,⟨Z406,Z1520,Z2385,Z3226⟩,⟨Z657,(R u100 Z1801 100),(R Z2562 u178 178),Z3665⟩,⟨(R u84 Z921 84),(R u101 Z1998 101),Z2794,Z3959⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4128,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1227 84),(R u37 Z2290 37),(R u57 Z2951 57)⟩,⟨Z477,Z1569,Z2408,Z3298⟩,⟨Z727,(R u100 Z1870 100),(R Z2618 u179 179),Z3824⟩,⟨(R u84 Z972 84),Z2051,Z2824,Z3983⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,(R Z1337 u92 92),Z2340,(R u57 Z3011 57)⟩,⟨Z502,(R u37 (R u1 Z1672 1) 37),Z2428,Z3420⟩,⟨Z786,(R u37 Z1906 37),(R u84 Z2677 84),Z3911⟩,⟨(R u21 Z1057 21),(R u121 Z2102 121),Z2859,Z4045⟩⟩,⟨⟨Z291,(R u85 Z1475 85),Z2366,Z3178⟩,⟨Z602,(R u100 Z1753 100),Z2476,Z3521⟩,⟨Z814,(R u37 Z1959 37),(R u101 (R u85 Z2746 85) 101),Z3935⟩,⟨(R u85 Z1104 85),Z2168,Z2906,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4115,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1168 85),(R u100 Z2254 100),(R u121 Z2939 121)⟩,⟨(R u65 Z437 65),Z1536,Z2389,(R (R Z3234 u64 64) u191 191)⟩,⟨Z671,(R u100 Z1845 100),Z2586,Z3689⟩,⟨(R u84 Z925 84),Z2025,Z2799,Z3967⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4133,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1256 u27 27),(R u101 Z2310 101),(R u57 Z2955 57)⟩,⟨Z486,(R u91 Z1592 91),Z2413,(R (R Z3315 u96 96) u124 124)⟩,⟨Z760,(R u37 Z1882 37),(R Z2641 u123 123),Z3868⟩,⟨(R u84 Z1016 84),(R u100 Z2055 100),Z2837,Z4006⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z4152,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2345,(R u57 Z3111 57)⟩,⟨Z506,(R u101 (R u65 Z1698 65) 101),Z2435,Z3430⟩,⟨Z792,(R u37 Z1911 37),(R u100 Z2685 100),Z3919⟩,⟨(R u85 Z1064 85),Z2135,(R (R Z2884 u64 64) u184 184),(R Z4065 u96 96)⟩⟩,⟨⟨Z331,(R u85 Z1488 85),Z2370,(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z613 u75 75),Z1758,Z2484,Z3598⟩,⟨(R Z824 u96 96),(R u37 Z1970 37),Z2766,Z3940⟩,⟨(R u85 Z1109 85),Z2188,Z2910,Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4119,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1182,Z2262,(R u121 Z2943 121)⟩,⟨Z459,Z1546,Z2394,Z3247⟩,⟨Z700,(R u100 Z1858 100),Z2591,Z3749⟩,⟨(R Z934 u81 81),(R u100 Z2043 100),Z2804,Z3972⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4137,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2325,(R u121 Z2979 121)⟩,⟨Z492,(R u91 Z1598 91),Z2417,Z3319⟩,⟨(R Z775 u75 75),(R u101 Z1891 101),(R Z2646 u123 123),Z3897⟩,⟨(R u84 Z1022 84),(R u57 Z2067 57),Z2841,Z4036⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4158,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u60 (R u28 Z1407 28) 60),Z2349,Z3129⟩,⟨Z519,Z1729,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3495⟩,⟨Z796,(R u101 Z1934 101),Z2700,Z3926⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2143 u44 44) u170 170),Z2890,(R Z4070 u96 96)⟩⟩,⟨⟨(R Z352 u69 69),Z1504,Z2374,Z3204⟩,⟨(R Z617 u92 92),Z1785,(R u57 Z2490 57),Z3632⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1983 u167 167),Z2774,Z3948⟩,⟨Z1129,(R (R Z2194 u44 44) u171 171),(R u57 Z2919 57),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4124,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1214 84),Z2276,(R u60 (R u57 Z2947 57) 60)⟩,⟨Z470,Z1556,Z2400,(R Z3262 u123 123)⟩,⟨Z720,(R u100 Z1866 100),Z2600,Z3810⟩,⟨(R u84 Z968 84),Z2047,Z2813,Z3976⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u28 Z1300 28),Z2333,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z498,Z1614,Z2424,Z3325⟩,⟨Z781,(R u101 Z1898 101),(R u60 Z2652 60),Z3907⟩,⟨(R (R u84 Z1039 84) u92 92),(R u57 Z2080 57),Z2851,Z4041⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4163,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u21 Z1449 21),Z2359,(R u121 Z3143 121)⟩,⟨Z565,(R u100 Z1749 100),Z2466,Z3505⟩,⟨Z807,(R u101 Z1939 101),(R u37 (R u21 Z2720 21) 37),Z3931⟩,⟨(R u21 Z1083 21),Z2164,Z2900,(R Z4074 u96 96)⟩⟩,⟨⟨Z401,Z1514,Z2379,Z3208⟩,⟨Z647,(R u100 Z1797 100),Z2541,Z3645⟩,⟨Z902,(R u101 Z1988 101),Z2790,Z3953⟩,⟨(R u21 Z1140 21),(R Z2217 u123 123),(R u57 Z2924 57),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4101,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1159 85),Z2250,(R u121 Z2932 121)⟩,⟨(R u1 Z408 1),Z1521,Z2386,Z3231⟩,⟨(R Z665 u69 69),Z1808,(R Z2563 u178 178),Z3666⟩,⟨(R u84 Z922 84),(R u101 Z2000 101),Z2795,Z3960⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4129,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1232 u96 96),(R Z2299 u173 173),(R u57 Z2952 57)⟩,⟨Z478,Z1573,Z2409,Z3304⟩,⟨Z730,(R u37 Z1873 37),(R Z2619 u179 179),Z3825⟩,⟨(R u91 Z979 91),Z2052,Z2826,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4148,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1338 u92 92),Z2341,(R u57 Z3013 57)⟩,⟨Z503,(R u37 (R u1 Z1677 1) 37),Z2430,Z3424⟩,⟨Z787,(R u37 Z1907 37),(R u100 Z2679 100),Z3913⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),Z2862,Z4046⟩⟩,⟨⟨Z293,(R u85 Z1478 85),Z2367,(R (R Z3179 u64 64) u190 190)⟩,⟨Z604,(R u100 Z1754 100),Z2477,Z3524⟩,⟨Z816,(R u37 Z1960 37),Z2753,Z3936⟩,⟨(R u85 Z1106 85),Z2169,Z2907,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1169 85),Z2256,(R u121 Z2940 121)⟩,⟨(R u65 Z440 65),Z1543,Z2390,(R (R Z3235 u64 64) u191 191)⟩,⟨Z678,(R u100 Z1847 100),Z2588,Z3690⟩,⟨Z926,Z2031,Z2801,Z3968⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4134,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2311 101),(R u57 Z2956 57)⟩,⟨Z488,Z1595,Z2414,(R (R Z3316 u96 96) u124 124)⟩,⟨(R Z771 u75 75),(R u37 (R Z1888 u5 5) 37),(R Z2642 u123 123),Z3871⟩,⟨(R u84 Z1018 84),(R u100 Z2056 100),Z2838,Z4009⟩⟩,⟨⟨⟨Z178,Z4153,Z178,Z178⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2346,(R u57 Z3112 57)⟩,⟨Z507,(R u101 (R u65 Z1703 65) 101),Z2437,Z3446⟩,⟨Z793,(R u37 Z1913 37),(R u84 Z2686 84),Z3920⟩,⟨(R u85 Z1066 85),(R (R Z2138 u44 44) u170 170),(R (R Z2885 u64 64) u184 184),(R Z4066 u96 96)⟩⟩,⟨⟨Z335,Z1496,Z2371,(R (R Z3184 u64 64) u190 190)⟩,⟨(R (R Z614 u75 75) u92 92),Z1763,Z2485,Z3610⟩,⟨(R Z827 u96 96),(R u37 Z1971 37),Z2767,Z3944⟩,⟨(R u85 Z1110 85),(R (R Z2191 u44 44) u171 171),Z2911,Z4086⟩⟩⟩,⟨⟨⟨⟨Z35,Z4120,Z35,Z35⟩,Z1192,(R u100 Z2264 100),(R u121 Z2944 121)⟩,⟨Z463,(R Z1547 u96 96),Z2395,(R Z3258 u123 123)⟩,⟨Z709,(R u100 Z1859 100),Z2592,Z3752⟩,⟨Z936,(R u100 Z2044 100),Z2806,Z3973⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4139,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2329,(R u121 Z2980 121)⟩,⟨Z495,Z1599,Z2418,Z3321⟩,⟨(R Z776 u75 75),(R u101 Z1894 101),Z2647,Z3901⟩,⟨(R (R u84 Z1036 84) u92 92),(R u57 Z2070 57),Z2842,Z4037⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4159,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u60 (R u28 Z1410 28) 60),Z2353,(R u121 Z3132 121)⟩,⟨Z521,Z1732,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3496⟩,⟨Z797,(R u101 Z1936 101),(R u37 (R u21 Z2710 21) 37),Z3927⟩,⟨Z1076,Z2152,Z2895,(R Z4071 u96 96)⟩⟩,⟨⟨Z363,Z1507,Z2375,Z3205⟩,⟨Z622,(R Z1787 u36 36),Z2511,Z3635⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1985 101),Z2776,Z3950⟩,⟨(R u21 Z1130 21),(R (R Z2195 u44 44) u171 171),(R u57 Z2921 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1215 84),(R u37 Z2278 37),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z472,Z1557,Z2401,(R Z3263 u123 123)⟩,⟨Z722,(R u100 Z1867 100),Z2606,Z3816⟩,⟨(R u84 Z969 84),(R u100 Z2048 100),Z2814,Z3977⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4143,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1331,Z2335,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z499,(R (R Z1630 u64 64) u160 160),Z2425,Z3327⟩,⟨Z783,(R u101 Z1901 101),(R u60 Z2658 60),Z3908⟩,⟨(R (R u84 Z1040 84) u92 92),(R u121 Z2093 121),Z2855,Z4042⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4164,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u21 Z1452 21),Z2361,(R u121 Z3144 121)⟩,⟨Z566,(R u100 Z1750 100),Z2470,Z3506⟩,⟨Z808,(R u101 Z1941 101),(R u101 (R u85 Z2736 85) 101),Z3932⟩,⟨(R u21 Z1085 21),Z2165,Z2901,(R Z4075 u96 96)⟩⟩,⟨⟨Z402,Z1515,Z2380,Z3209⟩,⟨Z648,(R u100 Z1798 100),Z2547,Z3651⟩,⟨Z903,(R u101 Z1995 101),Z2791,Z3954⟩,⟨(R u21 Z1142 21),(R (R Z2219 u75 75) u123 123),(R u57 Z2925 57),Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4102,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1166 85),(R u100 Z2251 100),(R u121 Z2933 121)⟩,⟨(R u1 Z414 1),Z1532,Z2387,(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z668 u69 69),Z1811,(R Z2565 u178 178),Z3668⟩,⟨(R u84 Z923 84),Z2011,Z2796,Z3964⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4131,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1235,(R u101 Z2304 101),(R u57 Z2953 57)⟩,⟨Z479,(R Z1574 u27 27),Z2411,(R (R Z3312 u96 96) u124 124)⟩,⟨(R Z746 u143 143),(R u37 Z1875 37),(R Z2620 u179 179),Z3854⟩,⟨(R u91 Z980 91),Z2053,Z2829,Z3990⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4149,(R u84 Z175 84),(R u84 Z175 84)⟩,(R Z1340 u92 92),Z2342,Z3105⟩,⟨Z504,(R u37 (R u1 Z1678 1) 37),Z2432,Z3425⟩,⟨Z790,(R u37 Z1908 37),(R u84 Z2680 84),Z3914⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),(R (R Z2880 u64 64) u184 184),Z4048⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1481 85),Z2368,(R (R Z3180 u64 64) u190 190)⟩,⟨Z606,Z1755,Z2482,Z3559⟩,⟨Z818,(R u37 Z1961 37),Z2764,Z3938⟩,⟨(R u85 Z1107 85),Z2170,Z2908,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4117,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1170 85),(R u100 Z2258 100),(R u121 Z2941 121)⟩,⟨(R u65 Z441 65),Z1544,Z2391,(R (R Z3236 u64 64) u191 191)⟩,⟨Z684,(R u100 Z1848 100),Z2589,Z3694⟩,⟨Z927,(R Z2034 u36 36),Z2802,Z3970⟩⟩,⟨⟨⟨Z88,Z4135,Z88,Z88⟩,(R u121 Z1268 121),(R u101 Z2313 101),(R u121 Z2977 121)⟩,⟨Z489,(R u91 Z1596 91),Z2415,Z3317⟩,⟨(R Z772 u75 75),(R u101 Z1889 101),(R Z2644 u123 123),Z3895⟩,⟨(R u84 Z1019 84),Z2061,Z2839,Z4013⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4154,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2347,(R u57 Z3117 57)⟩,⟨Z510,(R u101 (R u65 Z1704 65) 101),Z2444,Z3449⟩,⟨Z794,(R u101 Z1932 101),(R u100 (R u84 Z2689 84) 100),Z3923⟩,⟨(R u85 Z1068 85),(R (R Z2140 u44 44) u170 170),Z2887,(R Z4068 u96 96)⟩⟩,⟨⟨(R Z349 u69 69),Z1500,Z2372,Z3193⟩,⟨(R (R Z615 u75 75) u92 92),Z1765,Z2486,Z3611⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1972 37),Z2770,(R Z3946 u96 96)⟩,⟨(R u85 Z1111 85),(R (R Z2192 u44 44) u171 171),(R u57 Z2915 57),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4122,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1196,(R u100 Z2267 100),(R (R u121 Z2945 121) u123 123)⟩,⟨Z466,(R Z1550 u96 96),Z2398,(R Z3259 u123 123)⟩,⟨Z710,(R u100 Z1862 100),Z2593,Z3756⟩,⟨(R (R Z957 u20 20) u27 27),Z2045,Z2811,Z3974⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4140,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1280 121),Z2330,(R u121 Z2981 121)⟩,⟨Z496,(R Z1603 u96 96),Z2420,Z3322⟩,⟨Z777,(R u101 Z1895 101),Z2648,(R Z3903 u96 96)⟩,⟨(R (R u84 Z1037 84) u92 92),(R u57 Z2074 57),Z2849,Z4039⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4160,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u60 (R u28 Z1413 28) 60),Z2356,(R u121 Z3137 121)⟩,⟨Z525,(R Z1734 u36 36),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3501⟩,⟨Z804,(R u101 Z1937 101),(R u37 (R u21 Z2716 21) 37),Z3929⟩,⟨(R u21 Z1080 21),Z2156,Z2896,(R Z4072 u96 96)⟩⟩,⟨⟨Z387,Z1510,Z2376,Z3206⟩,⟨(R Z643 u5 5),(R Z1788 u36 36),(R u121 Z2516 121),Z3639⟩,⟨Z883,(R u101 Z1986 101),Z2777,Z3951⟩,⟨(R u21 Z1131 21),Z2201,(R u57 Z2922 57),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1220 84),(R u37 Z2284 37),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z474,Z1562,Z2404,Z3292⟩,⟨Z723,(R u100 Z1868 100),(R Z2615 u179 179),Z3820⟩,⟨(R u91 (R u84 Z970 84) 91),(R u100 Z2049 100),Z2815,Z3979⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1335 u92 92),Z2336,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z500,Z1659,Z2426,Z3328⟩,⟨Z784,(R u101 (R Z1904 u69 69) 101),Z2674,Z3909⟩,⟨(R (R u84 Z1041 84) u92 92),(R u121 Z2096 121),Z2856,Z4043⟩⟩,⟨⟨⟨Z284,Z4167,Z284,Z284⟩,(R u21 Z1458 21),Z2362,Z3158⟩,⟨(R u28 Z577 28),(R u100 Z1751 100),Z2471,Z3517⟩,⟨Z810,Z1957,(R u101 (R u85 Z2742 85) 101),Z3933⟩,⟨(R Z1102 u150 150),Z2166,Z2903,(R Z4077 u96 96)⟩⟩,⟨⟨Z404,Z1516,Z2382,Z3210⟩,⟨Z650,(R u100 Z1799 100),Z2553,Z3661⟩,⟨(R Z904 u20 20),(R u101 Z1996 101),Z2792,Z3956⟩,⟨(R u21 Z1144 21),(R (R Z2220 u75 75) u123 123),(R u57 Z2926 57),Z4096⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
