import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s2611505 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 15772074038) (lf 286727) (lf 286727)) (lf 95668720124038) (lf 44535523123217) (lf 3408153)) (node (node (lf 9961593105864873598982) (lf 16912449656) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 864788446912544912) (lf 68725718605909) (lf 3195211)) (node (lf 30238650327047) (lf 106115557187741) (lf 909419) (lf 98965710602256)) (node (lf 10671579287) (lf 11953832472922519257092) (lf 8121147447) (lf 327715))) (node (node (node (lf 2483200005) (lf 14227767363) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 6107619411) (lf 3162407)) (node (lf 1543675923) (lf 11363716799950764785684) (lf 121510733455517) (lf 3490139)) (node (lf 13745439023113) (lf 9298023808194401697964) (lf 1958095) (lf 98966247473176)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 2056411) (lf 14362632278))) (node (node (node (lf 10134560903) (lf 14362001480) (lf 10134560903) (lf 10134560903)) (lf 11611185293) (lf 8117540287063797563540) (lf 3277107)) (node (lf 29138736029701) (lf 12953510069) (lf 15101288607) (lf 3539303)) (node (lf 87421711769747) (lf 106115691372703) (lf 811059) (lf 10940022812)) (node (lf 106113677893777) (lf 1794253) (lf 8389599329) (lf 1597480))) (node (node (node (lf 79791760533807327459983364) (lf 15772336214) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745419407) (lf 119311441764505) (lf 3350935)) (node (lf 117108525670533) (lf 1548349) (lf 6510321697) (lf 3219847)) (node (lf 85837127663781805736230924) (lf 11806208975238779502624) (lf 9224480056518695862450) (lf 10940039198)) (node (lf 1351717) (lf 14832738501) (lf 3482023) (lf 117659824472116)))) (node (node (node (node (lf 1335429) (lf 13087801408) (lf 1335429) (lf 1335429)) (lf 1333091880732508168) (lf 12396644407632502292496) (lf 3244315)) (node (lf 927837190414786694) (lf 3557187603) (lf 68725987057749) (lf 3178833)) (node (lf 84023517438318590189256710) (lf 139100906021021) (lf 1958123) (lf 9664266256)) (node (lf 35736342749213) (lf 14295801989) (lf 2023639) (lf 12214255651))) (node (node (node (lf 10000375941) (lf 15033172035) (lf 10000375941) (lf 10000375941)) (lf 1532067) (lf 14295916691) (lf 3375401)) (node (lf 10403094675) (lf 9002857884217955877012) (lf 123709890928797) (lf 3408225)) (node (lf 1261025489527668744) (lf 35738356244511) (lf 1941681) (lf 13087473688)) (node (lf 53330676293657) (lf 1477224663142154308) (lf 8389615677) (lf 1335398))) (node (node (node (lf 11208351879) (lf 1925192) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 9003002018649834291348) (lf 3506485)) (node (lf 46731190509573) (lf 12886393012) (lf 1843407) (lf 3342703)) (node (lf 981886983952629915) (lf 12953575583) (lf 2056437) (lf 105563585773596)) (node (lf 123705863905425) (lf 1794243) (lf 211114555015232) (lf 15033172008))) (node (node (node (lf 9887797121270329483268) (lf 15033262176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941189333009) (lf 119311374647448) (lf 3178821)) (node (lf 1237015) (lf 68723570860085) (lf 15101304993) (lf 3391869)) (node (lf 8117288054694580748428) (lf 869299194305052832) (lf 8121131061) (lf 105563719991326)) (node (lf 10773132750418740527108) (lf 14832738445) (lf 3178761) (lf 15772057652)))) (node (node (node (node (lf 1597575) (lf 123158187999296) (lf 1597575) (lf 1597575)) (lf 483373) (lf 15101206733) (lf 3490079)) (node (lf 82209907429028706310520840) (lf 12550856883) (lf 68725718556749) (lf 3490133)) (node (lf 100615985488019) (lf 106115557073053) (lf 2072813) (lf 15771762704)) (node (lf 53328528793625) (lf 56630151028807) (lf 2056315) (lf 1597475))) (node (node (node (lf 13221666949) (lf 1925187) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 12544308438262509879364) (lf 3195179)) (node (lf 15944596496403) (lf 11437260579116744491030) (lf 139103053717709) (lf 3162467)) (node (lf 14563877013) (lf 34638576148511) (lf 958563) (lf 123155503644696)) (node (lf 88521357631633) (lf 647245) (lf 139104127525053) (lf 983075))) (node (node (node (lf 22541666164743) (lf 123159530176596) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 1540295949585891350) (lf 3473719)) (node (lf 86321931657363) (lf 4228358203) (lf 14698602655) (lf 3252619)) (node (lf 51129237069845) (lf 12819292335) (lf 2056439) (lf 116558702215196)) (node (lf 303139) (lf 5436448837) (lf 3195139) (lf 983080))) (node (node (node (lf 95118293082253) (lf 876646) (lf 95118293082253) (lf 95118293082253)) (lf 11215908654132681342992) (lf 12765696388745191374874) (lf 3162439)) (node (lf 30238650343447) (lf 68723839311925) (lf 15906414757) (lf 3211649)) (node (lf 8117414157133615890572) (lf 680003) (lf 2072821) (lf 116558836432926)) (node (lf 30239724216359) (lf 7449731143) (lf 3244301) (lf 12214362166)))) (node (node (node (node (lf 1089541) (lf 12885884992) (lf 1089541) (lf 1089541)) (lf 876603) (lf 1728595) (lf 3195173)) (node (lf 7674638247921714299016) (lf 29140480991253) (lf 123709890978005) (lf 3473751)) (node (lf 118209782145159) (lf 139100905971885) (lf 16980484301) (lf 86871619387416)) (node (lf 18143888220177) (lf 56629748359175) (lf 13946297033705294348346) (lf 1335368))) (node (node (node (lf 2617434119) (lf 1597560) (lf 2617434119) (lf 2617434119)) (lf 90673421238059478307602444) (lf 102762974726246480931749908) (lf 3391789)) (node (lf 46732801122323) (lf 11437512784544503480342) (lf 8265136760400524181660) (lf 3359079)) (node (lf 1269787) (lf 106115691405495) (lf 974899) (lf 10201530392)) (node (lf 123708011454623) (lf 876635) (lf 1139548160517701820) (lf 12080021544))) (node (node (node (lf 22541666230281) (lf 138552693194836) (lf 22541666230281) (lf 22541666230281)) (lf 91277957943850287122137102) (lf 16577667287) (lf 3309885)) (node (lf 117108525703317) (lf 12819341499) (lf 1761439) (lf 3506553)) (node (lf 51131384569877) (lf 1581121) (lf 2056403) (lf 10469859356)) (node (lf 1351843) (lf 5167947789) (lf 3293443) (lf 12080144436))) (node (node (node (lf 112711552966797) (lf 983147) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766673) (lf 16846119067) (lf 3457353)) (node (lf 47832447000599) (lf 68723570810925) (lf 13208400238163494748198) (lf 86871082516496)) (node (lf 10551816850933027127318) (lf 1728707) (lf 2007221) (lf 10604077086)) (node (lf 56627600613383) (lf 1958095) (lf 3178773) (lf 117659958689846))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214796342) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 53331750395977) (lf 3473689)) (node (lf 87420906365063) (lf 1466419) (lf 51133398294557) (lf 3244363)) (node (lf 47832447049751) (lf 139101174472891) (lf 876643) (lf 100065222246416)) (node (lf 7010483411371519295630) (lf 11953868503918561476612) (lf 7986798679) (lf 1335336))) (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 5839151123) (lf 3211559)) (node (lf 3422740499) (lf 11363716796102272647188) (lf 139103053766813) (lf 3293533)) (node (lf 1261025489527685140) (lf 9298010295745849426076) (lf 1958063) (lf 100065759117336)) (node (lf 53330676293661) (lf 113263053914246) (lf 2056379) (lf 15033172003))) (node (node (node (lf 11208302727) (lf 15033172040) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 9003002018649834406036) (lf 3309875)) (node (lf 46730922074117) (lf 12282405017) (lf 15101255887) (lf 3178861)) (node (lf 102815008792731) (lf 12953575607) (lf 679987) (lf 10469310492)) (node (lf 123705863938193) (lf 1925325) (lf 8389599297) (lf 589864))) (node (node (node (lf 84122371432583) (lf 14362280022) (lf 84122371432583) (lf 84122371432583)) (lf 16040452263) (lf 123709622509721) (lf 3375425)) (node (lf 117110136348821) (lf 35738222026805) (lf 6510223393) (lf 3309947)) (node (lf 86322065875085) (lf 12953575613) (lf 2007157) (lf 10603528222)) (node (lf 29140078370853) (lf 15906480325) (lf 3514795) (lf 123157382692916)))) (node (node (node (node (lf 1597573) (lf 12885491776) (lf 1597573) (lf 1597573)) (lf 1333091880732491784) (lf 15101206735) (lf 3391773)) (node (lf 927837191354310790) (lf 3691405331) (lf 53332555767837) (lf 3211601)) (node (lf 118207768879251) (lf 106115557138605) (lf 1925347) (lf 117657408552976)) (node (lf 53328528793629) (lf 954875284410613892) (lf 2023607) (lf 12215148598))) (node (node (node (lf 11074117765) (lf 15033983072) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 14430134419) (lf 3457321)) (node (lf 10403111059) (lf 1499191) (lf 139103322218701) (lf 3490145)) (node (lf 10268893321) (lf 35738356211759) (lf 1712305) (lf 10201137176)) (node (lf 53330676293649) (lf 1477220814650114056) (lf 8389369917) (lf 1925155))) (node (node (node (lf 13355901063) (lf 983112) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 1761367) (lf 3522869)) (node (lf 46732801187861) (lf 12215287960) (lf 15101190303) (lf 3482023)) (node (lf 981886983818403986) (lf 105015911309471) (lf 2007267) (lf 10469531676)) (node (lf 123708011454617) (lf 1925339) (lf 211114554818624) (lf 835624))) (node (node (node (lf 9887797121271134789636) (lf 15772418144) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 35737416605737) (lf 123159866687640) (lf 3227973)) (node (lf 30238247673875) (lf 68723570860061) (lf 1013430876934635680) (lf 3416479)) (node (lf 8117414157133615939732) (lf 1597507) (lf 8389566549) (lf 10603749406)) (node (lf 12148121765) (lf 8707854109071898083468) (lf 3211529) (lf 12080578612)))) (node (node (node (node (lf 1335443) (lf 12885737536) (lf 1335443) (lf 1335443)) (lf 876589) (lf 123709085556881) (lf 3522847)) (node (lf 82209907429036952849072140) (lf 12282388627) (lf 51132995575837) (lf 3539285)) (node (lf 118209782145171) (lf 139101174472877) (lf 1941709) (lf 9664659472)) (node (lf 35736342749201) (lf 43435608825863) (lf 8389615707) (lf 1335363))) (node (node (node (lf 1105927) (lf 1597547) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 12544200348022960848916) (lf 3244331)) (node (lf 29138736029715) (lf 11437512784544503578662) (lf 121510330736797) (lf 3228003)) (node (lf 14563942553) (lf 34638307647519) (lf 958547) (lf 10201382936)) (node (lf 106113677910173) (lf 745549) (lf 1139548161054703836) (lf 1335416))) (node (node (node (lf 40133852209159) (lf 14227914836) (lf 40133852209159) (lf 40133852209159)) (lf 3154436111) (lf 12618104419007622332438) (lf 3506487)) (node (lf 99516339626131) (lf 8254890043) (lf 1794207) (lf 3375481)) (node (lf 51129505521685) (lf 12819292319) (lf 2023651) (lf 117658213859356)) (node (lf 319523) (lf 6241787981) (lf 3227907) (lf 16912449576))) (node (node (node (lf 112710479126669) (lf 1925222) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783057) (lf 1810651) (lf 3342663)) (node (lf 47830836387863) (lf 35738221912093) (lf 1099008066618687652) (lf 3342721)) (node (lf 1302559) (lf 811075) (lf 16980549845) (lf 117658348077086)) (node (lf 56628003282983) (lf 5302181903) (lf 3211535) (lf 13087719478)))) (node (node (node (node (lf 1409359877) (lf 138551351017536) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609442) (lf 5839167571) (lf 3227941)) (node (lf 7674638256168252850316) (lf 33538661720085) (lf 139103322218715) (lf 3490135)) (node (lf 7895918115861830975622) (lf 139100905971869) (lf 1957999) (lf 10200834072)) (node (lf 35736342732825) (lf 56630687948871) (lf 2072827) (lf 14227767331))) (node (node (node (lf 4764917767) (lf 16912449603) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 12544308438262509764628) (lf 3522863)) (node (lf 15944596496389) (lf 93696104730988573316399126) (lf 9298167940976811278492) (lf 3408231)) (node (lf 32437673631771) (lf 106115691405471) (lf 1007715) (lf 138548666662936)) (node (lf 88521223381137) (lf 12175328519692063703106) (lf 1139544861982818492) (lf 12214255656))) (node (node (node (lf 40133852274697) (lf 123159664394326) (lf 40133852274697) (lf 40133852274697)) (lf 11879702695) (lf 14564384919) (lf 3326269)) (node (lf 117108257235077) (lf 12685107355) (lf 1695903) (lf 3539321)) (node (lf 85835946946058649289785356) (lf 4362592305) (lf 2056371) (lf 10469965852)) (node (lf 1368227) (lf 7315496973) (lf 3326211) (lf 13087703092))) (node (node (node (lf 774704907479523460) (lf 1925240) (lf 774704907479523460) (lf 774704907479523460)) (lf 12953460909) (lf 1810525) (lf 3490121)) (node (lf 30238650327059) (lf 68723570810909) (lf 13208400242012120989734) (lf 9663963152)) (node (lf 10551816850933027127310) (lf 1613893) (lf 16443416757) (lf 15771877406)) (node (lf 56628540203047) (lf 1695887) (lf 3211543) (lf 123157516910646))))) (node (node (node (node (node (lf 1106053) (lf 138550679928886) (lf 1106053) (lf 1106053)) (lf 1333091880732508196) (lf 44535388905489) (lf 3490073)) (node (lf 113809185431687) (lf 3691421747) (lf 68725718605853) (lf 3293515)) (node (lf 47832446984199) (lf 103916399665309) (lf 1007723) (lf 9664225296)) (node (lf 1318945) (lf 14295867589) (lf 7986798647) (lf 12080021539))) (node (node (node (lf 4630814725) (lf 14362001475) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 14430150867) (lf 3227943)) (node (lf 5570224147) (lf 11363716799950764670996) (lf 123709890928845) (lf 3342685)) (node (lf 1261021641035644936) (lf 1564735) (lf 16040714415) (lf 105563317338136)) (node (lf 35736342700049) (lf 44535120453701) (lf 2072701) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 835656) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 9002984002601856041108) (lf 3375413)) (node (lf 46732801155093) (lf 12953510041) (lf 1843415) (lf 3211631)) (node (lf 837756402579759250) (lf 106115691307167) (lf 111830139851395718072385586) (lf 98966515908636)) (node (lf 123708011454621) (lf 1695939) (lf 8389402689) (lf 14227767336))) (node (node (node (lf 84122371432581) (lf 138552827412566) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 123709622493337) (lf 3522881)) (node (lf 6641530511650192507012) (lf 35738222026781) (lf 1585320401323032608) (lf 3342715)) (node (lf 103914386186381) (lf 12953575601) (lf 8389599349) (lf 98966650126366)) (node (lf 29139809902597) (lf 13758931085) (lf 3547567) (lf 12080431156)))) (node (node (node (node (lf 1204359) (lf 116561118134336) (lf 1204359) (lf 1204359)) (lf 385069) (lf 123709085573265) (lf 3490077)) (node (lf 1187857) (lf 92484965266054652776169490) (lf 68725987057741) (lf 3375445)) (node (lf 118207768879239) (lf 106115557138589) (lf 2056427) (lf 123154966773776)) (node (lf 18144022437905) (lf 1630279) (lf 16577650871) (lf 12885426211))) (node (node (node (lf 13221601413) (lf 835651) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 1744981) (lf 3522857)) (node (lf 7748434236364146507923) (lf 34638307680279) (lf 123709890863261) (lf 3514795)) (node (lf 10805780629) (lf 35738356211743) (lf 130857723101360) (lf 116558433779736)) (node (lf 87045020344130017658339344) (lf 1477224663142154248) (lf 114852565098911132447113276) (lf 1335403))) (node (node (node (lf 13356032135) (lf 16912449608) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 1540295949585891398) (lf 3359031)) (node (lf 46732801122309) (lf 12886392984) (lf 1843359) (lf 3359091)) (node (lf 981886983952621714) (lf 12819325111) (lf 2007251) (lf 13087506460)) (node (lf 123708011454609) (lf 1053962173398220994) (lf 3162371) (lf 876584))) (node (node (node (lf 86321394720901) (lf 15033368672) (lf 86321394720901) (lf 86321394720901)) (lf 26941055115281) (lf 8255152219) (lf 3293509)) (node (lf 47830433718291) (lf 35738221977645) (lf 1859683) (lf 3383707)) (node (lf 8117414157133615939724) (lf 565315) (lf 8389566517) (lf 13087522846)) (node (lf 810742502000967812) (lf 5436465223) (lf 3326217) (lf 138550545711156)))) (node (node (node (node (lf 1597587) (lf 12885778496) (lf 1597587) (lf 1597587)) (lf 385059) (lf 14027432081) (lf 3211553)) (node (lf 82209907429036952849055752) (lf 1482805) (lf 68725718556701) (lf 3359063)) (node (lf 100615985488007) (lf 139101174472861) (lf 16980484301) (lf 138548129792016)) (node (lf 53328528793617) (lf 56630687899719) (lf 8389615675) (lf 1597603))) (node (node (node (lf 4764803079) (lf 1925315) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 12544308438262509879316) (lf 3309867)) (node (lf 46730922074131) (lf 11437512784544503578646) (lf 139103053717661) (lf 3309923)) (node (lf 14563877001) (lf 11732417495893935505438) (lf 958515) (lf 10201423896)) (node (lf 106113677910169) (lf 876621) (lf 1139548161054703804) (lf 16912449571))) (node (node (node (lf 22541666164741) (lf 15772319828) (lf 22541666164741) (lf 22541666164741)) (lf 4228243471) (lf 1540295949585793046) (lf 3522871)) (node (lf 117108525670547) (lf 4228341787) (lf 1761487) (lf 3408249)) (node (lf 51131384602653) (lf 12819226783) (lf 2023635) (lf 123155772080156)) (node (lf 417827) (lf 6241755205) (lf 3252619) (lf 100067638165556))) (node (node (node (lf 112711552868493) (lf 983142) (lf 112711552868493) (lf 112711552868493)) (lf 12953460911) (lf 14832853147) (lf 3375433)) (node (lf 30238247673863) (lf 68723839311901) (lf 13208400242012121219142) (lf 83572547584016)) (node (lf 34636696870935) (lf 1614019) (lf 16980549813) (lf 123155906297886)) (node (lf 30239321546759) (lf 1712335) (lf 3293455) (lf 12214403126)))) (node (node (node (node (lf 4630585349) (lf 589891) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 6107603027) (lf 3309861)) (node (lf 7674638256168252850312) (lf 11363464594523139899412) (lf 123709890977949) (lf 3539287)) (node (lf 1253401) (lf 139100905906333) (lf 1648378493627318350) (lf 10939990040)) (node (lf 53328528777241) (lf 56630687883271) (lf 16980599003) (lf 14228414548))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 121510330671253) (lf 3211569)) (node (lf 29139004497941) (lf 12819292339) (lf 15101288663) (lf 3457383)) (node (lf 50029859676187) (lf 12953575611) (lf 1007667) (lf 86871887822876)) (node (lf 106113677893785) (lf 1695949) (lf 1958079) (lf 12885426216))) (node (node (node (lf 40134926016521) (lf 14362132566) (lf 40134926016521) (lf 40134926016521)) (lf 12819243183) (lf 9076770979996205891734) (lf 3162431)) (node (lf 117110136316053) (lf 12819325083) (lf 1008926177661403294) (lf 3162491)) (node (lf 85837127663781805736280084) (lf 4362575921) (lf 1859795) (lf 138548935098396)) (node (lf 1466531) (lf 14027432133) (lf 3350935) (lf 12080185396))) (node (node (node (lf 918828891648401540) (lf 16912449643) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686289) (lf 53332555817045) (lf 3539273)) (node (lf 47830836371475) (lf 95509714830349899919622172) (lf 1925227) (lf 10939924496)) (node (lf 10551816850933027094542) (lf 46734412161093) (lf 8121147495) (lf 10604183582)) (node (lf 56628540137479) (lf 1712209) (lf 3277079) (lf 12214648886))))) (node (node (node (node (node (lf 1204357) (lf 12885450816) (lf 1204357) (lf 1204357)) (lf 1333088032240467976) (lf 53331750363153) (lf 3522841)) (node (lf 96217938927759) (lf 3959857203) (lf 53332555767885) (lf 3342667)) (node (lf 84022336846697872777953286) (lf 139100906021045) (lf 1941739) (lf 13087408144)) (node (lf 18144022470681) (lf 117111747289221) (lf 7986667575) (lf 12080930868))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 14698586323) (lf 3326247)) (node (lf 10134659219) (lf 103915996881045) (lf 139103322218709) (lf 3318163)) (node (lf 1261025489527685128) (lf 35738356244535) (lf 1958065) (lf 10201096216)) (node (lf 53328528744465) (lf 40136939708425) (lf 8389615709) (lf 835619))) (node (node (node (lf 10134610055) (lf 876616) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 9003002017000365523092) (lf 3391797)) (node (lf 29139004465157) (lf 12953493657) (lf 15101255839) (lf 3285391)) (node (lf 981871590655615122) (lf 12953575599) (lf 2023669) (lf 100066027552796)) (node (lf 106113677861009) (lf 1925327) (lf 8120967233) (lf 14362001448))) (node (node (node (lf 1155085) (lf 15033221216) (lf 1155085) (lf 1155085)) (lf 35737416622121) (lf 123159866687700) (lf 3547567)) (node (lf 7822230218758660702340) (lf 33539064504349) (lf 15101305049) (lf 3375485)) (node (lf 103914386137229) (lf 12953559217) (lf 8121131093) (lf 100066161770526)) (node (lf 10773096719422698307588) (lf 15906611405) (lf 3383707) (lf 12080472116)))) (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 368675) (lf 14027448465) (lf 3522845)) (node (lf 82209907356971112272592904) (lf 12282405043) (lf 68725987057693) (lf 3391829)) (node (lf 118209782161559) (lf 139101174472885) (lf 1639370194860736556) (lf 9664512016)) (node (lf 35736342749209) (lf 47834058006599) (lf 206716307161204) (lf 12886237248))) (node (node (node (lf 11074183301) (lf 1597542) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 51132995510293) (lf 3162411)) (node (lf 1220629) (lf 30239992635415) (lf 139103322218653) (lf 3539297)) (node (lf 10268876937) (lf 35738356146207) (lf 974965) (lf 117657945423896)) (node (lf 87046201075363972919820304) (lf 1477224663142137864) (lf 139105067049149) (lf 1925283))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 1540278906820018198) (lf 3408183)) (node (lf 83417800140907063963435012) (lf 12886376600) (lf 1794263) (lf 3391859)) (node (lf 1286173) (lf 105015642808479) (lf 2007219) (lf 10469572636)) (node (lf 1335331) (lf 1679437) (lf 3187075) (lf 1925160))) (node (node (node (lf 112709673787525) (lf 138553498501216) (lf 112709673787525) (lf 112709673787525)) (lf 35737416572945) (lf 8255135771) (lf 3342661)) (node (lf 17044108140551) (lf 35738221977629) (lf 13060772241828601151522) (lf 3178881)) (node (lf 8117414155484147122316) (lf 581699) (lf 7852433461) (lf 10603790366)) (node (lf 1368103) (lf 7449747535) (lf 3178765) (lf 105565330604086)))) (node (node (node (node (lf 873787397950718084) (lf 15772155968) (lf 873787397950718084) (lf 873787397950718084)) (lf 483375) (lf 15101206673) (lf 3178789)) (node (lf 7674566190327676371080) (lf 33538661834773) (lf 105181121531399715726917660) (lf 3408215)) (node (lf 118209782210711) (lf 103915996946589) (lf 16980484269) (lf 85772107743256)) (node (lf 53330676293663) (lf 47833655336967) (lf 8255135803) (lf 589859))) (node (node (node (lf 4764852231) (lf 983107) (lf 4764852231) (lf 4764852231)) (lf 3020201997) (lf 12544308434414017740820) (lf 3326251)) (node (lf 46731190509587) (lf 11437512780695877238806) (lf 139103053652125) (lf 3342691)) (node (lf 7969714099905612644488) (lf 11732412989545260630046) (lf 974931) (lf 15771828248)) (node (lf 106113677910161) (lf 745551) (lf 1139548161054572732) (lf 16912769148))) (node (node (node (lf 40134925950981) (lf 14228062292) (lf 40134925950981) (lf 40134925950981)) (lf 7449600047) (lf 12618104419007622332438) (lf 3178813)) (node (lf 86321931657349) (lf 8254873627) (lf 14430101663) (lf 3473785)) (node (lf 51129237020685) (lf 7084410014100092207262) (lf 2056419) (lf 10469818396)) (node (lf 811043) (lf 7315497029) (lf 3260675) (lf 105565196386356))) (node (node (node (lf 112711552835717) (lf 16912449638) (lf 112711552835717) (lf 112711552835717)) (lf 11879702673) (lf 1794203) (lf 3408201)) (node (lf 47830433718279) (lf 33538661785629) (lf 13208400242012121219110) (lf 85771570872336)) (node (lf 34636696838159) (lf 1630403) (lf 2007253) (lf 10604036126)) (node (lf 56628540153895) (lf 1695943) (lf 3522833) (lf 116560447045686)))) (node (node (node (node (lf 2483134469) (lf 1597512) (lf 2483134469) (lf 2483134469)) (lf 1417379) (lf 5704933395) (lf 3326245)) (node (lf 7674638256168252833928) (lf 11363716799950764785700) (lf 139103053766869) (lf 3391835)) (node (lf 18143619768341) (lf 7084401006900703232156) (lf 1648378493627121710) (lf 10200875032)) (node (lf 35736342732817) (lf 98530627489893313900199942) (lf 16980598971) (lf 14362001443))) (node (node (node (lf 9597689991) (lf 14227767368) (lf 9597689991) (lf 9597689991)) (lf 12684992677) (lf 9003002018649834406084) (lf 3326257)) (node (lf 46731190542357) (lf 9076653868811560468630) (lf 1843419) (lf 3506535)) (node (lf 10404369013426501148690) (lf 106115691372719) (lf 811091) (lf 10469269532)) (node (lf 123705863938201) (lf 1679555) (lf 137455464202430) (lf 548904))) (node (node (node (lf 40134926082057) (lf 14362173526) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 123709622509781) (lf 3211583)) (node (lf 99516339626117) (lf 9224227824150620029082) (lf 1843297) (lf 3187075)) (node (lf 85837127663781805736280076) (lf 4362477601) (lf 1859763) (lf 10603487262)) (node (lf 1859747) (lf 14832771277) (lf 3416479) (lf 116560312827956))) (node (node (node (lf 9961593105863934074886) (lf 16913358972) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12953460881) (lf 68725987057755) (lf 3162443)) (node (lf 47832446984211) (lf 106115557187765) (lf 893035) (lf 9664004112)) (node (lf 10805829783) (lf 46734143692805) (lf 8121147479) (lf 138549069316126)) (node (lf 88859811120685952352403462) (lf 53331750412361) (lf 3375385) (lf 12214689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11322ccc5050b31 0x106c2284883872a 0xcf41a3822c910b 0x115429b844e867b) (w 0x11562f38695089f 0x222609388878bfe 0x16e203ec3e500f9 0xa821f2c5bb0a92)) (q (w 0x1bb434a45b9818a 0x13e42a082b68b77 0x178c35e86531117 0x113c34c869b0bc2) (w 0x161c2f0c39503ee 0x223e376864c911b 0x48c15a88918bfe 0x1bac3744893850a))) (q (q (w 0x225607c81228dd3 0x167444bc5110b65 0x16ec2ff48998ae6 0x14e42a184509137) (w 0x11242a68440913b 0x40c14282b48883 0x15cc2cd85b28893 0x227e20d84348a9b)) (q (w 0xa82450c10308a5 0x3cc22748a3817a 0x229e28887ec914b 0x16ca454c30f0b69) (w 0xb1c3de48ab8aa2 0xcec1a2822c915b 0x182e375860a8677 0x110a457c59b0b6d)))) (q (q (q (w 0x1bb434648b181ba 0x6e440c46958d2a 0x1532459c86d0efa 0x203440d88b58a22) (w 0x1f1423287c8916f 0x22ee2ba88ae9173 0x1a5421b48bd861e 0x106c2b3844d117f)) (q (w 0x179c36685449183 0x1af436586988d9b 0x230e375868e8d33 0x23163de82c50f75) (w 0x4fa355c6ad0d55 0xa8a16bc46f05ae 0x16d2237c5df0c8e 0x15ec45845df8b36))) (q (q (w 0x23062bf88c09163 0x198a083c5fb020d 0x94c15945fb911e 0xa14151425584aa) (w 0xa9429a829c918f 0xa9628883e4853b 0x1a122f1c5e30c19 0x86c1dd86350d4e)) (q (w 0x23262b985b68c1b 0x232e2ba830f0b6d 0x10ce21985330875 0x10ee10d85dd0c6d) (w 0x1b5231bc0d9026d 0x110a466c6470dd6 0x15d42db48cf884a 0x167c11648d18636))))) (q (q (q (q (w 0x12d42b9844291a7 0x1ee416187ba91ab 0x2366375864691af 0x20e63d98839002d) (w 0x12dc46dc51507c9 0x237e356864891bb 0xd3411648e18d22 0x1a46356869091c7)) (q (w 0x23963f181cb0fad 0x239e42d81cb101d 0x10da35cc6ed0d71 0x18d410d46ed8a86) (w 0x15cc25388ae8c6b 0x234625788d091d3 0x1db63b0876d002d 0x195422b85e50d39))) (q (q (w 0x23ae2a182a088af 0x1bd20cbc1970e31 0x1b442e948ed80ba 0x23c6001863311df) (w 0xc1e18383190459 0xeec00188ef0d05 0x23ce142829e91df 0x19de34786eb0ced)) (q (w 0x8b247ac2850565 0x176a184c309063a 0x1ab434d45db8bba 0xe0247bc6530bbb) (w 0x19fc47cc5cf0cd2 0x32c21a48fb8776 0xda247ec56f0916 0x161c22448ff85c2)))) (q (q (q (w 0x168e2d1822c8893 0x222247bc8f7056d 0x1ab433d490181e6 0x181e2f286068cf7) (w 0xa481c0bf0e89 0x10d22e9c5d50ba6 0xda22eac2a30a86 0x143a12fc25f04b6)) (q (w 0xeec33f85cf0d86 0x18b62f2862c920b 0x5b232ac5e50ca9 0x179432549078286) (w 0x192e478821a8bcb 0xaca319c6330435 0x17c1d548f18a82 0x1a0e34183ba9213))) (q (q (w 0x8b217fc2ff0459 0x1802182c317060a 0xa8a323c6470dd6 0x19e2485c56f018a) (w 0x243630186798d96 0x10da481c0c51205 0x230c30046778cee 0x173c2e68002921f)) (q (w 0x244624584348b9f 0x180c315c6cb0c55 0xc47c85cc9227 0x23de47b84528b9b) (w 0x168a47cc3430b7d 0x243c09145a38a1a 0x1643854915886a 0x246607a8126922f)))))) (q (q (q (q (q (w 0xae2480c1911201 0x16fa48dc587065a 0x14e4158491d8b36 0x3cc3b342b18572) (w 0x247e32382a28573 0x114a490c285056d 0x30409449238a66 0x179c32682b6924b)) (q (w 0x1936038809a8bcf 0xa82493c3e7087d 0x14be297860511be 0x26a46fc90d024d) (w 0xe24220427d84fa 0x3540a080ac921b 0x23de2c388f6815b 0x222494c2db0641))) (q (q (w 0x115c15d408984c2 0xc2c17f42bb8b0e 0xc2e130808a85ff 0x82222bc9130251) (w 0x3c08d492b80be 0x125444f492d8026 0x10d2498c0bf125f 0x1408d4933892a)) (q (w 0xc440b74935800e 0x1de1108077029a 0x1634089842b08b9 0x221434a843482df) (w 0x17c02c87088443 0x24c62b58930926f 0x24e6187887f05fd 0xc0618083110459)))) (q (q (q (w 0x13e249dc37b09e5 0x1a54229493d8a7e 0x106c2c18395113e 0x1ab435f84f88d2b) (w 0x114c15d869b0a82 0x1b2c35e42bb8b06 0x10e647084388d37 0x113c35ec5bb0da5)) (q (w 0x24fe0a182de8d97 0x21624a0c14302d5 0x16d24a1c5650ace 0x176c00149458a22) (w 0x15242a388f88bb7 0x252634b844c928f 0x238a347c68f0dd6 0x144c29648e386a2))) (q (q (w 0x253628884f29297 0x199233bc6770755 0xe541d546658cce 0x25462d185be929f) (w 0x110a497c565125d 0xc0c1164953894e 0x15c42da49558626 0x15bc065893292af)) (q (w 0x874112832292b3 0x88620d822092b7 0x13ca309c6670c25 0x257e2d9895d8aae) (w 0x25863bb81030ff9 0xc2a016c02d00f9 0x124044407d8092 0xc2e1bb83a28113))))) (q (q (q (q (w 0x8021bbc3750715 0x7640f6420183b6 0xe2e27f850e83db 0xa320ffc1d303fd) (w 0xdb41c1428d83aa 0xe061b683808707 0xe821cfc36f073d 0x140428f43a186de)) (q (w 0x1406280851c8747 0x79a277c50309dd 0x7440f441e783a2 0x143e2b488c683d3) (w 0x246a28ec5831105 0x15c44af451f8206 0x231e2b589329107 0xa03bc3c100ed))) (q (q (w 0x174400145d98bb2 0xe2eb80028ba3 0x86a2ebc62f0435 0x18e411c421b8c62) (w 0x96631d82588473 0xa32317c6410519 0x19fc1dd428d8c86 0x18e634083ba8c63)) (q (w 0xeea31dc6850775 0x1a7c23843bb8d0e 0x11c635084708c83 0x13ba321c6b309dd) (w 0x1ad4277467f8d6e 0x13be35884ee8d03 0x16622a2c6cf0a89 0x1b8c2cc46858dca)))) (q (q (q (w 0x166636e85988d0f 0x190211cc6eb0471 0x1bac2a246418dd6 0x181635686048a8b) (w 0x11c2308c6ad0c21 0x199c30744718d5a 0x17de33385f68c1f 0x197212cc66704b1)) (q (w 0x1b7c310465d8dbe 0x199e36f86708c43 0x18c22ebc6df0bad 0x1b7c27746318dbe) (w 0x166636f859889df 0x174230cc6e10c31 0x1b8410d45d18dc2 0x18e637086388437))) (q (q (w 0x189230dc6d10c35 0x1b4433546258da2 0x190e36886428cd7 0x17d2001c6c70005) (w 0x1a9c33645f58d4e 0x19c635386a28cdb 0x18ea2ecc6a70bb1 0x198430f463b8d4e)) (q (w 0x189e33086268c3f 0x196a2f6c6610bd9 0x198431f465b8cc2 0x198641a80168c7f) (w 0x5a1e2c3c5002d 0xdd400b437986f2 0x1a7e3c8801686eb 0x5a350c833002d))))))) (q (q (q (q (q (q (w 0xefc00b436b86d6 0xf261e48016877f 0x5a351c7c1002d 0x208c00b46a7903e) (w 0x1ac640480168d5b 0x5a359c83d002d 0x1fcc00b46b5904e 0x1b1e41780168d6f)) (q (w 0x5a367c729002d 0x1f6c00b46d19056 0x1b7e38380168dbb 0xf3200bc74d002d) (w 0x1e541e64015802a 0x2e00583cc8dc3 0x1b82008c0110799 0x1ebc33043cd8f5e))) (q (q (w 0x1a7e0e7869e8cc3 0xdaa350c7ad0d41 0x75c33f436b8f26 0x1a060eb86808cff) (w 0x190a277c1d709dd 0x1e0c351464383ae 0x1a9e3cc86a68d47 0x1ac2356c79d0d59)) (q (w 0x1edc35946b18f1e 0x1ad63d086b48d67 0x1b1a35bc78b0d6d 0x1c7436746c78f52) (w 0x1b463d286d08d9f 0x1b7a36ec7870db9 0x1d0400b46df8dfa 0x1e0038076802f)))) (q (q (q (w 0xcb422485fb06c1 0xa24143864a80ef 0xa7415081e50bf7 0x4400a88388dc3) (w 0xad2371c87b0016 0x2562372c32d0206 0x1a3e1ca841b0d1e 0x1bae25f84c90021)) (q (w 0x1f9237ec8cd0541 0x174a383c7dd072a 0x11442278423072e 0x1d362bf88848e53) (w 0x1da347c5830d1d 0x1074477407785de 0x243c2194791883e 0x2fc3d7c1290f2b))) (q (q (w 0x1bb415047c18916 0x234a376c8d91186 0x8f61f285b7047a 0x1f6e0f981f90c95) (w 0x9e613c82730459 0x4a2075c0eb0ba5 0xf9c25c47f38176 0x74c0e882048973)) (q (w 0x207e16088029013 0x10c2411c62b0dad 0x7fc102482788fa 0xd0c1a487669057) (w 0x20ce26786e2905f 0x20d62c4891d07f2 0x10d42a185370569 0x18042ff88c3111e))))) (q (q (q (q (w 0x16da41ec0f10246 0x3c409348d38b3e 0x246e0fb84f891df 0x2c00880150d61) (w 0x257e0fa82b69267 0x3aa4b1c34906d1 0x17c09340eb81ea 0x7040d986f892cb)) (q (w 0xdc41b6843092cf 0x25ae28b85de92d3 0xa3c166496d867a 0x6cc4b1496f8552) (w 0x1a26318868892e3 0x25ce0e981d1040d 0x13e24b1c1b712c5 0x30c09449758076))) (q (q (w 0xc343ae497780aa 0xe44ba4979861e 0x25d629b858e8073 0x49c4bdc6070db5) (w 0x13643bf497d8b1e 0x260602f820692ff 0x15d4154855b0b6d 0x261621284469307)) (q (w 0xeb24c3c05f0759 0x17c094498987fe 0x246602889189317 0x10d24c6c021040d) (w 0x1b62052c0b5014a 0x1edc49c40b58cf6 0x205c4994939861e 0x171c2e0881a9267)))) (q (q (q (w 0x264607882b6931f 0x264e22283e10975 0x1b5e2c7869b0dad 0xc662ba831912d5) (w 0xafa4b5c3750889 0x9ac31a499583de 0x4435a426784ce 0x265e43080150016)) (q (w 0x266625b84a30dc5 0x9ec13a833d12a1 0x266e0fb820692a3 0x6de13f81b706d1) (w 0x1b024cec59f0b69 0x2244158499f8caa 0x107441349a1824e 0x8244898126904f))) (q (q (w 0x9ec13a822c9227 0x26962c2891a9347 0x16fa360c6070d81 0x12c42a649a78a46) (w 0x21c04d49a98a2a 0xd542df427784ee 0x10f415443558a46 0x26ae4b48820887b)) (q (w 0x161419581fb0565 0x26be0fe82b6935b 0x26c61f783ed09e9 0x20724d9c6c50745) (w 0x26d61b7836d0752 0x225a4dbc58b1239 0x26ee2ce89b98ae2 0x11124dec0450615)))))) (q (q (q (q (q (w 0x17043e949bf8aee 0x21e04381829383 0x11744e1c3f70615 0x271e28885de938b) (w 0x1d324e4c575061e 0x17043e849cb8206 0x24f649e851c939b 0x1172278c4f1088d)) (q (w 0xff429649cf884a 0xc5425a88ae93a3 0x3b407b85da93a7 0x275634183bb0e52) (w 0x233a34cc69909f1 0x96c10048cf88be 0x275e33a83ac84b7 0x273a4ecc4a707c9))) (q (q (w 0x6040b449db8232 0x754159417f82fe 0x3e4229418183a6 0x1640c688ee93bb) (w 0x9fc0a187050ed6 0x23be41887931346 0x110a4efc88f0da5 0x1f024f0c43f0062)) (q (w 0x1e5409147c1833a 0x1e5605f819d0916 0x278e244856b12d1 0x10ca4f2c0bd0245) (w 0xdaa4f3c0bf0916 0xdbc4ee40a98152 0xa824f4c58706e2 0x32c47e89eb91c2)))) (q (q (q (w 0x36c05449ed8ad2 0x36e2bb84428153 0x1f62458c4651161 0x1b4c2c749ef858e) (w 0x225a4f9c5bb13e3 0x22824fac47508f2 0x201a450c37106de 0x171c41449f78b8e)) (q (w 0x13c1d549f9900e 0x16ca4fdc36d06de 0x166c4dc49fd8ae2 0x28062e1883b13ff) (w 0x1b542c74a03900e 0x25a4503c8c3140b 0x52505c5671413 0x12ac26681470992))) (q (q (w 0x20c42e1883b095e 0x283e2628824941b 0x284600a800b06d5 0x201c4fc8a0d1405) (w 0x129c41049f988ee 0x280e2b285671076 0xa824a2c5711289 0x11ec5044a138196)) (q (w 0x28262c088210ace 0x163a50ac44d1049 0xdbc2264a178b02 0x170441d4a1986e2) (w 0x6d40a34a1b9052 0x2d42c74a1d837a 0x4dc40e80b593f6 0xdbc1d549fb943a))))) (q (q (q (q (w 0x13c40e8a1f86da 0x288e36c867b1443 0x1c1440e805d143d 0x19ec5118137038e) (w 0x16042c787bf0db2 0x71e05587d90ad2 0xdaa511c4c51051 0x15dc2228389038e)) (q (w 0x282421282c70152 0x4da0e3c9f90fe2 0x1dac07481b51442 0x16ec33d88a108a6) (w 0xdc41b786d30db2 0x163c510c0a90b02 0x15a42c081c7104a 0x1fc450482c70fb2))) (q (q (w 0x16ec22641c793f2 0x20942c786d3144b 0x1f642b481c708c2 0xdc41b78a09058e) (w 0x71e4fc87f10b02 0xdc41b784611429 0x282636985bb0b02 0x16ec2c0836f1429)) (q (w 0xf9250ac3710da6 0x28a62888a27862a 0x122c41d8a2b8e96 0x2854231882913c6) (w 0x230c50489ab1042 0x109406d4a098daa 0x28240548a21104a 0xadc0fb882c8153)))) (q (q (q (w 0x1d2a06dc58101d2 0x27ec3b580cb0282 0xdb41b888a1086e 0xdbc48d41418b02) (w 0xc542db476b86e6 0x23f441d874b0ae2 0xdc4262882913c6 0x36c0a088250b22)) (q (w 0x1f643df82850a8a 0x16041b98371058e 0x1b4c2dd86db0caa 0x71c05488211412) (w 0x1b5446187f108ee 0x2bc21b40db93f2 0x230c054882101b6 0x1fc41b683710daa))) (q (q (w 0x1fc2054c1c713f2 0x2302054c0a9142e 0x20ea06dc36d06de 0x27ba0a0c5c1117a) (w 0x2a64fc80a90ad2 0x20ec1878563138d 0x27cc4ee41c78aca 0x20a42628545904a)) (q (w 0x16041b8836f0b82 0x1fc40548727038e 0x5220e3c9c91076 0xb6c18a895506aa) (w 0x15c42cd8589138e 0x20c43c985c11076 0x151423b8a230293 0x1c9c2c0837106de)))))))) (q (q (q (q (q (q (q (w 0x1f642b487f10152 0x12c42db41c7838e 0x166c46848a185b6 0x71c05482cc9237) (w 0x71e2b989528153 0xb362538573112d 0x11721aac59b06a9 0x161c22943f787ee)) (q (w 0x236a44bc37106de 0x10e415048db8956 0xdb41b8856f0196 0xf8422244398916) (w 0x264c22149538886 0x271e2c2876a9327 0x27a24f1c4a50881 0x2a441b48bf917e))) (q (q (w 0x27e625a8a288153 0xdc42b780c5086d 0x11ec4d549fb86da 0xa142b682a0942b) (w 0x167c23c814a9443 0x28b617d82a088f3 0x25a423d848b1455 0x170441d85671186)) (q (w 0x52623a81489457 0xc5414289ed0e95 0x50415287d905c2 0xdc42e0883b0292) (w 0x287431b81468293 0x118422e804508ee 0x524410842509b2 0x27dc086800d0b12)))) (q (q (q (w 0x1163f888370152 0x171c4038a2b1291 0x20942c0837106de 0x22840084149906e) (w 0x18de23b84db0296 0x20ec2b9859b13a6 0x20c42e385c1100e 0x18da450c821001a)) (q (w 0x22ba31bc59b001a 0x5140a382db08ea 0x170441d857313a6 0x22842e38807028b) (w 0x3402281491042 0x1163f888370152 0x51441d89d30c6d 0x15dc00688310b82))) (q (q (w 0x25a423d88ae828b 0x1a5c3a588c3062a 0xdb407c89e90f2a 0x5262e0883b0ace) (w 0x22bc23a84d50021 0x20ec18a883111ba 0x5260a488250b82 0x16dc2da84750971)) (q (w 0x1a4c307815d05c2 0x279c0ce848b017e 0xdb40a4874b08f2 0x20ec26f800d0272) (w 0x20ec2b888210b82 0x4e639381450b82 0x27da0a2c8c31429 0x20dc05480450272))))) (q (q (q (q (w 0x27d40a540458fe2 0x129c23c85b705b6 0x20a4054800d0ae6 0x2fc45f4139808a) (w 0x27ba0a4c36d06e2 0x52439380db0196 0x283206dc74b0ace 0x11dc0a5414988ea)) (q (w 0x15d42db800d05b6 0x3423c80cb0fb2 0x1d2c06d88070292 0x208446088291042) (w 0x2a41b6836f0272 0x36e02287f1106e 0x36c09cc4af13fd 0x28a206dc0451052))) (q (q (w 0x1145114149895e 0xa8206dc0db104a 0x170c41d414b850a 0x2d223ac83701b6) (w 0xbec3a540b58b02 0x208414282a101b2 0x2bc16384370fb2 0x11e61b68371026e)) (q (w 0x3a408688971049 0x119450a8a088973 0x230c2dd84b908f2 0x1b6c36a86d30bca) (w 0x72c2b285810b1e 0x2d640e8565016a 0x1a7430388ef0f7d 0xdc41b789dd06d2)))) (q (q (q (w 0x283c16e82db0b02 0x11dc0a342db829a 0x71423b82da828f 0x1c9c00684cd028e) (w 0x20ec23a8807016a 0x2a4022882901b6 0x5aa022c7f1106e 0xb32054c1c5061a)) (q (w 0x170c41d80b58b36 0x144423d89fc81b7 0x170c41d859b1416 0x1fc42c080db1042) (w 0x1f64054874a81b7 0x27ec23d80af017e 0xdb41b889ab086e 0x117c2a240a99042))) (q (q (w 0x51e2c0837106de 0x1140a38a070151 0x36c40387f10b02 0x20ec45e87d8808b) (w 0x1142b285691406 0x2822022c0db100e 0x20842b386d5028a 0x20842b38a168153)) (q (w 0x2802054c4650152 0x1c9c054880709ce 0x13aa022c7f1008a 0xff439387050392) (w 0x287c4da805f00ba 0x271c35f867b103a 0x1143f8882d0f7e 0x160436b876a808b)))))) (q (q (q (q (q (w 0x36e0088a108153 0x2a641680a90f7d 0x1fc20a2c5111339 0x1160228a030152) (w 0x14b2054c83101b5 0x159c2c740db84ba 0x5ae2cd8944828f 0x2a212ec9eb086d)) (q (w 0x15642d942db8992 0x116022883685bb 0x27fa23ac2f1053d 0x1cc04f447988f6) (w 0xa922a2c4150973 0xc6c4a246378636 0xb844a246bf8b36 0x1c161fa852c8daf))) (q (q (w 0x1e4c2d8895504ea 0x2a40b585211062 0x201c41d849f0962 0x11441485c70b82) (w 0x5ac41d40a9906e 0x20dc02288290b82 0x1f6414284388ed7 0xb8418a830f0e96)) (q (w 0x1704403883b0ed6 0x11441487f10b8e 0x2a60548821106e 0x10e641b80451435) (w 0x1d2c4f688b51041 0xa143b582e1062a 0x171c40381410fb2 0x20dc022882906e2)))) (q (q (q (w 0x11621c80a90fe2 0x201a054c577087d 0x50602285c7058a 0x10e62538573087d) (w 0xb6a3a5c4a70a99 0x166c2d984ab0936 0x170c41d85110ae2 0x11441b82c5100e)) (q (w 0x9040f642db9052 0x20dc0a082da8ed7 0x162c1a982be8283 0x1e5618d82a885b7) (w 0x1ab23f8c89d056d 0x2154008800b002a 0x34406b86ac900f 0x12b4039816881a3))) (q (q (w 0xc9c050864a903b 0x192e15989ad056e 0x65a410c31b0e91 0x3342ed41978352) (w 0x54367482d8172 0x225e39b800b0022 0x163a450c8e3136d 0x227415a48b58ad2)) (q (w 0x223c07c8587117b 0xb6411648bf8b76 0x23062db85b3048a 0xa82477c18713c9) (w 0x257c0f345fb8bf6 0x18cc2ec861b020a 0x894190461b8c6a 0x75423a4321843a))))) (q (q (q (q (w 0x163a23ac56d03a2 0x24024a4c12312f6 0x2602480c05f072a 0x1e324afc1d103a6) (w 0x170c3d849698b86 0x25ee4bd81289303 0x22824b4c9690f69 0x73c2e187b50a46)) (q (w 0x1e3410e87b10f56 0x72404e499d8582 0x14443da409d882e 0xc1c4b449ab8aca) (w 0x1ec43d581cf05fe 0x1640944969933a 0x54005869e933b 0x126c26489ad8dd6))) (q (q (w 0x1e8c3da88bb0956 0x1ec43d585c70b86 0xb043c6496992d2 0x14542ef496992d2) (w 0x194434d84f6936b 0x1a6e4ef82b68ca3 0x26de0ea81d30b1e 0x147c4e3c4cd0ebd)) (q (w 0x274e0e98629111e 0x2c00880150d3d 0xfec1f484730d3f 0x105c04e809f09d6) (w 0x99413786fb0392 0x274c4b98809009e 0xb1c3c0878d0f56 0x25a43c484c50f3e)))) (q (q (q (w 0x26dc08189c6813b 0x1e7c4b487890b02 0x11943cd856708c6 0x1e7a04ec09d0f62) (w 0x74c26282b701f2 0x1e7a1fdc58103aa 0x66c05f8895098a 0x18142cd88d10e7e)) (q (w 0x27438d83fb0ca6 0x153237dc9690f12 0x1e6c253858f1356 0xfec44786d30df6) (w 0x1e2404e871b0b02 0x257c3c043fb92d2 0x16042c786db0c5a 0x1e6a37dc9690f12))) (q (q (w 0x1e5c37d856711d2 0x1e34187809d0e36 0x251204ec7b107f6 0x171c3c683fb861e) (w 0x166c3d8809d0f46 0x1bee07c89b6813b 0x1ed244ac489113d 0x1bea474c09d1302)) (q (w 0x15944b487890b02 0x1bee04e87b50f62 0x1e8a4c0c1990251 0x159450b49ab898a) (w 0x25a43c4809d0f6a 0x18fc13849b78f62 0x1641f8839f0ce6 0x20244b984f709f2))))))) (q (q (q (q (q (q (w 0x1b6c369862d0d72 0x75c00081d3136e 0x1bec2c08215041e 0x23a43c682c70e36) (w 0x1e9c3c089690f12 0x208c2c740018f62 0x1c6c000895f041f 0x1e242c08781058e)) (q (w 0x1ed43d8856512d2 0x6474878d013a 0x276192826506d1 0x195431681811012) (w 0x1ec43c0858f0db6 0x6f400087850ada 0xb143c442158f1a 0xb8417d873f042a))) (q (q (w 0x74423a829f0f1a 0x43c2856d11b2 0x257c3cb421583aa 0x1ec42c786db0c5a) (w 0x1e0400087850ada 0x1ec210ac2150e36 0x1b540008785116a 0xb143c64215842a)) (q (w 0x16444dc87b4873f 0x854062843508f6 0x15bc0eb81d50d9a 0x11d620d80010f0a) (w 0xda43c483250301 0x1e3439f81bd058a 0x994170835d0196 0x1794404829f0546)))) (q (q (q (w 0x7440a386db0c5a 0x1e142b781d5111e 0x11d623a871b0002 0x1e0231fc6d7053d) (w 0x5aa23ac7b108ea 0x11d4322829f05c2 0x8543da81d103aa 0x11d600087850ade)) (q (w 0x15bc0e881d50c7d 0x1b342c880010f0a 0x11d4349868d0bca 0x8543da81d703aa) (w 0x43c2856f0836 0x16dc25a873e83af 0xa7c15182e1017a 0x18fe2ac844688eb))) (q (q (w 0x1e143d88569041d 0x236450246fb8002 0xda4170829f0f2f 0x15a40e881d5036a) (w 0xc9400087850f62 0x1e9c1ad878c8f4f 0x20243c0435b84ca 0x1d7c0c086fb06b6)) (q (w 0x7540e982b70206 0x74e29189548303 0x27c20c0c1810e35 0x1ec42b48181111e) (w 0xe7a0c0c0010f0a 0x6043c4871b0b8e 0xfd4275435b8f62 0x26b237dc1cb073f))))) (q (q (q (q (w 0xfe428c84bf0f56 0x22bc2a682451142 0x129c2b987ab039e 0x8543da835b0f46) (w 0x6043c481d70f36 0x1e142b487968303 0x166c23a87b10002 0x15cc0e881d50302)) (q (w 0x8543da81d70f36 0x43c287b10ad2 0x75e47084348303 0x6060c0857f0f61) (w 0x26d410ac7ab0d3d 0x148c29084cf12aa 0x1e7c3d581cf123a 0x1e342c4896d0302))) (q (q (w 0x1e7c3d581cf0b8e 0x25121adc7b10302 0x25d447e4475862a 0x192446c86910daa) (w 0x7440ea80cb0546 0x43c287b10ad2 0x74618a88dc8003 0x255419e85231239)) (q (w 0x16243d581cf0626 0x1e6a0e7c1810f3e 0x73c1ad85730002 0x135410a81d10e7e) (w 0x1e7c2e3878d099e 0x26ac3da87b10302 0x26aa000c1810f3e 0x1e7c00087b10b82)))) (q (q (q (w 0x50439340018302 0x6061b986808283 0x19fa0e7c3730c85 0xdcc27741d586e6) (w 0xd6e13f8962842b 0x5121b9c57f028d 0x16344ed41458ae2 0x190e0e1881c89df)) (q (w 0x1b9233fc49f1131 0x62403b46818b0e 0x1a7e2c389dc80ef 0x1fc2372c56f0dd9) (w 0x121c1dd46ed8b0e 0x1564278471b88fa 0x12d42db83e51306 0x1caa278c0e30636))) (q (q (w 0x22d2393c93711da 0x173237ec5690dfa 0x238414e45cd8002 0x16d423d82e1086a) (w 0xf8c1f2473f8b66 0x223c2dd86ec87c7 0x93447884f68ddb 0x160c43a424d849e)) (q (w 0xe5427a475f8afe 0x1e1607c81248f03 0x1e262cd858b0ac1 0x1cec3c6c2c31009) (w 0x3b422847978fda 0x160c1ca84528f37 0xeec240843088a7 0x42ed85cd0f3f)))))) (q (q (q (q (q (w 0x173c2fc80ce8f47 0x8c40f440cf8002 0x1e9e13684088bf3 0xdca3d5c6ed0da5) (w 0x1cf235ec74d0d7a 0x1bda3a6c6f90342 0x1bde3a6818b032a 0x4400580150dbd)) (q (w 0x117c21c474d8e22 0x1ed607984508f63 0x16e23f8c6730741 0x157422345b9850e) (w 0x63c093454b8a96 0x4370480981e6 0x1f6e00087da8dc3 0xa2e7c0010b9d))) (q (q (w 0x42e840038002 0x1e4600087908ba3 0x174a2edc0010bb5 0x42ec45d38002) (w 0x18d600086348bb3 0x18ca21dc0010875 0x42eb46338002 0x86e000821a8baf)) (q (w 0x1832394c0010e51 0x4133460d8002 0x3ae00080ea84cf 0x192a40ec00113a9) (w 0x42fd464b8002 0x20b6000882c8bf7 0x218a000c0010c35 0x17a230dc73908c2)))) (q (q (q (w 0x4436845e98b9e 0x226643580150016 0xda246ec5db0775 0x150427b48e18382) (w 0x1b4c32a86b9056e 0xf841f148e98db6 0x74e0e9891c87c7 0x916123824502e1)) (q (w 0xe541cb882d03a9 0x41e2e88106848f 0x87610e8225063d 0x284a067c0a1019d) (w 0x2372112c56f05de 0x32405b88ed86fa 0x106c2b2892f0862 0xb7a05bc397071e))) (q (q (w 0xad216fc5570abe 0xad6142858701f2 0x1b542f288c30ba9 0x14344ab43978db6) (w 0x73c34145d58a0e 0x14342ba85b491e3 0x272c3bd49378a0e 0xaee08182ba92af)) (q (w 0x208e2c788230411 0xac24afc1f711e9 0x24ea4b1c1f701e2 0x19ec10583af03c2) (w 0x163c36d86d90c5a 0x142c28385691277 0x142c283893a92d3 0x21ec02e84071277))))) (q (q (q (q (w 0x21fc49c85b492db 0x25a449d87e90aca 0x16d628382270a1a 0x15a443f88a90fd1) (w 0x22a6283850d0aca 0x212249dc18d024d 0x3143f4496992da 0xb141608437112e)) (q (w 0x7dc0fc88010f22 0x1b5431688c30412 0x163c20084050db6 0xddc02e80190b6a) (w 0x20c427e837b1092 0xf2c1e3874d0f9e 0x2154454857d0786 0x174107820a8033))) (q (q (w 0x83e27981e11092 0x1f3c28585070032 0xf0c1e583c70e9a 0x83a00cc8a90afa) (w 0x1d34285850704ca 0xf0c1e583c704fe 0x1982107c87b1152 0x265c22f84ef02de)) (q (w 0x7dc1c683951002 0x18b433d82090756 0xf0c2c786db0db2 0x1742be83cb078e) (w 0x25a41c4886b1092 0x22a400c820f06f6 0x9fc3a687cf04ca 0x15f41e183cb078e)))) (q (q (q (w 0x314092401990f6 0x142428685be82df 0x661b280190a8e 0x2002107c6070249) (w 0x162c266886112ae 0x142428685bf0b12 0xf0e0fb820886cb 0x89c43f8939126d)) (q (w 0x10162b188a88803 0x21ca277c1cd09d5 0x176c3f840198032 0xc6018837689fb) (w 0x21aa2b1c0ff08a1 0x15cc2d945b58b8e 0x21ea330c5070a1a 0x10943d8474d8b8e))) (q (q (w 0x15cc21289e08f63 0xa243ed47f1894e 0xe5449e4831850e 0x17a62f480609153) (w 0x22a249bc5c7102d 0x162c430880103ee 0x142428685bf0b12 0x643a688169273)) (q (w 0x2024266877a8e9b 0x218400c881700be 0x1dea49ec607098a 0x162c2668801065a) (w 0x142428683250b7e 0x1dec081888c92af 0x16fc2c584cd1002 0x131443085090a1a))))))))) (q (q (q (q (q (q (q (q (w 0xd5e266835692d3 0x25b600c822b044e 0x21542bb82bd0ac1 0x143422684190836) (w 0x129c27542bd8a16 0x21542e1846510fe 0xaf42dd86d306e6 0x205c0e4896d0b16)) (q (w 0x25a41ca85830032 0xaf643984c510c2 0x21542e182cd10fd 0x1cdc49e86db06e6) (w 0xa042958849057a 0x89c28682230f9e 0x13144308019102e 0x6643d874d10d6))) (q (q (w 0x88e22e89bd026d 0x22a2140c7db0409 0x114a15ec5bb0d72 0x78414e42cd8b76) (w 0x14342c588f88a17 0x258c3bd452b8a12 0x212449c83250692 0x1b4c32a85bb0d72)) (q (w 0x15f4202858f0db6 0x14ac40087cf10f6 0xbc0f6440590e6 0x1cdc2028816805f) (w 0x1d363378382880b 0x1022454c7db09f1 0x44405644098d12 0x1c42056c4290526)))) (q (q (q (w 0x6a40d2886b082e 0x10142e1887a8d13 0xb84332836091f3 0x21541b985d50db6) (w 0x255c262874b10c2 0x21ec20b871104de 0x1a243e788f910fe 0x141c284852d080a)) (q (w 0x10142da87370032 0x7d42e9440590f6 0x3dc2ed45b58c66 0x129c330468981da) (w 0x14342c485be8cc3 0xd4c26e47378a12 0xf1c284850d0b7e 0x21ca1e3c58b0796))) (q (q (w 0x1c4402e83ad072a 0x14b41fe84171092 0x6600c85070a12 0x24321e5c4af144d) (w 0x170c43f450781c2 0xd5c16184048a13 0xdcc36985bb06ca 0x8ac113866110aa)) (q (w 0x21ec435850910f6 0x89e20282c7102e 0xc941a484490ef5 0x19ec00c87ce8457) (w 0x198442a83730db2 0x21ec40b850910f6 0x40c15b401990d6 0x1334439877b03ee))))) (q (q (q (q (w 0x2004142887b0afe 0x1b4c50b43578a56 0x21ec2b48357111e 0x643e7852b1002) (w 0x6643582270fd2 0x21ac00c84c510c1 0x89e29d84f68033 0x6422584df078d)) (q (w 0x21ec49b801886af 0xd942e0840086cb 0xf1e43d80190fd2 0x8ac43989391091) (w 0x16ec36d86550afe 0x285c3e786d30d72 0x200443d83c70ad2 0x13da115c36506ae))) (q (q (w 0x26521abc25104ae 0x18b414f82050506 0xd8c2ea43c78bca 0x642e0873710fe) (w 0x21ec1b2822b10c2 0x8ae06685d28033 0xe8401a803d0411 0x113401d80ce807b)) (q (w 0x16ec20d857f0d7a 0xd8e0a083730da6 0x1cf21b2c5cd0861 0x1b32200c74705b6) (w 0x86628282190c5e 0x101633783810f3d 0x125a284c46d0d99 0x1a9401e850d876e)))) (q (q (q (w 0x140c10c403d8ce6 0x2014160881a8433 0x175618788208a57 0x18be3a382c10e91) (w 0x7fa330c4cd0ed1 0x19ce103820b0496 0x1c463a3891b0ff5 0x17562ba85d512dd)) (q (w 0x1b340f482110519 0x188c30e846d0ce6 0x75402f838f103a 0x1a242e685d10bb2) (w 0xdbc07b80ed01f2 0xa361ea85bb089a 0x9410381ef05b5 0x204c1ca85cd003a))) (q (q (w 0x18b43f78769051e 0x3b407c80e90db6 0xdbc35e80f301ee 0x1b4c2dd857f089a) (w 0x159c21a843707aa 0xdcc36a88c30836 0x1dee35f87468e6f 0x944bb835f0415)) (q (w 0xe542e6879f803a 0x86414647cf86de 0x3dc07680f90006 0xa362dd844d06de) (w 0x20143bf828f05b5 0x1f3e1ea87ce8fd3 0x1cdc3e7879f0519 0xa542b38435086e)))))) (q (q (q (q (q (w 0x230c36d862d0c0e 0x106c2bf844d0daa 0x3b41b986d30b76 0xa9239bc6bd01ee) (w 0xe54405479f88f6 0x18b42ea81e10ce6 0xdbc2e886230db6 0xdcc36985bb089a)) (q (w 0x20422eac57f0836 0x10c41e884e5099a 0xe541cd87a30922 0x1aac36a88c30ace) (w 0x15fc226836f0db2 0x1f3e36985bb0836 0x7a4104820d03fd 0x206a400c6730bf2))) (q (q (w 0x8643b485d50f9e 0x187440085670006 0xdbc2e886230bb2 0x16ec20d857f089a) (w 0xdcc36d862d0da6 0xcdc1b045d5852a 0x7a4108820d046a 0x12bc3ba43378bf2)) (q (w 0x100418d88bb05b6 0x1fa2200c77b051e 0x81c0f784010b86 0x18742ea85c7066e) (w 0x4842e885d90cbe 0x2bc05f80c3023e 0x199414a811d0e6e 0x3e407486db0c5a)))) (q (q (q (w 0x1af407980f701da 0x106c2bf844d06de 0x10061b986d30b76 0x10d42eac30f0f3d) (w 0x1b54461841b0ace 0xe542e6465f86e6 0xdbc07b80ed051a 0xa361ea85bb089a)) (q (w 0x18bc417830d06d1 0xb04402473786b2 0x1dec49787368ef7 0x25dc105818504ca) (w 0x197c146801d004a 0xa542b38435086e 0x230c36d862d0c0e 0x1af407980f90daa))) (q (q (w 0xdcc369841b0afe 0x14441e587fa8cbf 0x10c42e683d109ca 0x230c16087470baa) (w 0x159c36c86ab0daa 0x176430e8801072a 0x18b41b785d10c46 0x15fc22682950db6)) (q (w 0xdcc36985bb0836 0x1c0c1ad87668bab 0xa542fc80950582 0x23c4b38368812b) (w 0x82c12582650102 0x20bc1868095040e 0x10c41e883d90c5e 0x175429587a30922))))) (q (q (q (q (w 0x86440083950736 0xc2f986230c3a 0x47c09085d10bb2 0xd6432f80bf0186) (w 0x3dc079836f0802 0x1af422680f901da 0xa5420d857f0ace 0x230c36d85f70c5a)) (q (w 0xdcc36985bb0daa 0x6cc0e287748103 0x1d2431b881a811f 0x100634386cc812b) (w 0x1764311861d1001 0x17e4103452b8ba2 0x13f430e81f70786 0x17e410445d58bb2))) (q (q (w 0x13343b145f3840e 0x741d385cc8c5f 0x3e416087ba8cbf 0x1d8c26687c88e6f) (w 0x3cc39b87bd0b8e 0x1b4c2dd88850102 0x220a040c57f06e6 0x13343f147378a22)) (q (w 0x16ac14e477b8eca 0x47404082ce8f47 0x1fa600a86dc8f9f 0x9a410482530121) (w 0x11b436682870c6a 0x125c03581af0772 0x21a4266877880d7 0x1ac2418091903a)))) (q (q (q (w 0xe3c0c0867303c6 0x17340948395074a 0x18b4303828d0cbe 0x3cc07c86db0bee) (w 0x1a2435285d906b2 0x17bc2e886230c2a 0x11341b780ed0b9e 0x3dc36985bb0afe)) (q (w 0x10d421b83d50d7a 0x1b54461841b0ace 0xe3c048406b86e6 0xf5403584810b9a) (w 0x230c2b38435086e 0x3cc07b80ed0daa 0x15fc226836f0d7a 0xdcc36985bb0836))) (q (q (w 0x1ac062877a80d7 0x125a035c6bd01e6 0x175c33880918772 0x8cc17e86570cb2) (w 0x242c14e828702aa 0x1dea0aac3590fba 0x82c12581550f46 0xf541bf8025040e)) (q (w 0x1544bb8435086e 0x3cc3e7806b0186 0x181c20d85670d7a 0x230c36d85e50c5a) (w 0x1ae04083730daa 0x55600580110fd1 0x15fc36d862d0519 0x10d421b86bd0da6))))))) (q (q (q (q (q (q (w 0x1b54461841b0ace 0x13844bb41af86e6 0x181c2b38435035e 0x106c36a88c30db6) (w 0xf442e641af86e6 0xe6c38d843109ca 0x188c30e8801072a 0x48434485d10bb2)) (q (w 0x1f9c0d780c3023e 0x230c36d862d0ace 0x3e436c86ab0daa 0xdbc35e80f701da) (w 0x16ec20d857f089a 0xeea061c3730da6 0x3b434485cd071e 0x4a208fc36f01ee))) (q (q (w 0x121c090c65f09c2 0x30c0628435086e 0x113407680f706de 0x106c2bf85670d7a) (w 0x1b5446186db0c0e 0x30e1b986d30b76 0x1aa0d7c5c10fd9 0x1f4a035c0810186)) (q (w 0x120c24087430292 0x1f241ea87cd023e 0x8f412f82be8187 0x15c42db83690aa2) (w 0x16ac3e9411f8032 0xa7414182e1023e 0xd0406180251216 0x1eec3b187cf0372)))) (q (q (q (w 0x113407480f901e6 0x1b6c2f2857f0d7a 0x11ec3c186d30b76 0x1ee40628435086e) (w 0x1b54461841b0ace 0x1ac3e4808106e6 0x3b407b8120804b 0xf5401286bd089a)) (q (w 0x1efc0628435086e 0x230c2dd806b0f72 0x1b6c36a86d30c0e 0x15fc2b3808106e6) (w 0xb0c3f740258836 0x1cea040c0ff00d7 0x1c8439887171236 0x3b626687188187))) (q (q (w 0x1fea08fc4cd0edd 0xb0c3a341218586 0x94e2cd88d10293 0xb0439189cb01d9) (w 0x13863908731051b 0x1a0c30b86251001 0x27fc39d45ef8c62 0x3fc400465988f6)) (q (w 0xeec30f86270bb6 0x10d42e186588cbf 0x159c1b986d51186 0xa3439246598836) (w 0x16ec39087310cb2 0x1732146c3730da6 0xabc2f940818102 0x75430e86598d9a))))) (q (q (q (q (w 0x1fbc07f85db0bb2 0x1f5c20d846d0586 0xe3c1d383950cbe 0xec1ea87d70102) (w 0x185c31388008103 0x52210ac21503aa 0x23ec24188af0636 0x15d41ea847b0736)) (q (w 0xcdc10b882a8293 0x94c137819f0b32 0x6041db80610d9a 0x106c0a483a11002) (w 0x1e5c3bd866d0146 0xec2e680ff01fa 0x199c310865d0282 0x19bc2f6861f0cd2))) (q (q (w 0x1dec09083d50702 0x5042e680ff01fa 0x17ba090c03b07aa 0x28c10a86cd08da) (w 0x11b432c40a38a56 0x17641dd81d50c3a 0xe5405180ff0bb6 0x204090838f074e)) (q (w 0xec1ea81410836 0x28e4ff87ec8103 0xdfc090c9ff1099 0x199435e85670102) (w 0x113423d86db0c5a 0x15fc1b986d30b76 0x1ac3eb40818836 0xe3c46e41498b86)))) (q (q (q (w 0x170c405421586fe 0x12040a480ff042a 0x10dc1ea81410102 0x159c36a88c3086a) (w 0x1b4c2dd844d0076 0x1af420d857f06e6 0x1f52040c025051a 0x94e1638149858a)) (q (w 0x1dea18dc4cd0ec9 0x94c4e58337858e 0x2041b986d30b76 0x21f2040c025051a) (w 0x11ec129c9ff0b86 0x159c36a88c3086a 0x2052146c41b06e6 0x1cd43f3828d058e))) (q (q (w 0x1832040c0250102 0x1b32146c39b03e6 0x2543eb438185a6 0x122c244847b0b8e) (w 0x1c844e4873a812b 0x1fb451487448743 0x9404a83a1058e 0x204245848908f6)) (q (w 0xdcc36a88c3086a 0x1c92040c41b0ace 0x124c46e406b80d6 0x263204ac0c90906) (w 0x8410544938036 0x272c33045998036 0x1b4c2dd881100d6 0xb0c38845ed86e6)))))) (q (q (q (q (q (w 0x14b22f7c5a50186 0xafc2de88e3048a 0xa3c2c584170386 0x1cc439187170dea) (w 0x1e320e1c0190e3a 0x10241d746218b86 0x18840e14659871e 0x99413781ef0bde)) (q (w 0x6c0108599040e 0x3a423d80af06c6 0xdcc36d862d0d7a 0x82404980608387) (w 0xcbc19481ff04ce 0xfcc1c7839b02f6 0x188c10c809507da 0x17442ec80030bd6))) (q (q (w 0x54c0ab8151020e 0x5042b381c30192 0x17dc309862d0142 0x16ec226803b0db6) (w 0x106c2bf83730da6 0x133439e40618d7a 0x55e31b875502a3 0x5ee3bf84cd10dd)) (q (w 0x70e28285030d99 0x70c32c811f1085 0x55c0bd84910902 0x1664103826f055e) (w 0x159c1b1801b0042 0x1af4217847b0282 0x1b6433d86db0c5a 0x272c20d857f089a)))) (q (q (q (w 0xdcc36985bb00c2 0x2541cd81d4823f 0xab434381c30d9a 0x54c20d8361064e) (w 0x176c24a848302b2 0xec05080c90bb2 0x125423c817a82a7 0x17b403089cb023e)) (q (w 0x1b4c2dd8081004a 0x7dc409406186e6 0xb1c39d406b80d6 0xb04163872282af) (w 0x9a6134863282b3 0xab60f182330539 0x14aa281c2470d99 0x52439045058046))) (q (q (w 0x14ae16287fe8293 0x17ae1d383950ce5 0x20122f7c2c50ff5 0x120c17e4613858a) (w 0xa3431286728907 0x1cda146c2070c66 0x854240887706f6 0x11ec0f085cd072a)) (q (w 0x17ac2e6462187aa 0x5042e886230c42 0x10dc1ea86db0c5a 0x159c36a88c3086a) (w 0x1b4c2dd844d0076 0x1af420d857f06e6 0x16ac152817a8c43 0xa2407e82a105c2))))) (q (q (q (q (w 0x195c24140fd88f6 0x92c1ae85d7051a 0x82c14385ab055a 0x74151829d040e) (w 0xf540a0862103ca 0x16ec22680fd0076 0x10d421b857f0da6 0x179420d86d51186)) (q (w 0x1af41b986db0c5a 0x94c40a40fd8ace 0x3f439a87ff058a 0x1b54461843508f6) (w 0x3f620d856706e6 0x5ee1c7839511e1 0xe3c0bd863b0801 0x9407e808084a7))) (q (q (w 0x17a40c9836081fb 0x99c3198209065e 0xa360a085d90ba6 0x1b342c889b910ed) (w 0x15fc2b38395048e 0xa32156c5c30836 0x482146c1410fb6 0xdcc3698299055a)) (q (w 0x4862e1847b0282 0xe542e189ff10ed 0x162c1e342ad88f6 0xd8419289ff100a) (w 0x99c10585e90326 0x18b43328287052e 0x10062e181410bb2 0x1f6c27e83b10079)))) (q (q (q (w 0xd7417682e3040a 0x159c1568401053e 0x18b405c80cd0196 0x20b41b986db0bca) (w 0x4842e1847b0282 0x2e4066810701d2 0x24201ec1410076 0x32c2e1803d076a)) (q (w 0x50401d882d0d4a 0x1b342d385ca807b 0xa64379841b048e 0x1b341cd81808123) (w 0x106c24885a7080a 0xab62c582be8243 0x238a200c1cb09d5 0x120e00c83430f1e))) (q (q (w 0x244090c1210b95 0x1b4c2bf85670532 0x17641b986d51186 0x20b437980cd0172) (w 0x120434145a78282 0xe3c2e586218922 0x33441686f30ba6 0x120c15646258172)) (q (w 0xf1c1a188128c6f 0x9b413443c78b16 0x9a41e387fc84d3 0x10141cd86730bd2) (w 0xa1c14b85cb0922 0x174c36a88c30836 0x1744311882d0de6 0x169c31280b9019a)))))))) (q (q (q (q (q (q (q (w 0x5041b986db0c5a 0x159c31281210ace 0x1b5446186d30afe 0x33405c85d906e6) (w 0x9b60a0882d0de6 0x1cd43ff82c51029 0x3a401e826d078f 0x170c43b403d8076)) (q (w 0x77c184875684db 0x15c4288894509e6 0x9b41bd84058032 0x16442cb86330492) (w 0x91c1be86830d9a 0x15fc2b3838f072a 0xdcc36980cb0836 0x9b614c81e303c2))) (q (q (w 0x27fc42184af0e9d 0x174c065826d109a 0x50401d80cd0172 0x1b54461803d0862) (w 0x170c2b3841b06e6 0x99c11c828c84db 0x5042ec8287052e 0xbb417182808473)) (q (w 0x13f411c829f06ba 0x17341d883d707b2 0x18b4332826d0bd6 0x188c08386db0bca) (w 0x2e4066803b0ba2 0x230c01e84310282 0x159c20d83730daa 0x1d6409c887c8473)))) (q (q (q (w 0x170c065823910d2 0x15fc36985bb089a 0x8e620d83730d7a 0x1a0c36685930b95) (w 0x106c1c7824706fa 0xb14405426d8532 0x9b4140c72b0fea 0x1bcc06680b90ba6)) (q (w 0x10c40a0803b105a 0x1b4c2dd844d007a 0x1b5446186bd0afe 0xf1c2b3841b06e6) (w 0x17ac140428d8472 0x1b6c31685d10c46 0x1b4c2dd844d0076 0x10c40a086bd0afe))) (q (q (w 0x106c1b986d51186 0x2e4066828d0ace 0x1b4c2dd844d007a 0x106c1b986bd0afe) (w 0x17a4103403d8472 0x174c31982690496 0x9401e42398282 0x184051403d81fa)) (q (w 0x5d40af406188f6 0x17e4179823706c2 0x1f6a125c18903d2 0x5dc1b082f305ca) (w 0x82c10285e90126 0x57a049c1890282 0x24c1ae82670276 0xec41e883d909fa))))) (q (q (q (q (w 0x86412585eb0b9a 0xc0c486230c3a 0x33c08385d10bb2 0x159c03084310046) (w 0xd6401e80250282 0x199407e80a10b86 0x1b6c2fb860f0c5a 0x113401d86d51186)) (q (w 0x15fc1b986d30b76 0x18ca049c6bd0836 0x1412067c329065e 0x1f5a07ec395074e) (w 0x5640a441778bda 0x1bcc2e5414982ee 0xbac2d641598bb6 0x940a442198b2a))) (q (q (w 0x143201ec093007a 0x8e410240938762 0x7fa0a4c1410fb6 0xe3c1ca83bb0c4e) (w 0x8540c0850883ff 0x70c21a843707aa 0x159c2bf841b050a 0x80c1d74239872a)) (q (w 0x125c19383d311ea 0x91c366846d0d0a 0x10bc35282850836 0x8140f886328407) (w 0xa7c1ae82ed05c6 0x95412c424b850a 0x4133832b03e2 0x1b341be82150b2e)))) (q (q (q (w 0x8e410182470862 0x19541c783950a02 0x1b6433d86d51186 0x15fc20d86d30386) (w 0x176c36485d90ace 0xdcc36d85e5044a 0x1732101c1e3050a 0x95621a843707aa)) (q (w 0xd9212cc1f70c95 0x96427e83b10126 0x92c0f1820304aa 0x18b432a85c3044a) (w 0x1b5446186db0bca 0xdcc36982850386 0x174c2b3857f0836 0x1a12049c5db0d4a))) (q (q (w 0xa7c281846d05a6 0x940a086210122 0xa140e186db0bca 0x15fc20d83730da6) (w 0x18ca048c38f0ace 0x1b340f8823305a6 0x604103820b053e 0x24421883a704da)) (q (w 0x179431683950472 0x70c36a88c30db6 0x106c1b986d3050a 0x17642e985670afe) (w 0x50404985db0de6 0x159c12a4091804a 0xa140e181208407 0x17642b3857f0da6)))))) (q (q (q (q (q (w 0x24404985db0de6 0x5041b986d51186 0x13ca090c41b004a 0x562119c5710b62) (w 0x95c00042398282 0x16b429d859509ee 0x13f40fb895f0472 0x10c42e683b107ae)) (q (w 0x19540f1829b0242 0xa140e186b90dd2 0x24c2b3857f0da6 0x1b5446180910406) (w 0x3fc08283730db6 0x48620d80250282 0xbe436681490301 0x70c0ac85a905d2))) (q (q (w 0xa7c0a085d9050a 0x50404980910242 0x18b408280ff004a 0x1b4c14286db0bca) (w 0x159c2bf841b06e6 0x3340f2850e8123 0x1b6c2f280910127 0x27fc3bf409186e6)) (q (w 0x27fc4374121899a 0xd543bb41218242 0x8cc2a981df060e 0x21dc00c89450e0e) (w 0x1b342c881210293 0xdec1d38209055e 0x17e410980950862 0x15fc2b381e103d2)))) (q (q (q (w 0x18b408186d30836 0xdcc36a88c30db6 0x17640c0838f0c3a 0x4861ca810501fe) (w 0xabc21881c30129 0x2561058205074e 0xabc0af82d70d99 0xe9c1be820700d2)) (q (w 0x9bc1af80610862 0x183c081835906ba 0x6042e986090be2 0x48404a83950bb2) (w 0x2440408363071e 0x1b5446185bb089a 0x3fc08286db0c5a 0xf435e83730da6))) (q (q (w 0x15fc20d80250282 0x176c37985cb0ace 0xf435e80ff020a 0x172a034c0250282) (w 0x48404a806904d6 0x230c36d862d0ace 0x24404083630daa 0x50408285db0de6)) (q (w 0xe3c35e80ff004a 0xdcc36985bb089a 0x1a620d857f007a 0x70c3668593016d) (w 0x10c41d385f3055e 0x159c0c08069092a 0x1b5446186db0c5a 0x1874048808106c6))))) (q (q (q (q (w 0x940a080ff0bb2 0x11341ca86bd020a 0xf41b986d30b76 0x172a034c41b0afe) (w 0xec42e6843102a6 0x7a410281f709fa 0x18742ed86f30836 0x25608280ff0bb2)) (q (w 0x4fc2f4819f02bd 0x17341d883b30baa 0x15fc2b381530862 0x199408186d30836) (w 0x230c36d860f0c5a 0x174c30483730daa 0x172c0a0810501fe 0x176c3798235046e))) (q (q (w 0x25410880ff020a 0x106c2dd844d06c6 0x199431686d51186 0x1af41b986d30db6) (w 0x2de2b3857f0282 0x6041db86850d99 0x8140fb82af09fa 0x159c04a8211016e)) (q (w 0x230c36d862d0cca 0x1b4c2dd844d0daa 0xd8c20d857f06e6 0x50407f85d90bb6) (w 0x172a04ac6bd020a 0xd6403040b784de 0x16ec226809100c3 0x106c2bf83730da6)))) (q (q (q (w 0xe82090c03d0d7a 0x10c40908177066e 0x17a42ea83b10b9a 0x40c2b38095016e) (w 0x1b5446186db0c5a 0x16ec22680910102 0x106c2bf83730da6 0x50407f85db0de6)) (q (w 0xf435e8105004a 0xe8c113409580d2 0x7a411a820d0b5a 0x7dc2f48269040a) (w 0xf5c27e85d50432 0x10c42e683b1076a 0x18b42b38095092a 0x1b5437488c30db6))) (q (q (w 0x24404083630d72 0xdcc36985bb089a 0x1b242e9841b0afe 0x3fc2ec861d0bb6) (w 0x1af408280250282 0x1f8a034c069007a 0x2563988811058e 0x1a401180610861)) (q (w 0x16ec22680910102 0x230c35e857f0da6 0x106c01e83730daa 0xb1c18d40618ace) (w 0x30c0308177012a 0x1a40648103004a 0x16ec22680910102 0xdcc35e857f0da6))))))) (q (q (q (q (q (w 0x10ea030c41b007a 0x1b3434585950f4e 0x12040e783bb0c72 0xebc1e980610c42) (w 0x19ec0128141071e 0x8c21885990db2 0x7dc0f886d51186 0x6c10382af0386)) (q (w 0x1a401086db0c5a 0x16ec22680910102 0xf41b986d30d7a 0x1862b3857f0836) (w 0x25608f831b1085 0x2540bb833709c1 0x324081802500c2 0x20403480230862))) (q (q (w 0x1b4c2dd844d0122 0x1b5446186bd0afe 0x159c20d803d06e6 0xa2410b8252807b) (w 0xdf420d821503fe 0x852030c141078e 0x18414280ff0386 0xdf401d81410836)) (q (w 0x1a64ff881a80c3 0x2012048c4051035 0x101439d4095880a 0x2460488095058a) (w 0x165c319824903e2 0xa642e986cd0b22 0x11f421a80a1048e 0x7840f180610772)))) (q (q (q (w 0xdfc1d382090416 0x18b40a0856706f6 0x1b5446188fd0db6 0x1af42bf844d0076) (w 0xdcc36985bb0a3a 0x21f2030c5c70836 0x1c6c3ac88151452 0x10c421b847b105a)) (q (w 0x5042b385c700c2 0xec36a88c311fa 0x16ec226838f0d7a 0x106c2bf83730da6) (w 0x94c1c082a080c3 0x106c0bd82150512 0x2054142852a812b 0x10da05bc7350386))) (q (q (w 0x121c38d882d012a 0x2561c7841b08fa 0x9c42c882490121 0x78c14c81950d9a) (w 0x188c339810703c2 0x50405085d10c7a 0x6b42cb82688123 0x24414281030d9a)) (q (w 0x17442e984e50c2a 0xe9c1d2837d042a 0x284066824706f6 0x2dc04a84350862) (w 0x5042b380610b8e 0x1aac36d85e50c5a 0x1b5446188fd0db2 0x1af42bf844d0076))))) (w 0xdcc36985bb0a3a 0x30c5c10836 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,28317910111547137614676465219986985602716404957188),(1,1805979735667294212),(3,544755581855044992760196268165),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(12,235),(18,66526292647961),(22,108313439240333),(23,98967590576277),(24,116561924366485),(28,13208400238163494363143),(30,544988337309130793),(34,1491011),(48,299610809168303996212594679832),(52,120959164973120),(53,7084364911024145752088),(59,26296534901074886576562205),(62,113260906135695),(64,4464503925738026901524),(67,57430433512784046031290513),(68,113260906021007),(71,869283249305419806),(73,93091752605228492617228293),(78,869298092913451057),(81,120958359666740),(82,102762974726246477106176019),(84,990910679573217476),(86,959367336615452819),(90,16980386005),(97,5608368697541545656344),(103,14610298723676822274079),(104,7822126636516986896468),(109,1071986467646464175),(117,14647012062339038109700),(118,123705258917912),(126,3300628719776866395007462857451372438236577798),(131,163424406791147737239764647940),(156,16980385949),(160,548888),(162,16980082875),(163,206716307161173),(164,41542857766123093981132875808396181534),(165,11363716799950899027988),(168,123705527353372),(170,8634058124478226268212),(171,1135013221117165592),(181,2072764),(183,10330559516384411435016),(191,8117283551094752051340),(203,711652310518341665),(215,1135006070264832052),(219,869299194304913553),(225,15237542093418975084594),(227,9335065929974743187604),(232,139101979811997),(233,76473634942657988828569762),(234,27381252195),(235,11400610305692517679124),(243,1315075283132653572),(246,98967590576260),(256,11678310534),(263,1950072384023330824),(266,144294679154210597108698960016868626284550),(269,1769972931565568044),(270,864795044384989340),(272,35667591737635661448134676),(273,4990007617582793573196550827589780),(274,11363577191111095369757),(277,119989023840511190087385094),(281,9335070436322008604836),(286,626471412987466033258678304930),(290,8744747577974843482260),(294,886458764233247912985744498726),(301,11879637126),(302,287227781813447340498492997652),(303,869298093920936096),(307,14905446628855839596585),(315,7674633752569565028492),(316,8633945523490613641361),(318,7674624745369370738828),(334,1387141674136010772),(338,16980345020),(342,855784546461073558),(344,1396149973036613654),(346,11437373172956055117849),(348,6715326459403781218327),(349,255041945254946268964603609119),(350,15237542086270807253030),(358,15237474523479968129046),(365,824256599485046934),(366,1139544861982818515),(367,1022421581635739802),(383,8633945525140149616802),(384,8633945525139679756445),(386,8633927506343123763357),(387,9335106447525834768546),(388,9335106447525364908189),(389,13826056326),(396,16980025517),(400,1135012671898681519),(413,8633945526239057166495),(414,1053948428495978658),(426,139104731127967),(427,13208400238163494690863),(429,106115489849489),(433,299607786779819339816158535684),(437,80273342496835),(441,206716306907221),(442,887298196832829572),(443,116561924366468),(444,950348591616016516),(449,1459212463857246212),(453,200118431744044),(459,113945538557681798851362836),(463,1013430876934627488),(464,869278299288141848),(465,201218077605934),(477,15053020595190753755202),(479,923326993851793540),(481,10920936392637465042952),(482,932334193106534532),(484,986377388634980484),(485,1139540463197888669),(486,119860593524899),(497,139101979844796),(498,139104060407996),(507,9076770979996205965462),(509,139104999710901),(512,8302025743848535761049),(516,262472305868950137102397882384),(537,1531274456545656852),(540,9335065929974743187652),(541,1842030525603495980),(542,604181540181999570305777287332),(544,990910679573102740),(548,11437373172956055117855),(551,188022327394326),(553,12618036865013211799574),(554,227054990180374),(555,1337586683192967176),(567,15385107004170954899476),(568,15827855904980976943130),(570,139104999710877),(572,2072669),(577,105015642783808),(585,1333088032240345093),(604,62871706577752443885592712),(631,8302025743848535761041),(632,1139544860438995101),(643,990910679572783237),(645,1387199398966370324),(647,11363739315200122454036),(654,1540287703248683081),(655,11437373174605322436639),(663,10367606130769331109908),(674,7563957791726800871560),(677,1022438075987951764),(678,139104060408021),(689,12618104419007622209555),(721,138000387637410),(730,17613609726801645310645872814238875652),(732,93091568137790504703533081),(733,3383639),(742,22972247214609227875139588),(743,1751936540138848260),(744,1769950938648330244),(745,1787965337157812228),(746,3300616469445503734318698836299778596425220100),(747,1751958533056086060),(748,1823994134176776196),(749,1842008532686258180),(750,3514711),(751,139104597409980),(752,35667112099764048268435478),(753,3514653),(754,3547445),(755,15237542059880044871702),(756,178283313818643190094904737796),(759,1008912429671514166),(761,89471283784231328468238340),(762,3318031),(765,419247152002633912475140212974032112369668),(770,3514649),(771,3547417),(773,3416349),(774,262470492037476332793191841836),(776,3514655),(777,1135013219238117430),(780,3219749),(781,977398225181523992),(783,3350821),(789,3481897),(790,3547433),(791,15099822110),(792,14352044320389790793794),(793,1783483730447679532),(794,1819512527466643500),(795,6752310066280509128768),(799,9261364524271848161428),(800,15385134047211947704346),(801,8301958157414907936913),(803,2531609),(806,62870636653085369849487502),(808,11474406299083423367206),(810,3547447),(813,3350845),(814,3187007),(818,3547457),(821,3252549),(827,287227781813469863995194376200),(828,3481929),(829,3514697),(831,16980336853),(832,11437373174605322534943),(833,14610298737421724516418),(836,15089828501747556081668),(839,37782732284096247601995805),(840,3514709),(842,287233222348656069942127542292),(844,12654997915952208199718),(845,13909376486572957155350),(847,12617964804669589348377),(848,80273342496875),(849,80273342496808),(851,80273342496840),(853,3514721),(854,954843394345042004),(856,864771401797632064),(857,1134987379439861884),(858,963850593599782998),(859,819735405523927094),(860,3383655),(862,66526292647958),(863,16980025501),(864,2941209),(867,80273342496870),(869,207263780880406),(870,124826092412252981700476978),(871,684627416702812184),(872,1008886589873487968),(875,16980590653),(878,810728206269186100),(879,657604719426961424),(880,419247152002633912475140212974033521770502),(881,119860593524856),(882,15384967400829514850324),(884,3416445),(885,128657961615495),(886,1860034478551121942),(891,711654512695975969),(893,8302025743848468652185),(894,4464643523582647222292),(898,130857723093168),(899,98961885552692),(909,123314344747336099095494722),(915,83572547723273),(916,983027758703992443763981205508),(927,42041906573284947472839198518743957524),(933,139104060448981),(934,1837514832556367876),(943,974935),(949,98967120617604),(950,711649014467035166),(957,98962489376798),(960,108203214782563297027350601),(962,10330568524683177787400),(964,9335151503865019818162),(968,262468981064678267941168398340),(970,76473560916982665657426068),(973,12618104419007621963795),(975,16980082781),(981,1697904891965784086),(983,27808430103891370167140360),(984,1139534415213011140),(986,12618104419007622012953),(992,3579051193653321211912),(1005,2150190453584585897409895756611588),(1016,9335065929974877429893),(1017,10330320812410021150725),(1027,981901280825409620),(1028,10330568530181138620424),(1038,465525886210939919018184838516080050905092),(1039,106115019767862),(1041,36574359997387875794862088),(1043,12544308441011691626564),(1046,15089819494550180372486),(1047,106115690315806),(1048,2150190453584401461496005454520324),(1049,118211326083192),(1050,1139528916916486264),(1052,80273342496888),(1054,2352987320682783589940046306942996),(1089,1139540462862368932),(1091,154487222747158),(1092,3210048738393241862152),(1093,886458764233247921232484286486),(1094,3800421132487614603286),(1095,3383607),(1096,2547993),(1097,292172589650934328110566522900),(1098,102763306875732796166021140),(1099,981897982155882520),(1100,1008926177124515936),(1101,2810137),(1102,188022327238678),(1103,12544308438262644121620),(1104,9335124486663490076834),(1105,93091568025196665124397081),(1106,1540278906014392345),(1107,130304208502836),(1108,3991994021428528500286366058657115210604756996),(1109,1139546511787262172),(1110,99516070494248),(1111,139104597278908),(1112,8302025742199402438809),(1113,725145517147291678),(1114,206716307161141),(1115,990897479459962944),(1116,977365238222061608),(1118,103374595089849083306106902),(1119,1860034479021023257),(1120,626473226745193404664540151970),(1121,3416405),(1122,84116934934568),(1123,12544348966810663755796),(1124,1139548159443902652),(1125,1139548159443738805),(1126,3088693),(1127,9003024538847128756372),(1129,1139544860908814523),(1130,9335025395928627650708),(1131,84116263829544),(1132,3416373),(1133,139103322087612),(1134,262470492037476332790507159556),(1135,1481701871268839432),(1136,7121298999746992775313),(1137,1053947328447479970),(1138,6641553030194527731764),(1139,7895931627206777421888),(1140,113945612425732782721122326),(1141,11363716812595618291732),(1142,17614096571487847391846150224063021060),(1143,10330415389101976133654),(1145,11363716799950899028004),(1146,11437512784544503603238),(1147,26297162157928486757777430),(1150,12544222866021097578525),(1151,869299193499615293),(1152,31133418915280303409061913),(1153,810733700538114069),(1154,32947139699609123953328172),(1155,66497856896837421320347788),(1156,12101392913613734617113),(1157,11363577184513824161817),(1159,2793753),(1160,102762974748764479068282900),(1161,14508622639543973983731720),(1162,287229897544375165541547163668),(1163,7895855029175781105673),(1164,10330424401798990340103),(1166,139104731644094),(1167,10367592616121956859924),(1168,11437512780696078565398),(1169,12618104435500632293398),(1170,10330415389651463372805),(1171,73753219726077949579468996),(1172,9298023808193998979227),(1173,10920801280799883444249),(1174,963859941059395735),(1176,12544348967910376710169),(1177,981897982156210240),(1178,963857191877664901),(1181,10330316306611169271816),(1183,75564874335441879278280861),(1184,66497856896837421320347796),(1185,138552693170293),(1186,16980590780),(1187,134706147893431),(1188,36574359997379078627966996),(1189,130855844028592),(1190,1139544861311533220),(1191,12101528030948740333576),(1192,9076870069632227483810),(1193,9002984002601856114836),(1194,9335106449725394895010),(1196,12544348966810663952413),(1197,1135011022027219100),(1198,1130537662727880868),(1199,93696104915640006664953897),(1200,819742000445841431),(1201,93695551328666361425813529),(1202,10330505466592283009046),(1205,4949442797771027124376360593703044),(1208,869298093987979421),(1211,10330559509787811454981),(1212,869298644079050780),(1213,1697874653382606856),(1214,36574359997379078627966984),(1215,138552894521374),(1216,10330307299411780313096),(1218,9003002018100078477460),(1219,12101424440460527869977),(1220,12101501004952929615880),(1221,10330505466592283009044),(1223,138551350992993),(1224,93696104699460626340372505),(1225,5111771402567281864138860839272596),(1227,981902380337037398),(1228,1139532215585316984),(1229,10920936392636995239944),(1230,10330361346455935025169),(1231,2941239),(1232,18740379517029239962648584),(1233,1053948428160475298),(1234,13208332681418425950249),(1235,137455463809199),(1236,16980287693),(1239,93696104915636158038458375),(1240,13208400238163494838351),(1241,215511728767022),(1242,139104597156028),(1244,16980590812),(1245,16980345051),(1247,972894631594852500),(1248,138546586066984),(1249,1630342),(1250,9076770979996205498502),(1252,16980123829),(1254,8389402664),(1255,9076770979996407218326),(1256,130857722839121),(1259,1855527031841275912),(1260,1139540463198052540),(1263,3088695),(1264,9003002018649834406021),(1265,8302007727800557535380),(1269,12581201908815595192340),(1272,226507516461172),(1273,188574365302900),(1276,139102516682909),(1279,2072796),(1289,93091568137790504300855325),(1291,206716307144759),(1292,188024407908419),(1296,11363757332347545362452),(1298,1860051523129196614),(1299,1139540462862344349),(1300,139102986444957),(1302,93091900318791571029073940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611505,get4 s2611505 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611505 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166c4a283150e9d 0x171c47e884d1016 0x106c36a88c300c2 0x1704012803d06e6) (w 0x171c01e4061807a 0x1ac16383a08123 0x18b401082070146 0xd8c00d83730db6)) (q (w 0x2440308081004a 0xf4245848908f6 0x62c1e884e480d7 0x50407e81070b9a) (w 0x24601d80230142 0x25605188cb00d1 0x4dc01382c703d9 0x2bc0a488130742))) (q (q (w 0x9e04a810301d2 0x9c4c781570fd9 0x16442cb8633045e 0x6140e186cd042a) (w 0x17cc27281f1055e 0xe941be846703aa 0x112c216851d074e 0x176c1bd85c709be)) (q (w 0x2842ec861d0ba6 0xd8c048803b0282 0x1b4c2dd844d0046 0x1b5446184310afe) (w 0x1b6435585670836 0x1af41b986db0c5a 0xf4030808100d6 0x6842f44027804a)))) (q (q (q (w 0xec41e885d509ca 0x9a04ac1410b9a 0xd8c04880950b82 0x10c422680230076) (w 0x18b446185bb0d56 0x1b5436986d90142 0x159c1b986bd0db6 0xf4012841b0afe)) (q (w 0x8e03580610102 0xa94170850b1105 0xac3b540278a22 0x1f6c27b403d89e6) (w 0xa72030c289050e 0x13ea035c1e305ee 0x13240aa408183ee 0x1f8c051849b0956))) (q (q (w 0x11e421a40918032 0x2de0fb8876812b 0x8b2064c0190679 0x6419d40fd8032) (w 0x47e00c8308820f 0xbfa090c0190609 0x64180413f8032 0x54e00c88e28293)) (q (w 0xc1a0aac01912a9 0x6400541578032 0x56600c823c8017 0x420afc01904f1) (w 0x6400a40118032 0x5de00c86ea802b 0x268a0bdc01912a1 0x6446041818032))))) (q (q (q (q (w 0x68600c88a0833f 0x81200cc01903a5 0x1b720d6c1e104ca 0xb1435b41c38016) (w 0x2c00a86b6839f 0x75600a86b283a7 0x2c00a80110d8d 0x8c012871e83d3)) (q (w 0x1d540dc873c804b 0x440e1408f811e 0x3c0e741ff802a 0x1a8a101c0130012) (w 0x92102c00b002a 0x440ea420d8586 0x3143f141d58016 0x148c0ab42138e62))) (q (q (w 0x85e01188d6842b 0x204210cc1390e85 0x8c3e442278b86 0x8de2e186b0845b) (w 0x252211cc0f311dd 0x8f62bf80f3030e 0x91e1a7834b01f9 0x1372125c0f90d79)) (q (w 0x24ca129c91d07f2 0x11d43a142558946 0x166c45687b911fa 0x1ef420d85c10fa6) (w 0x8c1b986d51186 0x136c4994259804a 0x171c12c426989a6 0x34c06f86ce84b3)))) (q (q (q (w 0x13343b340d38e2e 0x1dea135c72301e6 0x164c320426d81e6 0x83413587fa84e3) (w 0x9b4390420d8d7a 0x83612c86bd041a 0x1cc435e810301d9 0x3b612c820d0496)) (q (w 0x83626984db1131 0x85c125c1030c5d 0x3b4011822d0d7a 0x2443f640ed84b2) (w 0x85e12c822c8123 0x8c462824b0d79 0x1f4a012c025042e 0x32c2e180230432))) (q (q (w 0x3b60768025042e 0x252102c0110409 0x159c36a88c301da 0xdcc2e180230fa6) (w 0x74a011c0250836 0xce407e40258022 0xdfc4764095867e 0x44408a86d081db)) (q (w 0x85e17086fc83a7 0x1ce210cc18106d1 0x1b8a116c75b017e 0x1324125c4bf095a) (w 0x9ae34c869e84b3 0x14b2136c41709d5 0x134c37142798a4a 0xa360d387128503)))))) (q (q (q (q (q (w 0x2452107c20f0d39 0x5214bc56b0912 0xeb214cc49d095a 0xb342ff429b8cf2) (w 0x12fc26486e2855f 0xa0626d828085a7 0xb5e24884810c19 0x972171c4cd0ef9)) (q (w 0x1334436425d8ade 0xbae20884ea85cb 0xbb61ce839b11b9 0xbce24d84ab0dc5) (w 0xbfe26584c10dc5 0xc06257811f115d 0x1d6c06581d70449 0x75e2b7847b095e))) (q (q (w 0xc16245819d1229 0x9a183c1e11215 0x10dc21a837b08f6 0x134c26d80248613) (w 0xc9e26687308637 0x5ea12ac4b704a9 0x9a43b443298a4e 0xa8451286448657)) (q (w 0x69c4ce4337850a 0x83e10784528673 0x3b219dc49b0409 0x1ac37040ed86da) (w 0x3dc34985e5067b 0xd762c18780869f 0x1d8a1afc6470249 0x11cc37143638372)))) (q (q (q (w 0xdce011887486cb 0x1c4c1c0c40709c9 0xe760a281808737 0x200a1d2c0231095) (w 0x106c2c182c5066e 0x1fac2b780cb072a 0xb8418a830f0eb6 0x1ce41d2837302d6)) (q (w 0x3cc3be43378046 0x160c3cf822086e7 0x15c44da42218ade 0x884079877d0502) (w 0x194415b4221818a 0x8b21d7c5350a62 0xd3c47e43b18d7e 0xc162b7841b060a))) (q (q (w 0x1a9a1a7c1070431 0xece00a800b0022 0x21b21dac6470539 0x13343ad8249060a) (w 0x1df4170831502aa 0x21d410780f30442 0x20dc43c841b00be 0x1f443f580c50f66)) (q (w 0x21d41d8820e8443 0x17c08e841b01f2 0xb0440187d10442 0x8c1d283370442) (w 0x83c0118818841f 0xc7429181a0841f 0x14841b2411f823e 0x16dc28b85150342))))) (q (q (q (q (w 0x8862cd87b30bbe 0xbce4ff84c905e5 0x150414482871151 0xc762dd851c860b) (w 0x47c3ad43378d1a 0x147434b88c311fa 0x21d443687b30836 0xb2442587eb02d6)) (q (w 0x4e4164c20f06b2 0x21d41ca88a88273 0x1a340f181e50d72 0x150414482870e7e) (w 0x11ec0eb85af086a 0x15bc41b88790836 0x5ac2888571041e 0x19dc02b87da86cb))) (q (q (w 0x1504144828709f2 0x1b9412e83950d76 0x8fc441837b10ea 0x26e42cf831f045e) (w 0x21e41ac841b06ca 0x1444107856f106e 0x1d6c065816b05c2 0x75c4ff40578fd6)) (q (w 0xb2409c80570a72 0x106c42587eb0fa2 0x9243064057841e 0x146425b85b28273) (w 0x134c26d83b283af 0x9760288126845f 0xc7a143c4d303d1 0x8fc27942c985b2)))) (q (q (q (w 0xc7e03983ea85b3 0x5321b2c1e3053d 0x364068414d88ee 0xe9622f87f081a3) (w 0x285a1d8c57909e1 0x15a40a543b78ad2 0x75e2b881d68297 0x1ed21b8c3710f21)) (q (w 0xdb42e643b98842 0xf1e2b785b886db 0x11321e9c58512bd 0x161404043d58afe) (w 0x836266820c8103 0xe5a180c5710601 0x160c15e43978ade 0xbb61b782ec857b))) (q (q (w 0x9321b7c585075d 0x2f411e41fb83f6 0x62c38000847b 0x1e120fdc58503f5) (w 0xcb415d424d80be 0x15442ad82be8577 0xf5e4cf84f8875f 0x1ecc11082150341)) (q (w 0x17fa10ac3190aea 0x79415143f98bce 0x68c0d48716880b 0x9ac2a088f6885f) (w 0x1d02135c0f90b0e 0x14b2218c71d017e 0xf7c3148233035a 0x154c14082bd07c2))))))) (q (q (q (q (q (q (w 0xe5415d877d06aa 0x148c43a81f71096 0x25144dc880302ae 0x166c20d82150a22) (w 0x4da0d6c7b3041e 0x6b43e8406580ca 0x104417f405780ae 0x5dc00a81c2835b)) (q (w 0x15a0e1c4c9097e 0x234c07e40578046 0x1db2107c57502ae 0x91c15f42bb802a) (w 0xd564438122848f 0x119e24f84b10409 0x35606a842911a9 0x5661b4827302b1))) (q (q (w 0xa0c15f433f867e 0x126c255880688db 0x127c25886e288eb 0xa6e14d860288ef) (w 0x82a23ec5190a99 0x541ba420b84de 0xe241c283cd0022 0xb404a81588713)) (q (w 0xb618a8171048a 0x18fa0acc0f704b9 0x7141e585b7005a 0x2016c4b5062a) (w 0x3e415c400183c6 0x9762118562848b 0xf341bc83750871 0x1044008800b002a)))) (q (q (q (w 0x129c275839f0cfe 0x145c1a742b988ca 0xd3e2db83e50b3e 0x11f2243c4270f11) (w 0x11f626d828108ee 0x48a24bc1f70dd9 0x3e414281f707f2 0x1f44446884a8947)) (q (w 0x11f43be88750206 0x12de16284af9006 0x14cc21d82f70541 0x22fc22883330662) (w 0x18042ff88d90b76 0x3cc05e82850472 0x8841a180188473 0x79a21dc7b30b16))) (q (q (w 0xb5414e815b003e 0x8e419a821105a2 0x223c15a82b704a2 0x18042ff860b11b2) (w 0x3e414284a30246 0x2f40ce843b1006 0x186432e84b70e72 0x1d6c37886ef0de6)) (q (w 0x16941ac89f90b92 0x1d7c43a88790ae6 0x113c1ca884a803f 0x40c34086530bba) (w 0xa043be415b850a 0x21d440c89a902b6 0x19fc129415b803e 0x79e4d482810b16))))) (q (q (q (q (w 0x11dc108c5210e09 0x54c0cf85170476 0x15cc11087b30b36 0x88408f821d03ce) (w 0x15cc225815b1006 0x56e3d9829509be 0x1eac2c7401f803e 0x1a6c45a41e783ee)) (q (w 0x22ba110c28503ee 0xe543e14239893e 0x1bb422781f704a3 0xad62c786d30b76) (w 0xcd608185690afe 0x163c36982bd0edd 0x15fc19a876303ee 0x31c00043358ad2))) (q (q (w 0xcc436b814b053e 0x1bb4224825d03e2 0x1b4c32a85e50b76 0x1ddc3e5858f0db6) (w 0x166c19a887112c2 0x11414285690afe 0x79c3a140018556 0x43ab873d0206)) (q (w 0x64fc85690afe 0x136c4d484d30409 0xaf44d4822e818f 0x15fc0fb858f0da6) (w 0x26a406382870ad2 0xf32000c00109b6 0x125c3de41e78cfe 0x15fc081858f0da6)))) (q (q (q (w 0x26a4134425d8ad2 0x204c12e832a850f 0x1d1a000c9a90002 0xa842c58723017a) (w 0x1d1a12ec2e10032 0x24b431b432b847a 0x87c0ee81db0f16 0x22741228722866b)) (q (w 0x324291825d0342 0x1b6c2f2831302aa 0x1c8a12ec6d30b76 0x324129858b0656) (w 0x22bc2ef849f0a2e 0x15cc225858f04ba 0x137c4fc85690afe 0x8e212ec44b066a))) (q (q (w 0x1d9c2c582530032 0x112c19a825d105e 0x139211cc4df0ae6 0x27fc23d85b113a2) (w 0x9762c786d90d56 0x127c2d8870509b9 0xcd629189ff0657 0x5540c0852304b9)) (q (w 0x1d1c0c589450606 0x8e410182c50ece 0x27e42b4857f0b36 0x162c18d42398002) (w 0x25aa12ec3490032 0x54162837901ca 0x127c01280110016 0x26a42b9825d115e)))))) (q (q (q (q (q (w 0xf32012c4db13f2 0x7740ef878b090e 0x15cc11c84db004a 0x9600089a9052a) (w 0x120c2d8823b0e09 0x24cc1298521033e 0x67e2c5878f0b36 0x8e62d2849f116d)) (q (w 0xd4428b819f0bbd 0x112c11c82530906 0x26a426f857300ae 0x401287ef0b16) (w 0x67a000c025050e 0x171c0004025893e 0xa541654001803e 0x227429982a0803f))) (q (q (w 0x17fc46c85bb08a2 0xd3a0cfc1230c02 0x8e62b984b50366 0x12ba18dc103092d) (w 0x11aa1a7c5730876 0xcd221dc4df0896 0xc0c19ac1550302 0xda2228c4df0896)) (q (w 0x177c28b80c90266 0x113c18d8250890f 0x2112128c5bb0206 0x1dba24bc70f080e) (w 0x1fd2251c6f9080e 0x128c1288703080e 0x9fc37b84e5092e 0x1144457847b090e)))) (q (q (q (w 0x1b4c4fc8573058a 0x15fc2c786d90d56 0x94410144518ad2 0x1b4c22887a90ec2) (w 0x15a42bf843b0b1e 0x10ee0fb82bc8407 0x974269822f03d2 0x163c369816b09b6)) (q (w 0x31c4d485690afe 0x80c26d89a903ce 0xeda000c001069e 0x1a2063c1030d96) (w 0x1fbc08f821d004a 0x15cc22585a504a2 0x26a43c7829509be 0x163c36988130ed2))) (q (q (w 0x166c4a285690afe 0x42e389a904d2 0xcd2000c00102b6 0x137c18783030f0e) (w 0x962cd89450896 0x92034c31b0da5 0x16ec45e40258002 0x163c36d86d30caa)) (q (w 0x2234405411f8afe 0x204c3b481030f7a 0x148c24f820e82b7 0x162c24181a104a6) (w 0x1e3c18c815b0fde 0x137c22580250fae 0x7fa012c5c70002 0x5ac26d830f09a6))))) (q (q (q (q (w 0x23a42c7415b9352 0x10f427941e786de 0x94000815a83d3 0x962e38025050e) (w 0xdc03f85f504cd 0x5f4227813b07e6 0x18442ee826f02f2 0x147c331865306c2)) (q (w 0xcb408181f70636 0xb840ab824910ea 0x1d6c0c587b310f2 0x200c40c87d10762) (w 0x166c4a2877d042a 0x16c42540378fd6 0x272401b407f8e26 0x601280010fd6))) (q (q (w 0x6000802508f9 0x9618980c90031 0xde28b823b0a59 0x3e438c40c987ea) (w 0x14e4297413b8206 0x5aa0adc19f0246 0x3942234179804a 0x54005801106f2)) (q (w 0x15cc28c8389079a 0x67e14d812882fb 0xeb2101c3b50251 0x14fc1eb420f91be) (w 0x150c10ac8f7056e 0x136c195422f84d6 0x127c1b388990a42 0x26a44ff85df0e96)))) (q (q (q (w 0x422585110ae6 0x13cc017844684a3 0x5540c08278805f 0x3240d042538606) (w 0x99403b40c98a42 0xfd426d852d0eea 0x226406487fb0a42 0x251425a849f0eaa)) (q (w 0x166c4d4851113fe 0x43f187a51022 0x4b40e3407784a2 0x4b616784650572) (w 0x686425805f1011 0x129c4dc85590259 0x6da03bc25100ee 0x6643ba870d020e))) (q (q (w 0x83a083c7a5030e 0x3e41fe8867072a 0xb0429287fb0a5a 0x7ac3d2810701fa) (w 0xb1c398805f03d2 0x156c2ce84b11132 0xe740a282a50aae 0x15cc1878843128a)) (q (w 0x14441d887550f4a 0x14b4207870c820f 0x198c1b0826504de 0x624196851f111e) (w 0x1fec0fb84db0eea 0x226429180c910ce 0x177c24f82e102ae 0x41c40889a913fe)))))))) (q (q (q (q (q (q (q (w 0x1e943e487550a22 0x1dc1d880010ae6 0x14fc1ae4001816a 0x2d628d80778a3a) (w 0x1002064c0f9045d 0xe54064410788ca 0x119437d40c983ee 0x51605380e4825b)) (q (w 0x10e20f4c91f0499 0x15cc1c4817d05ba 0xf341bc417d894e 0x15640eb801103d7) (w 0x5f421c80d50a0e 0x32206ac4a70712 0xaf436940c98b0e 0x1fdc45a817d83ee))) (q (q (w 0x94187858b0fbe 0x20342cd894510a6 0x20fc3ce857f0b8e 0x1f1442b80570002) (w 0x8be02b800110a2 0x9464ff84c908e9 0x60008057045e 0x8e2117c0f90d95)) (q (w 0x1741054239862a 0x97602a86888417 0x2492133c0550fe5 0x741c1405580aa) (w 0x176a00ec3ad0752 0x2422134c0c10166 0xb64017426b872a 0x9e61b187bc805f)))) (q (q (q (w 0x8ba143c0bd0679 0x2f44a4429b8e0e 0xb66211879a857b 0x251216ec187024d) (w 0x25ec2c74303804a 0xc6647584348627 0x16d218dc0c50245 0x43c15f432b83e2)) (q (w 0x26c429f844c866b 0xcac07582b6869f 0x2ce14280b30182 0x15ac06589eb12b1) (w 0xd9e24d89ba86c7 0x15821b7c0f11291 0x1be21d8c1dd03be 0xafa1dac1a5031e))) (q (q (w 0x15a411e404d809a 0xf5e00087a0847b 0x117c1d280e5038d 0xe7c1e641c7884a) (w 0x129c18a81c507c6 0x1e7422f87b1038e 0x1d4a0e3c0130f42 0x15cc05780bd005a)) (q (w 0xe962be885c805b 0x35622f84c301a9 0xcfc18043e390c6 0x6343a9870b062a) (w 0x15c41d28313030e 0xc040c283128603 0xf8c2b484a7074a 0x1dcc3f0872f005a))))) (q (q (q (q (w 0xb61b380d50996 0xb4180c05f1081 0xd9c06a872f0f8e 0x155c2ac802e805b) (w 0x265c28c85b313b2 0x129c06a802d0712 0xb040e3857104a2 0x1f82016c00106ce)) (q (w 0xbe02b80c50582 0x1b642c780570749 0x15c3f0856f0c0a 0x354180812881ab) (w 0x1cbc01788630582 0xbe01680570f8e 0x3560c384cd0ee5 0x15c39783cb0ea6))) (q (q (w 0x1314288802f005a 0xbe1608902805b 0x201a0e3c0591275 0xb2128c99700ae) (w 0x277c47a402d858a 0xcfe20881fe8603 0x1f7a1b3c5471155 0x48a1e5c5670ad2)) (q (w 0x10fa00dc1270036 0xecc1c483e3894a 0xbe41b243f38aee 0x15ec07188ce86cb) (w 0x29e053811a8803 0x7fe26a84cf03fd 0xec2207c0010fc1 0x1eda1d8c4250ae6)))) (q (q (q (w 0x1ac43d080010b86 0x108e009800f0012 0x1e921d8c59b0761 0x1ac421184c50b8e) (w 0x108e009800f0012 0x10942c6810f1389 0xe441d4443988c2 0x10f62c483b08753)) (q (w 0xf32228c5671221 0x253223ac4cf09aa 0x11f60ef81d90ae2 0x8aa211c4230f65) (w 0xe6427d422b8172 0x10d21ccc58503fa 0xd5c3064483883e 0x1eb43c9853f083a))) (q (q (w 0x1c6c32d82fc86af 0xd5c47e84350912 0x52c15182d1046a 0x179414287ad0f26) (w 0x1ae436a88c30db6 0x16142b7858f0da6 0xa8e0e88422846b 0x1d0415185c10f6d)) (q (w 0x11d41e782350196 0x3c00980090d6a 0x1e943d9842306b2 0x4c35a8761098e) (w 0x1e0a151c009001e 0xa8e15182d187a6 0x223c369858f0f65 0xa8e2c2856f0546)))))) (q (q (q (q (q (w 0xbf626884d70799 0xbf41c4892709e5 0x7642bb84d109ae 0x1c74230842503be) (w 0x4c35a82a30d5a 0x77e3b0800f0012 0x2bc0688a2d002d 0x34600780090026)) (q (w 0x13c1e9809d0785 0x1e9423281370d46 0x4c10f83230b82 0xa54114800f0012) (w 0x18b432a8423036a 0x163c36d85e501a2 0xa1421687b70b0a 0x253c353409d8e3a))) (q (q (w 0x4dc220804f06f6 0x2400984650952 0x17043d24229801e 0x34404e82290547) (w 0x1b6c36c85e50cf6 0x161400087b70b1e 0x1c743b081b5050a 0x2763d9842d0846)) (q (w 0x274068c5690f65 0x163c0fb869a813b 0x2400988390d46 0x3a4114c585001e) (w 0x77c14280d1013a 0x34601187b2813b 0x2760ef809d0f3a 0xa143d081030451)))) (q (q (q (w 0x131415141df8ad2 0x77c2c483b10f6e 0x3c00980090d5a 0x4c0048839013a) (w 0x9c43db41df801e 0xdc438d83bb03a2 0x32c066882d0e82 0x11d43d283cf046a)) (q (w 0x1e4c0808175098a 0x163c36a83590f5a 0x1e0a066c5850ad2 0x108c06682b703ee) (w 0x8c35a809d050a 0x163c36d865503be 0x4c00488390ad2 0x19541688585001e))) (q (q (w 0x20e42b4858f0db6 0x161400780130012 0x3c0048013039e 0x1e1a04ec4230e3a) (w 0x1c74211809d058e 0x9fc20a894a813b 0x17435a86df08ea 0xfbc29f83ad07aa)) (q (w 0x19ec27d84f90a36 0x1b4c36c85bb0d72 0x15a43cc83910b1e 0x1b7435b857d03ee) (w 0xb1c16288390d46 0x3c0048013013a 0x1e1a04ec4230e3a 0x2bc06284310f2a))))) (q (q (q (q (w 0x33608e81d903ba 0x31406685750f0d 0x73e2548440819b 0xf320ecc4a90801) (w 0x26fa0efc4a50932 0x17c0b7422988be 0x9c622f843e846b 0x22020e7c465039d)) (q (w 0x105c27742a38002 0x163c2b2873a85a3 0xd8a17ec57f0002 0x7dc490432385f6) (w 0x7a614281e886af 0x161c0fb83950429 0x7f41fc8126842b 0x17c4cd405380a6))) (q (q (w 0x12cc250800a86c7 0xf5602f83128763 0xbaa1eec3dd0a59 0xbec14e42eb894a) (w 0x24a40b843f9817a 0xf441c1416982d2 0xc262b783088803 0xdb20e7c0d9039d)) (q (w 0x294028805f07b2 0x99c09481610866 0x18142f186910246 0xe144f140a5817e) (w 0x7260e4826c84cf 0x1f8a136c05f0f81 0x105413b436d898a 0xf6600280e484ef)))) (q (q (q (w 0xf0a19fc40b067d 0x5241b4443180ba 0x934487889e88eb 0x121e01187ea849b) (w 0x9fc3f284310e01 0x1704051443184ca 0x11c2051c7eb07be 0x175c318871b05aa)) (q (w 0x185c30f81fb0462 0xe9c2f983c3040e 0x1b643f387d906fe 0x1ae436d862d0caa) (w 0x159c2c0858f0da6 0x174a0fdc39103ee 0x10dc34184930142 0xe4415981fb104e))) (q (q (w 0xe642a0853b0a7e 0x7dc27b81e709f6 0x144c296851b0fca 0x18b432a87e70fb2) (w 0x1ae436a88c30db6 0x159c2c0858f0da6 0x1f841b680a3079e 0x1b6c3168431090e)) (q (w 0x1fac2b385810b1e 0x1f840ff87d50fba 0x1392050c2c5090e 0x14429f83711362) (w 0x1d14189845108f6 0x14540e8802f07ca 0x25dc2e087ed0032 0x1f8c3b283cf0322))))))) (q (q (q (q (q (q (w 0x1f9c26284d903fe 0x121c3f085890f0e 0x1b5446186db0c0e 0x1b6435586d30d72) (w 0x28439085670b1e 0x1f941a187eb0afa 0xb2a00cc0a10596 0x5541ce402f8686)) (q (w 0x8c3ef405184ea 0x28623184650fc2 0x238201cc039135d 0x103c0d740a384fe) (w 0x26a40ff41af8896 0x1fac1b685c10fda 0xb5600683d883f7 0xdb61d684010755))) (q (q (w 0x26121ccc3851309 0x20c04d439d8aee 0x57c0a489068107 0x23ac47e415f84e6) (w 0x230c35785e50196 0x186c22142738d52 0xd3e1f6834e874f 0x50c15f80890305)) (q (w 0xf41f540898522 0x1d4a01ec5130aee 0x50e3f0872f017a 0x1be1c3806f07d5) (w 0x218a050c0a10fd5 0x8120c1c85700ae 0x26021d5c499094a 0x129437143d9817a)))) (q (q (q (w 0x163419a43e58932 0x8a62128228866b 0xd921f6c57d0b1d 0x161411043658ada) (w 0xd3e2c1834e8443 0x1ca20afc1c102bd 0x16140f344019432 0xaf62b482bc83cf)) (q (w 0xe2218c5671291 0xfdc11140398b0a 0x14e07a80528447 0x20644068023101d) (w 0x15b417d88a281eb 0x14444ae8944886f 0x43e944438ae2 0x114c44d823488a3))) (q (q (w 0xc742ff44538836 0x195435c888a863b 0xfb4231c6db0da6 0x2202238c57d03ee) (w 0x126445844878046 0x3741334497884e 0x13240ea449f88ca 0x125e4378497093e)) (q (w 0xb1c40d85c71101 0x128e163898e893f 0x3b224bc49f092d 0x10cc21a841d083e) (w 0x1314251886e81db 0x125c42c848710ca 0x974094441d9102 0x942db425d8246))))) (q (q (q (q (w 0x7fa24bc59b0f0e 0x1e1c01285df07ce 0x7fe2c484970b12 0xda20e1c2eb0385) (w 0xe3c4c4402f805e 0xe1e1c38440871f 0xf9e01184c50fc1 0x1fac2e185c70121)) (q (w 0x19606b80648123 0x26a00ec66b0039 0x1c1c45240d780e6 0x131426687e10eca) (w 0x1f7c27381c2892f 0x2443eb87b90032 0x3cc4be449f89d2 0x1ee402c84c50fc2))) (q (q (w 0x73439087650e02 0x15f40c281cb0372 0xb43f685650fca 0x128e3f580910fae) (w 0x1c8436985bb092d 0x128c27580a10b1e 0x159425f833f093e 0x1f942be802d0fda)) (q (w 0x28604887d70fd6 0x1ee40fd80190fbd 0x1f8c2e087ed081e 0x1fac04887d70142) (w 0x2862b881fe8033 0x6be3f581af0fc5 0x17043eb80a10fd9 0x1f843f187eb0b8e)))) (q (q (q (w 0x11940e140a1835e 0xf9c3ef41af8142 0x6be05087eb035e 0x1f52048c0910fad) (w 0x1d2a0e1c0190536 0x15941e587ed114e 0x2820fdc0a10fd6 0x70c2c741ff898a)) (q (w 0x7fc3f087eb0b02 0x6600c87d503f6 0x6439088e5035d 0x28426f809106b2) (w 0x16c0c6897c8033 0x4b420889968123 0x13244cb40a189d6 0x12fc05084a5025b))) (q (q (w 0x126c255812c8143 0x62096c59b1372 0x258c3b941af858e 0x2920e1c3250692) (w 0xc343a9849501aa 0x70c1b482cb05c2 0x18b442e83c304ca 0x51c36d86d90caa)) (q (w 0x47442087c700be 0x2962c082ab0aca 0x40431980930ba5 0x1dcc198833301f6) (w 0xf4c15b8365099a 0x7dc36d86550bca 0x1594412885f07da 0xb1c00c82850b02)))))) (q (q (q (q (q (w 0x1f1c052872f10ba 0xc4c0c687728127 0x9fc3858059099a 0x5241f88138814b) (w 0x124424084f709f2 0x256421a88310ea6 0x15042a181e303ca 0xb8437e829d078e)) (q (w 0x1cbc06280a506d2 0x179446186b9058a 0xfb436d86d50da6 0x643e3885d0afa) (w 0x24c3fc82c10686 0x1594412885f0f42 0x265c28984f28127 0x16fc26485570712))) (q (q (w 0x79441884f70a36 0xa742a081e103c6 0x15dc412885f0dfa 0x104401e40d58afa) (w 0x13241c489970a96 0xf605781430952 0xf405288ff01a9 0x1b6c36985e50d72)) (q (w 0xb142be83ed0e5e 0x162c25f801910ba 0xf0a01ec7c70582 0x296132827f122e) (w 0x24c42784650141 0x4b443285c3101e 0xda409f80188143 0x1b6c31680a5003e)))) (q (q (q (w 0x1f1c01e83ed0ff2 0x1cbc049884f0aca 0x148c01ec7a110ba 0x14b413a803c8127) (w 0x13244cb84110a26 0xfb201ec093097e 0x1f1c42e896313be 0xd0c1a487730ff2)) (q (w 0x284397803d064a 0x21942b285c3101e 0xc041db403d825a 0xfd41c4884e8127) (w 0x14b4065823308e6 0x148c3a9855303c2 0xc5401288f30296 0x27fc4a282e102aa))) (q (q (w 0x1b6c2f2851100a2 0xfec00c8569076e 0xc0a050c59b0f42 0x1e8405087f90b16) (w 0x203c43280a18b36 0xf442d85c70b82 0x15940488840807b 0x3c42be81cd0e16)) (q (w 0x1cbc42d81b90ee6 0x28443285c111ce 0x50a052c03d06b2 0x1f1c02c83130582) (w 0x15940c2857d0e5e 0x1c2c0e2835911ce 0x2943fc803d039a 0x28443285c110b6))))) (q (q (q (q (w 0x4b442d403d90ba 0x203c2e185c710ca 0xc3c00c403d807a 0x3560b9897e814b) (w 0x522096c48b10b1 0x21e0d88165010e 0x20ca09cc3450291 0x121c42c413f89aa)) (q (w 0x150c237414390ca 0x31418d82970c02 0x596160801882ab 0x214a0d8c57f0749) (w 0x25f20dcc85d0046 0x3cc39587c30e4e 0x6140e581cd0e56 0x15fc016884d0aca))) (q (q (w 0xbc06082168387 0x113c38482ed04fe 0x71c1dc889d05b2 0x1b6c36986070b76) (w 0x1cac07987c307da 0xbac16084650032 0x159442388450386 0x21042bf802d109a)) (q (w 0xbe266876f079e 0xbc25f84c90765 0x130c25e83b2805f 0xef41e083f28387) (w 0xbc22f84250386 0x8c2628840805f 0x2502017c02f107e 0x6cc13a81810292)))) (q (q (q (w 0x7ee20e873a8387 0x7fe244848f0ea1 0x216a050c0010141 0x31444a42178002) (w 0x6444b242338ada 0x2a14bc84d0efe 0x5c214dc4ad093a 0x18c1bc41218242)) (q (w 0xe1a031c13700ca 0x7aa032c00b0762 0x125412641378016 0x3c414b41eb817e) (w 0x4de0088136849b 0x3ac15b88910469 0xaac02286330656 0x14dc20f81e3050a))) (q (q (w 0x24540aa83310666 0x15b40788191107a 0x2882075c489018a 0x1002091c1230c8e) (w 0x18cc05981e903ca 0x7c42dd82ab008a 0x3e42c3888f056e 0xd7c21b40b3850a)) (q (w 0xd940594155817a 0x2322059c2850ada 0xc3400c41e988ce 0xbac265820483e3) (w 0xd643b182790982 0x10fc267838884f3 0x1f1c21284d508ce 0x2704160c0010ae6))))))))) (q (q (q (q (q (q (q (q (w 0x8c3e842c78fa2 0xb660bc87d28597 0xb2c3e38589139a 0xb1e3c182c70f8a) (w 0x1f1c22c85c105b1 0xb2e3e887830046 0x166c01284d503d1 0x1f443c185c10fa6)) (q (w 0x170422841e98b12 0x1f143e881e90f8e 0x12e20f4c2c70596 0x254a0e0c1c104fe) (w 0x6044b842c788d6 0xb6626483aa8597 0x16041b742ed89d6 0x15fc07980908603))) (q (q (w 0xc362a4863e8607 0xe5426688a50ec5 0x163c36985bb0f96 0x1c7c2bf84510aca) (w 0x1f4422f88b90f8e 0x10b43e181e90f92 0x1f2416c82d0861f 0x12fc10242d183d2)) (q (w 0x81617582ed0816 0x2462c080f10121 0x159413c83030f8d 0xb4437f82c10fa6) (w 0xc3c10281cb0e3e 0x1f443e181e90f92 0x8160f487c9098a 0x1f1401184c50f8d)))) (q (q (q (w 0x7a43e487d1040a 0x7660ec801883d3 0xcea102c0e30031 0x9e626a89ff0956) (w 0x170c0f4c1e90f79 0x413c87c68583 0x9e63e882c10fa6 0x9e43e485c703d1)) (q (w 0x148c06d85be83d3 0x16fc01b82c881b7 0x7a43e840378b36 0x12cc1c2844083d3) (w 0x38e071812084f3 0x12a414d829901cd 0x4862a4895c81cf 0x6214cc3170031))) (q (q (w 0xaa400c40dd81ba 0x39614a80e48537 0x62154c5790031 0x15d400c40df81be) (w 0xb262bd80188583 0x62161c2c30031 0xa54167428f851e 0x7b614a81ec859f)) (q (w 0x62153c2a70031 0xa544ad415782ae 0xb6640f801885a3 0xc82176c9790031) (w 0xa5410e4303852a 0x84e14a8212843b 0x512069c0d30031 0xa540b44145852a))))) (q (q (q (q (w 0xb5614a82d482d3 0x62187c41d0031 0xa5401b41fb83f6 0x660718018806f) (w 0x218a071c29501cd 0xa1450940e7807a 0xcc41998634852b 0xc2ec85fd0212)) (q (w 0x42602d83d88007 0xaea060c0c10809 0x212a15dc0110016 0xf7c37143179316) (w 0x1714440431b88e6 0xa6a19dc0010643 0x110c1f0855b0062 0xaa405282a5128a))) (q (q (w 0x15e02b84868063 0x29625284991265 0xadc15980390005 0xc62154c543083e) (w 0xc662b788d91186 0xada0bac17511e9 0xada0fac1f50202 0x218a0bac28502ea)) (q (w 0x2884401433f8002 0xf7c25d4345858a 0x10a4213813686bf 0xdbe0c68774826f) (w 0x1321c3c1530b7d 0x1714436404b8096 0xe960b28818809b 0xcf21d5c1f710e9)))) (q (q (q (w 0x56413441f383e6 0xb3c102415984ba 0x9762a48559058e 0xc2219ec57712a5) (w 0x89606582250a86 0xc261db88cd0a1d 0x11f2050c4c50141 0x60a1bbc00906ee)) (q (w 0x28417941838572 0xae619884488143 0x7634184090039 0x4b60ff812d0eb9) (w 0x7fe3fb80230ff1 0xbce02f845706c5 0x16fa1d9c3190da9 0x2743d4426384c6))) (q (q (w 0x42c0868838813b 0x79e0fb81e68217 0x5721dec5c10da1 0x192444785e302ea) (w 0xe5443341758c8a 0x1b4c2dd844d0783 0x219a1e1c581116a 0xf0c29f83c1134a)) (q (w 0x160445a86d30d72 0x1dcc266885a8783 0x621e1c18f0352 0x976259825d04c6) (w 0x136439780230e5a 0x134c26d889700e6 0x108c2c5828f057e 0x5fa131c73906a6)))))) (q (q (q (q (q (w 0x1cb40bfc4db0762 0x34c367802300da 0x45c08a81110e5e 0x1bd4217873904c6) (w 0x68c0d582c3032e 0x34e1ac818509be 0xc9a088c5c30e71 0x104c06b411581a6)) (q (w 0x65e209817681af 0x65c04b807302ed 0x62408880c2812f 0xb0c06981150e32) (w 0x66c0c781508187 0x35c15d40d38186 0x96c13084bf0992 0x1dc206bc4cd0402))) (q (q (w 0xaec01184ad0032 0x131425f84c90786 0x54c0388351030a 0x1df41da818f0ec2) (w 0xed40c280d7055a 0x63c14780d3099a 0x21413e40198186 0x12742568011081a)) (q (w 0x5340b6408580e2 0xd3414c8071010a 0x34266876102a6 0x10c0248096801b) (w 0xed400c800d057e 0x162c0c2828f099a 0x3606980c3031e 0x1cc011825d10a1)))) (q (q (q (w 0x1364436889910b6 0xd4c16d84d309b6 0x1d543d2870d0eea 0x6141ac828f001a) (w 0x6a40d2811d0b16 0x36061819b031e 0x21b4011817f10a1 0x216c0e9806d01be)) (q (w 0x1d543868775022e 0x66c00684cd0033 0x30c0d281a9031e 0x12fc26482ba8093) (w 0x1db405380ab0c86 0x10404b406d926a 0xed4262806d008e 0x66c00680190092))) (q (q (w 0x4740d281a9031e 0x640a881850186 0x6a40c7819b001a 0x1ce2006c0c3034a) (w 0x1ce200cc77d031e 0x1ea2020c75b0336 0xdd40f486a70192 0x46c31b86b70d6a)) (q (w 0x7740ed8359099a 0x1b3c2628375043e 0x13240ef4047820e 0xf32023c375008e) (w 0xdd4023840b097e 0x170c3594047870a 0x11c3c788390002 0x11e26286b506ea))))) (q (q (q (q (w 0x1ad402380d10d59 0xef4023c375098a 0x1b62be87a88093 0x5c0d48a270d61) (w 0xf84066826d07aa 0xddc04e86a703d2 0x1b441bd87b70a22 0x159c1ba806d008e)) (q (w 0x1b442e088390d5a 0x20e2023c839008e 0x10f41eb40498092 0xdd402380490f6e) (w 0x126359847d008f 0x1ad4036c58902f1 0x21635980490002 0x20e204bc0010d65))) (q (q (w 0x1ac43d886d10b8e 0x1ad43598047010a 0x1b43584085812e 0xf2404282510b8e) (w 0x1241e283bf0d66 0xf242628250812f 0x21402483c5077e 0x1b8c35980970da2)) (q (w 0x1241e283bf0792 0x1260098048810b 0x15a04bc1af0741 0xfd418d40a79262) (w 0x30e11980568157 0x702032c0e100c9 0xd1c4d340cd882a 0x34e2b7829481a3)))) (q (q (q (w 0x15a06bc58b070d 0x15bc13940df8d1e 0x41e27f890481c3 0x24a088c58508c5) (w 0x4e404340938b02 0x14e2c28052810f 0x18a044c34b0111 0x7ac02b40638376)) (q (w 0xe0a08002822b 0x226408dc5c10109 0xf141e483bf098a 0x5060b286b08273) (w 0x10fa09cc1391071 0x8a422f80e501c6 0x170c41c40e38aee 0x5360d7823681cb))) (q (q (w 0x4740a8c09d0271 0x794182416d8d6a 0x2bc14e82a100d6 0x119400b844505f6) (w 0x1ae408d86d1039e 0x1b4c1bc83950bca 0x163c04e86c70db6 0x1a841b585770d4e)) (q (w 0x2142b2811d008e 0x5340b6857f03d2 0x54435a409d810a 0x274356811d0046) (w 0x3a431b409d9072 0x1704368802f046a 0x77410f80850d6e 0x1b6c30386b103b6))))))) (q (q (q (q (q (q (w 0x53604e86cf028e 0x15f40a682ab003d 0xbc409c809d1072 0xd641674151810a) (w 0x15f437e8285029a 0x31409c883902a2 0x4e20a6c09d0d9e 0x4e60f4814d0f52)) (q (w 0x38a0a6c11b1071 0x11c212809d0986 0x4e4356814d0da2 0xe7c09b80a881c7) (w 0x11c25481c505d6 0x3cc0c3815a8153 0x38c35a84cd0eda 0xbec04e86cf017a))) (q (q (w 0x5e0548017010a 0x21400b80e50d61 0x7b429484f2802f 0x15fc45a40a984f6) (w 0x7a2072c0e30d6a 0x181c092813780be 0x1db407980e50db6 0x1a9c07186b5099a)) (q (w 0x4e604e86cf1072 0x111c20c851d0d8d 0x39436985bb0aee 0x1a9c07186b5008e) (w 0x139c09c80af1072 0x15dc2794017802e 0x5c08d86d0808f 0x8c35a40179072)))) (q (q (q (w 0x20e400b86ad01c6 0x2142e18140802f 0xef2071c839002e 0x2160428839098a) (w 0x38c35b80c90d8d 0x21435a81e90d4e 0x120a042c09d0d9e 0xb2414d409d8ace)) (q (w 0x3961ca88a481c7 0x9c208dc4d90ef9 0x16ec0724139884a 0x1ce406482d881cb) (w 0x50643a884b08ca 0x592041c15f0105 0x8620a6c02b03da 0x7140b3816305be))) (q (q (w 0x13cc2a5802900f6 0xa62bb8095029a 0x13b408486c109e9 0x1d6c27981650a36) (w 0x9ec03c82410a5a 0x1c4c20883eb0052 0x200c1ca875f0f66 0x119439c81e90192)) (q (w 0x4e443188751096 0x144c25283850aee 0xafc16882008053 0x5940a2836905aa) (w 0x154c2af854b04fe 0xb4232857709e6 0x7b40a0402d839a 0x1cc03a8095005a))))) (q (q (q (q (w 0xa4209806f07d6 0x7a406488030a26 0x15dc09c88630f66 0x119439c84a5070a) (w 0x72014c8751096 0x5841d68485069e 0x16ec35c867905ea 0x17fc30188810c16)) (q (w 0xa9c09488db0c02 0x21e426f83cf015e 0xb602f8395106e 0x91a03cc31d0251) (w 0x81c3be80e903de 0x181c31681a1024e 0x176c337836d0cfa 0xcc03c80bb0162))) (q (q (w 0x155420c842906f2 0x7b4147802d088e 0x20dc3d9842d03c2 0x17c0148819072a) (w 0x119439c80c91006 0x4e443188751096 0xb625283850aee 0xd741d683ef0039)) (q (w 0x1e435c86790842 0x2bc09485ff0c06 0xb427984ed0a96 0x1cc03a80410eb6) (w 0xf3c03783eb00ce 0x20dc43c842d09be 0x4e44318875072a 0x206425283850aee)))) (q (q (q (w 0x1ce4425805f0052 0x144c209808d08ca 0x13341b98888805b 0xb438981a50067) (w 0xe54232873900be 0x15dc09c886310ea 0x206442584a5070a 0x26a014c1e90052)) (q (w 0x7b2016c09f007e 0x13cc1f582410056 0x1cea015c4110a26 0xec092403f8002) (w 0x133c44c4035806a 0x10626c87748077 0x133c1fb833d1131 0x1be4e189ce80cf))) (q (q (w 0xb143fd83c11085 0x89c0f4886d035e 0x112c436821710de 0x1e6074846c80eb) (w 0x1b203dc1d70ea9 0x92036c2170f4a 0xd5c0f440258b12 0x2560d780e9011b)) (q (w 0x1624212846100cd 0xf4c0fa800280cf 0x1dd40f4836506ae 0x19c42880b909b2) (w 0xa7c0578021012a 0x1b6c32a85e50296 0x15944348285076e 0xb8422588670afa)))))) (q (q (q (q (q (w 0x862f781af023a 0x13dc12483f105ad 0x7bc0a481e309f2 0x125415f875503d2) (w 0xc6414e82830a82 0x20a406283c70542 0xd0c17087a510d2 0x210c127892a80cf)) (q (w 0x13e427b80350dc2 0xafc0f481ef03c6 0xa8414e82830a82 0xd0c43388691052) (w 0x22642598398806b 0x3442a485a109aa 0x2bc05e87550292 0x1e940338851006a))) (q (q (w 0x19e170858910ce 0x63402785450e19 0x314218816f030a 0x116c44c806510a2) (w 0x9d406885a109aa 0x1dd447787550292 0x44c08c81170da2 0x179435c806701d2)) (q (w 0x1b5436986070c5a 0x15943d288b50db6 0x1cc42c488670afa 0x210a033c1650042) (w 0x61c078897d026e 0x7c426c87550eea 0x1fec433857d0aca 0x21bc010873100ce)))) (q (q (q (w 0x3c411081e8812b 0x25404dc4d90eea 0x8439880670ff6 0x102010c86710de) (w 0x26c433404181e2 0x794249830880cf 0x7dc1e983650006 0x17943168655050a)) (q (w 0x3ec08083b70db6 0x21a426c877503d2 0x19c046844b10ce 0x15f41db86db0caa) (w 0x24642e8406790ce 0xda436281850036 0xa2c192817b0746 0xac428d83f104ae))) (q (q (w 0x195423881e7056e 0x15f42c786db0c0e 0x1cc40f4804103ee 0x1e944148067035e) (w 0x6e2c488670aca 0x1d54020c0a30e19 0x1b6c30382bd038e 0xe244c24067916a)) (q (w 0x2bc10988510966 0x28c38680590626 0xa1a046c8990e62 0x3bc046875505f6) (w 0x13540c2877500ce 0x97c26c85490b42 0x20a4100824901a2 0x17942c4856510d2))))) (q (q (q (q (w 0x219c2be88b50db6 0x1e421b40678e62 0x22d436d85e5057a 0x22641d8800680f3) (w 0x3f426784d5010a 0xafc06882930522 0x13641a18589075e 0x3a40e340078f4a)) (q (w 0x84c42880070eea 0x1c3402c8313015e 0x1e43aa84d90146 0x22d436d86070aca) (w 0x19c39888670afa 0x1624162816503d2 0x13641b740078686 0x6141b4827f0e1a))) (q (q (w 0x13542bb808c80cf 0x1d541098851099e 0x19c02c83d90626 0x1b6c30381e90686) (w 0x219c2be8165116a 0xd203cc2c50e62 0x18b42b282fb017a 0x181c36986b90bca)) (q (w 0x219c2be88b50db6 0x28c03c870c811b 0x1c08c808d0eaa 0xb14398816500ce) (w 0x8400d87fb0686 0x1e43785650b12 0x23c26d80890595 0x1644be80f30eea)))) (q (q (q (w 0x2343aa80a30e1a 0xd0c433857d0aca 0x7a403a873102ca 0x1d5200dc7a50b16) (w 0x6340cc8775127e 0x9ec38685a30522 0xda413f82750302 0x861a187a5030a)) (q (w 0x25f43aa80590081 0x8400d80e9057a 0x15941a1816503d2 0x1d439888670afa) (w 0x1fec07c82b48037 0x219c2be85650036 0x210a00dc0750e62 0x163c1178021872a))) (q (q (w 0x1cc4433857d0aca 0x113a020c86f00ea 0x156416340218042 0x52429180d1128e) (w 0x2bc05e820d0eaa 0x3a407980350eea 0x21442be87a50042 0x162c00d82e10046)) (q (w 0x1b6c2f2862d0c0e 0xfb436986b90b76 0x216c03a873110ce 0x1043fd81650aca) (w 0x1b4437800710b6 0x55c1ef80da800f 0x166c28a89b50b66 0x1e9401d801b8582)))))))) (q (q (q (q (q (q (w 0x21bc10b858909aa 0xd626782168043 0x1b542f288c30449 0x219c2b483ed0db6) (w 0xd444c89a910a2 0x226403d821709aa 0x166c4088021006a 0x170c437821709aa)) (q (w 0x24ca003c0071022 0x13542c4801b099e 0xecc1f64021804a 0x32c40980358ad2) (w 0x133c49989a9101a 0x9543a482e108f6 0x8401284d513fe 0x3c024402182d6))) (q (q (w 0x8401e40258012 0x170401285c70002 0xd0c0514021800e 0xc0419c88050e2a) (w 0x1dfc2b38191018a 0x7a4216814309b2 0x1cec0a386db0c0e 0x24a01dc8770afa)) (q (w 0x20141b481f7064a 0xec16281bd03d2 0x1062e08877131e 0x201407881e703d1) (w 0x21dc02081fb02ca 0x13643bf852d0a36 0x17044c7842d0286 0x59404888048093)))) (q (q (q (w 0x159c020805983f6 0x10b40a184d90efe 0x1c542e0884d131e 0x1062e08049082a) (w 0x12626784d50021 0x122033c4cf0021 0x8421681430082 0x19a020c0070b82)) (q (w 0x170421681430a26 0x10b40a1804109aa 0x10600385c10042 0xb1441181f71009) (w 0x159c02e80590076 0x13643bf88770afa 0x1c54426842d0286 0x10413281e904fe))) (q (q (w 0x8400385c1131e 0x144c1ee84f28077 0x135400881ed0083 0x34426785490aae) (w 0xbb418882750a46 0x940a7803b0292 0x50c2c48005131e 0x1c2e08021085a)) (q (w 0x2fc0ce83d48077 0xcac15440498ace 0x23f404e88050a7e 0x230c35c81e5058a) (w 0xe5c17b82e70caa 0xd436d86d50da6 0x25c39d80cb116a 0x7a443b857d0092))))) (q (q (q (q (w 0x15c43e883b109a 0xec3ae842d025a 0x1c010898f0b82 0x56402a874c806b) (w 0xe544c3826b09c6 0xec162803e8077 0x1b641e786070cf6 0x134c45a80110db6)) (q (w 0x136c2be85c102ca 0x25c0be83b68093 0x213402488050192 0x263c3bf897f01ce) (w 0x1260f485c11076 0xfc04b80c70c25 0x1560738901072a 0x1661c484b30739))) (q (q (w 0x1d7426784d50022 0x15a41ea80af017a 0x14d42f3406790b2 0x3c414b897d0bfe) (w 0x19c0b2880503ee 0x5cc2be819100be 0x2a42964067909a 0x13b428d80d906be)) (q (w 0x2042898953087e 0x441c4838d134a 0xfdc22e86b9100a 0x43436982c5099e) (w 0x25c39d88b508c2 0x1542c4842500ce 0x21640028577109a 0x21dc02488770afa)))) (q (q (q (w 0x263c2e0803503d2 0x2132002c0070042 0xfb4162880502fa 0xfc04b88770ad2) (w 0x19ec01d8164806b 0xee36d86d90c0e 0xec024c8b502c9 0x136c26981d5079e)) (q (w 0x32448088050efe 0xd42bf883b10ee 0x1704010898f01ce 0x1704010884d000e) (w 0x3a41ab4035800e 0x1b6c402806f0caa 0x1cec45a843908c2 0xee43b857d012e))) (q (q (w 0x25fc02ac1730499 0x162401d86db0c0e 0x2644448805480cf 0xfb429a84d90efe) (w 0x21dc2be81f700ce 0x122033c5890076 0x80415f40498afa 0x2614186854f01a2)) (q (w 0x1d740ea84b3070a 0x59405e84d5099e 0xa5c09480e9015e 0xd0c2c4877f0322) (w 0x12436d860701aa 0xec02f8067100a 0x264201dc58910ee 0x25f44478535016e)))))) (q (q (q (q (q (w 0x160402a81910bfe 0x2132024c0f100be 0x170401a88590076 0x140038021131e) (w 0x81c02e8714800b 0x213429681e1082a 0x13540ea85130082 0x133c2df85490aae)) (q (w 0xd62c4802502f6 0x6f40a4832906d1 0x13dc29f88fd0eba 0xc9401a851b0a46) (w 0x24c31688c30d72 0x7dc36d86d50da6 0x20142c0887707da 0x9404b873b058a))) (q (q (w 0x10b40a185890ace 0x25fc024884c804b 0x25fa01ac42d0286 0x21dc2be83130322) (w 0x10b40a18567018a 0x2014426816500be 0x17040028025006a 0x7a40038021131e)) (q (w 0xf4003c4c5000b 0x7f407640018002 0x50c2e180f48043 0xf8a012c001000e) (w 0x11340ea83890832 0x11942bb84c9097e 0x21dc1ca8025000a 0xf445a86d30b76)))) (q (q (q (w 0x1c0d885c3061e 0x42e1884d0002 0x3742ae802a806b 0x15dc1c48267087e) (w 0x294499803b88ca 0x1401a84c9097e 0x16ec4914025804a 0x202407985ff12fa)) (q (w 0x13343bf818f026e 0x21dc426803f072a 0x6c400080050b86 0xd6003803d004a) (w 0x13343b489f31149 0x204c39283950aca 0x9401a880b1036 0x6c401e8001000a))) (q (q (w 0x4400b4025800e 0x1cb201ac00b002a 0xfe1ca858f045e 0x85408184cd0ee1) (w 0x7fc0118285107e 0x7a4003803d0372 0xfc41f4041800a 0x6c40dc81ff0046)) (q (w 0x6bc4a18007007a 0xfe01280010082 0x11d201ac4bf0069 0x16c49d4041838a) (w 0x211439987770e1e 0x72c17580348093 0x91422a403588ca 0x1fd43fe8395099a))))) (q (q (q (w 0xd42c786d30e46 0x15a401e8025007e 0x15600381b1000a 0x1ccc3bb82b90165) (w 0xd5c43b8871108a 0x179402a84cd0276 0x163c36d86d30caa 0x9400084c9006a)) (q (w 0x1c0d8803d007e 0x1562b481e9000a 0x9140e383b90039 0xf441a784cd0ece) (w 0x1ae433d826b130e 0x1b4c36c86070b76 0x15941f683950db6 0x201439187f50ffa))) (q (q (w 0x11400084df0ffe 0x140d8803f085a 0x9402a81af03d2 0x4ea00ec007007a) (w 0x7dc1ca8111099a 0x14399872b05fa 0x1594034858e807f 0x4064884d0ede)) (q (w 0x1d5c0f88368808b 0x1c3c0c2818704fe 0x159402f809112fa 0x11443b88450eee) (w 0x7401f80f9099a 0x7a400281b10002 0xf40128055035e 0x45800e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072697),(1,17614015387373118663031096323856187396),(2,1835129),(3,1761401),(5,119860593524869),(6,100609676443681),(8,119860593524871),(10,119860593524883),(11,80273342496821),(12,711652312061845537),(13,1139545959413596212),(14,12214804534),(15,12215058485),(16,462803294968605653033946573534525131120660),(17,8120885333),(18,1572985),(19,11364333881070241357844),(20,1013429227465842808),(21,73752813938244572570746933),(22,7674638256168252833927),(23,1013416031312355400),(24,1139527266910634036),(25,68006504963752234005504008),(26,8301994213152579067957),(27,626472017597895752167242039349),(28,108210298300759652438523911),(29,68010194902617153861165209),(30,14362288214),(31,5608355181795062652952),(32,68009198652316040866054301),(34,12752175225),(35,1062973771169169572),(36,10330888333591021666326),(37,9076694405056833142919),(38,123153691902017),(40,139101174374562),(41,31132533327436932286980103),(42,12214804533),(43,8322211925),(44,65894390228328969214861460),(48,3991994022093203357795497823688881586068332548),(49,4381522934052627903213456376086673),(50,8043753310768690602117),(53,11363433064927097757716),(58,123155570753623),(59,13209409048328652120137),(62,113260906135695),(63,79172890468361),(65,36557989103176568615828316027817656455),(66,9798992004),(67,477901982886594815883943747725),(80,16980385985),(81,869299194304897169),(83,1531271707766267929),(85,14832771192),(86,959367336615452819),(90,13209409119247152111689),(96,93091567993669817861349381),(97,12544222867120810532889),(100,3800421132487614603289),(102,923344037020311688),(103,14610298723676822274079),(104,137455463833775),(105,11363577188362450542621),(107,1126030761008660642),(110,117108257234996),(111,3800421139085892427805),(112,13023838211936069525533),(113,7859159749997756579892),(114,15237474523479363805209),(115,1753174),(117,170158797699017585292819413457461854806020),(126,102266259734690),(131,4021795574921199894572),(133,968358042658701432),(138,287228386387060127503889965081),(141,14429388830),(143,4464634531227403477014),(144,138004548583588),(145,309503145738019844644566908948),(155,4899151881),(157,711652309847171095),(159,14430077048),(164,869298643609600157),(169,105015642783906),(170,37780887443024900887068680),(178,12953509940),(180,5111711971772292256281481385705525),(181,2072764),(186,420608613493348021315209816303284129079316),(189,1108016363170308258),(192,106115355779234),(193,9335065928871674323064),(207,24181209932196912868524040),(208,84629234983450636982673433),(214,123709085180024),(215,12953264180),(216,14362288247),(219,869299194304913553),(220,117661972242534),(225,66498041319243261653786772),(227,10330361345906179227665),(228,1013430876934185105),(232,139101979811997),(236,1013428127953821748),(244,40),(248,106115556941876),(249,3434472669206327475009080086338762692630839302),(250,93696104699460626541699079),(253,138546787024920),(256,11678310534),(257,18135842811238431282331656),(258,117108525670452),(261,10920801290145732263953),(263,24181209932196912868540424),(264,15839387824),(266,31133049917338539434254358),(269,1769972931565568044),(270,864795044049289269),(273,609131789255712080813857357972),(277,14647097636781151133702),(278,702645112807268373),(284,9335011874131408052381),(286,4464503908144431472665),(293,1013431426018943096),(297,76473265890690621108625570),(300,123709890470008),(307,1013428677710028948),(308,15089733919008555704326),(309,99135717629532080812924953),(310,29319587400947447055491097),(315,7563953288127307718796),(316,972894631258988692),(320,13691510904),(326,648584323548848153),(337,8322482263),(338,16980345020),(343,10367534088020646502422),(344,1396149973036613654),(353,12282175540),(356,16443416628),(358,15237474523479968129046),(361,15101165688),(366,10330316308810393894920),(369,15100477470),(370,10671292512),(373,1013428677710028960),(377,255037713018322819097787834388),(383,123708749635704),(385,1135012671898640437),(387,11363937490076401287193),(389,13826056326),(395,10330717135774769422356),(396,15384998935372755279892),(399,71334740861516989099909265),(400,138546518958145),(401,4612068869479248314397),(410,7932955736241568268441),(411,1535784103621312585),(413,65977207939137),(415,16980295800),(418,762629400515857357678808834068),(426,3210048738393241862164),(427,93696104915636158239940630),(429,106115489849489),(433,89464311009554755215458329),(434,11363757328498919055401),(435,139104798736604),(440,32039670540121858879045636),(448,12986944727637813362705),(449,1459212463857246212),(452,119861063303365),(453,200118431744044),(455,12101501009351378804744),(461,106390785328865883498029088),(462,990910129817288852),(466,100613367529524),(467,604181237950603191449312477208),(468,12101528027100852330564),(469,65974388989991),(477,15053020595190753755202),(489,11437445230550093045801),(498,1013431426489106552),(507,9076770979996205965462),(508,11363757328497979400217),(537,1531274456545656852),(539,11363757328498918924313),(541,15237474523479364001833),(545,139101375791268),(553,255041945365640239257001074710),(571,1139532216055480440),(572,2072669),(585,1333088032240345093),(654,1540287703248683081),(674,7563957791726800871560),(733,3383639),(743,1751936540138848260),(745,1787965337157812228),(752,35667112099764048268435478),(754,3547445),(765,419247152002633912475140212974032112369668),(771,3547417),(773,3416349),(774,262470492037476332793191841836),(781,977398225181523992),(789,3481897),(790,3547433),(806,62870636653085369849487502),(818,3547457),(828,3481929),(833,14610298737421724516418),(840,3514709),(842,287233222348656069942127542292),(853,3514721),(860,3383655),(881,119860593524856),(884,3416445),(915,83572547723273),(943,974935),(975,16980082781),(983,27808430103891370167140360),(1038,465525886210939919018184838516080050905092),(1041,36574359997387875794862088),(1048,2150190453584401461496005454520324),(1049,118211326083192),(1050,1139528916916486264),(1052,80273342496888),(1092,3210048738393241862152),(1095,3383607),(1097,292172589650934328110566522900),(1113,725145517147291678),(1114,206716307161141),(1121,3416405),(1123,12544348966810663755796),(1132,3416373),(1150,12544222866021097578525),(1152,31133418915280303409061913),(1161,14508622639543973983731720),(1193,9002984002601856114836),(1202,10330505466592283009046),(1224,93696104699460626340372505),(1225,5111771402567281864138860839272596),(1228,1139532215585316984),(1232,18740379517029239962648584),(1234,13208332681418425950249),(1236,16980287693),(1241,215511728767022),(1244,16980590812),(1259,1855527031841275912),(1264,9003002018649834406021),(1272,226507516461172),(1279,2072796),(1300,139102986444957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611505 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2134447856513e1 0x16e0fb80c90562 0x16c43b8565023d 0xd2400e803f0276) (w 0x1540d78045064a 0x1c01e81b103d2 0x212000c0250002 0x1e00a80110016)) (q (w 0x2e004800f002d 0x1ae428980b50a59 0x6e445a86d30b76 0xbc262803d0362) (w 0x12fc26480070822 0x4600280250002 0x5ec2dd86b90169 0x8c45a879d0da6))) (q (q (w 0x131401e81b10372 0x42c5802f0022 0xaa008c005004a 0x155c2a484a5070a) (w 0x2e009800a802b 0x1ccc3ab823d0eed 0x146c29180770082 0x5e0058025000a)) (q (w 0x1ae400b80150b7d 0xbc45a86d30b76 0xf401a81b1099a 0x1c0b28011098a) (w 0xd0c2c584bf0992 0x5e00280250002 0x1dc15f80e90091 0x181c2dd86b903de)))) (q (q (q (w 0x146c36d86d31046 0x5ec45a87270522 0x9940f4827f0302 0xf40d8800b002e) (w 0x442628035099a 0x162c01781650ad2 0x9400083430992 0x30440e4001800a)) (q (w 0x1628e85430842 0x1a005c07510b5 0x136c0034011899e 0x6c008401789a6) (w 0x8ac2fd401189aa 0x762c986828037 0x7e4197801b019d 0x9614283648037))) (q (q (w 0x12008c5890021 0x212002c05f071e 0x260098009001e 0xe72007c0f105b9) (w 0x6ec2a240138712 0x118406e89528057 0x4fa017c2c9084a 0x11e419040359352)) (q (w 0x3642bb83a6807b 0x116262886c807f 0x28a440c403d807a 0x94a024c03d08f6) (w 0x9c2ce838907ea 0x11ec15285111372 0x4a430088d90012 0xf440c884b00be))))) (q (q (q (q (w 0x1243ad819d017a 0x1260f4873910da 0x122c3ad83150f3d 0x2064436804910ae) (w 0x74409f4049807a 0x1054039808280ab 0x80a02dc0090366 0xccc30640678b56)) (q (w 0x9a4091889305d2 0x48a034c0f10776 0xeec034826905f2 0x33403f406981e2) (w 0xffc107404f809e 0x161402980690722 0x14e0c8828501e2 0xa8428d853900c1))) (q (q (w 0x236435c85bf09da 0x17fc1a180470242 0x78c0f285ab0c02 0x19c094880303c2) (w 0x4c43a80af00a6 0x20dc43c83850a26 0x162423f848d0ada 0x122442b884b00be)) (q (w 0x13643be819108f6 0x133c26a803d1032 0x220439c81e9027e 0x1c4a009c86d0092) (w 0x13140094047863e 0xe2408583f68027 0x215c30d89e1087e 0x15642ce875b0916)))) (q (q (q (w 0x14444dc831506ce 0x11ec2258571054a 0x4c4408819023a 0xfa01ec86d007a) (w 0x123c42b875b084a 0x112c436803d0912 0x1314009811d08f6 0x12cc25080068027)) (q (w 0x171401a8880807b 0x13544cc89fe807f 0x110a024c5c51102 0xdec1708543060e) (w 0x15bc1368319086a 0x2364009803510ae 0x17c09486011186 0x173a029c0bd033a))) (q (q (w 0x1b0c08384f90726 0x21d41c5813d1062 0x16b426c83db0efa 0x14f42a0828903ca) (w 0xfe40ae81610a72 0x22042b682fb086e 0x1ba435c806b00a6 0x18042ff860b11b2)) (q (w 0x4c425805f0252 0x2f40ce883710f2 0x1ce43ad886d03d2 0xff4203804680a7) (w 0x13942598513070a 0x6444258013027e 0x1ce402984d90efa 0x4a430386af10da)))))) (q (q (q (q (q (w 0x6440f4884b00be 0x21b439c84d90efa 0x4fc2678058808f 0x11c057805309aa) (w 0xa941088998808f 0x2418a851100a2 0x166051839a80a3 0x3ac17088030686)) (q (w 0x181c1bf83190d5e 0x64418b87af0c02 0x14444084d90efa 0x20640238857018a) (w 0x21b402988790026 0x1ce40f4884b00be 0x11e029886d0092 0x522028c00901f9))) (q (q (w 0x240a940538012 0x19e004825280c3 0x70a034c0090471 0x24031406b8012) (w 0x1b6004808680c7 0x102037c00901ad 0x2400840418012 0x4626280468013)) (q (w 0xffc34880210565 0xc6427286490c9e 0x161414280e101a6 0xdc2010c0cb0ade) (w 0x14fc01c84f90722 0x10cc47e837f06fa 0x193c35d86490d22 0x1614142831901a6)))) (q (q (q (w 0x5d41a240398196 0x4c2bb8993015e 0x133c21288750b0a 0xbec225811d0c36) (w 0x1df40c580351102 0x1d6c436801109b2 0x21d440c87d103ee 0x5ac44040359006)) (q (w 0x7dc01c82e105f6 0x21d401a88570fa2 0x212c3ad88790026 0x44162880310da) (w 0x8201ac4c51032 0x21e426c877d065a 0x4c42582ef0346 0x1d6c01a803f10ae))) (q (q (w 0xd2010c875008a 0xea201cc86d007e 0x149c04c403f87fe 0x1f410087130086) (w 0xfa42728335080e 0x14441a80ab0522 0x44009806100de 0x27fc26c84d50b36)) (q (w 0x27c1ef88328087 0xc2a023c133026a 0x157422e85bd0096 0xf7c27980370abe) (w 0x1634267800707c2 0x27fc28884d5021e 0xe04389804702d6 0x10c11d8243047e))))) (q (q (q (q (w 0x15c44ff816b043a 0x200c0d1835909aa 0x4c07080110042 0xd4177886d1096) (w 0xc843ad803910ae 0x1e262803510da 0x9fc010c02b027d 0x1aac2724035826a)) (q (w 0xde0ca84070ca6 0x81c01281e50005 0x1394357862d0bca 0xf4c1ab81f501f6) (w 0x1742038195006e 0xe2c2828503ee 0x112c00180350e25 0x1df408e88790026))) (q (q (w 0x44162880309b2 0xd600380551102 0xde111842b00c5 0x8201cc12f0041) (w 0x9fc01c80370256 0x220401a80030e26 0x1df4162880300aa 0x6f43e8858909b2)) (q (w 0x21e4009844b1032 0x21d40038011023a 0x12400340039096 0xe262886d0006) (w 0xc003c2a310c5 0x4e01482668023 0x862ff85430599 0x49201ac003067d)))) (q (q (q (w 0x7a402f81550042 0xc4258863017a 0x3240f440218e72 0x212c00188630e72) (w 0xe540ce8354806f 0x2f4425800310c6 0x16c14640398e72 0x13c03288391112)) (q (w 0xe43ad80ad007a 0x1b8c266886d08d6 0x136c01b880309a6 0x20644318875072a) (w 0xde39c80031096 0x15bc244869510e9 0x218c02b8739018a 0xdc42b82e50006))) (q (q (w 0x11dc01340379096 0x9ac0db837b00ce 0x236433c85110e26 0x180430183fd080e) (w 0x2f40ce8129033e 0x200c1a080690eb6 0xe5440c803701f2 0x1ce402f800310c6)) (q (w 0x9e425887503d2 0x23642dd86790009 0x100c30085ff0c06 0xe540ce819f0252) (w 0x67a002c56d00be 0x16c3898407034e 0xf403286e31072 0x1d6c05684db09a6))))))) (q (q (q (q (q (q (w 0x11ac43c8837000a 0xc431839509be 0x16425873900be 0x136c26982790dc5) (w 0x1405780bd0eb6 0x1d7c26f846b0e72 0x220443a800310c6 0x3e440181e9004e)) (q (w 0x20644318739006e 0xa417540058006 0x1443688b305fe 0xcdc061400582e6) (w 0xc431841b0e72 0x17940f984f8804f 0xc6434985410d76 0xbec24a80a70646))) (q (q (w 0x15c20d80c50ade 0x92c0d684ea8053 0x132c0f480290eb6 0xe54013886d1166) (w 0x21e441b88750ebe 0xdc07b884b02e6 0x11a442b88630e72 0x7a2002c003000a)) (q (w 0x1df439c88751202 0xc4258863000a 0x1b8c00a80d0804f 0x162c25f84c90082) (w 0x212c22988570686 0x7c43a80210eb6 0x3cc0f480a11102 0xc43180050efa)))) (q (q (q (w 0x9c43688190e72 0x3942ff81c6802b 0x21d400a827f0e26 0x143be80f31032) (w 0x212c39c800310c6 0xd4190400583d2 0x56266886d000a 0x3cc444839510e9)) (q (w 0x218c00a877d0032 0x1ce4001884b000a 0x1639c884b026e 0xa1400ac21510e9) (w 0x212c00282c51006 0x1f44001801990c6 0x10ec4eb401f9032 0x86203805d072a))) (q (q (w 0x9e438981350055 0x1ac37188750042 0x215c3ad80d909a6 0x200c23d8489091e) (w 0x136c431884b058a 0xfc00e85ac804f 0xa0200ec3830716 0x20dc216801d079e)) (q (w 0x1b413b401d90f2 0x32c3ad8053002e 0x19a4361801d10ae 0xd6c24985cf0ba6) (w 0x19d43898345004a 0x8437386290c8a 0x9c43a81f70876 0x1f4407488371096))))) (q (q (q (q (w 0x1df40da810501fe 0x7c16288030206 0x1440c800310c6 0x21d2008c0110ada) (w 0x5e1ad87130042 0x5c3be81030031 0x212c0f482c51006 0x2064002800310c6)) (q (w 0x218c19d801105c2 0x5442540118006 0xc4318803050a 0x40c17140158fa2) (w 0x218c4018015002f 0x56008886d0006 0x1c4326802d0115 0x5c40b483030476))) (q (q (w 0x7606f88568033 0x1416984bf0075 0x74008886d0992 0x212c3ad800310c6) (w 0x7c26483e4803f 0x74008886d10ea 0x21d43ad800310c6 0x79400d401d9096)) (q (w 0xd84105820903c6 0x1a74332862d0bca 0x215c20d88750a3a 0xb4c20884eb08ca) (w 0x20dc02e826f0326 0x212c3e8886310f2 0x60c44082f10ada 0x1df416288190006)))) (q (q (q (w 0x740df8015099a 0x6e002801110da 0x1b8c03981310031 0x1c4c20b84bf0392) (w 0x60c16284c90036 0x13340018005037e 0x444368015003a 0x44436801d04b2)) (q (w 0x1600480038002 0x4600280011101 0x1a00ac0c910e9 0x1ce2003c0110002) (w 0x78407140198002 0xbc09f401b8506 0x2a00ec00310c6 0xb4a005c44b0b8a))) (q (q (w 0x374003800b0026 0x7400181af1032 0x1a005c0190002 0x4e43680078b8a) (w 0x66001800103b2 0x18ac15b801b06c5 0x16142ff8603111e 0x644093800303ee)) (q (w 0x17c26c877d01e2 0x7c40ec886d040a 0x206443a80030eb6 0x1d6c42581e90032) (w 0x26ca00cc0010016 0x269427b821b0722 0xadc1b185410462 0xcc444786b90c56)))))) (q (q (q (q (w 0x244c2ff86030666 0x1df4078800f1342 0x67402f887909b2 0x7dc2c2800b0032) (w 0x21d40f480011096 0x218c022800110c6 0x7a400580150002 0x4a007c0011096)) (q (w 0x4e0008863098a 0x3c0008803074a 0x17c01940198006 0x641ca800b03d2) (w 0x200c00688751096 0x4003886d001e 0x3c40183a50006 0x7ea005c0030002))) (q (q (w 0xc07380050b8a 0x1ce40d78818800b 0xc002800d8002 0x14000833a800b) (w 0x218a002c003001a 0x2602b88810012 0x11ec24482a51101 0x1df2006c00b10ae)) (q (w 0x69c0c8871306b6 0xc943578058801f 0x3c44b289a10c0e 0x7c400784d90efa) (w 0x3e001884b00be 0x212c007801510c5 0x20640f8800d0756 0x200c00281e9000e)))) (q (q (q (w 0x215a003c0030002 0x1714001800b0012 0x7a417988748013 0xc005803103c2) (w 0x14dc4c8811a801b 0x230c44788c70a86 0x45430085ff10c6 0x15ac0f483170756)) (q (w 0x2064425800d1102 0x1d6c116819d0012 0x215c002811d000e 0x1600088030016) (w 0x2c003c00110ad 0x3600181648013 0x21b2001c0030585 0x1782002c0050002))) (q (q (w 0x218c2c2884b002e 0x7a400284c50002 0x200a002c00110ea 0x42002c0050002) (w 0x3e2628001009a 0x2401180030e71 0xe002800f01ce 0x3cc42582af0341)) (q (w 0x39c20d800110ea 0xc007800b000e 0x13402b400383d2 0x133400980010012) (w 0xe00180010efa 0x14000800d1031 0x6 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h64 h92 h111 h114 h116 h120 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u114 Z2674 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2684 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2685 114) 116) 120)
  have u84 := (R u120 (R u116 (R u114 Z2686 114) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611505 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4060,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z985 u84 84) u115 115),Z2018,Z3433⟩,⟨⟨(R Z326 u5 5),(R Z4165 u124 124),(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1229 u84 84),Z2335,Z3663⟩,⟨Z529,Z1529,(R u37 (R u21 Z2716 21) 37),Z3901⟩,⟨(R u111 Z763 111),(R Z1735 u50 50),(R u57 Z3003 57),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4081,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),(R u57 Z2076 57),Z3498⟩,⟨(R u1 Z408 1),(R Z1311 u28 28),Z2362,Z3739⟩,⟨Z567,Z1548,(R u127 (R u120 Z2840 120) 127),Z3923⟩,⟨Z792,Z1788,(R u127 (R u121 Z3143 121) 127),Z3998⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4104 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1108 85),Z2165,Z3559⟩,⟨Z473,(R u92 Z1421 92),(R u111 Z2412 111),Z3792⟩,⟨Z645,Z1585,(R u57 Z2927 57),Z3942⟩,⟨Z817,(R u101 Z1891 101),(R u64 Z3276 64),(R Z4021 u84 84)⟩⟩,⟨⟨⟨Z163,Z4128,Z163,Z163⟩,(R u85 Z1167 85),Z2253,Z3613⟩,⟨Z503,Z1500,(R u64 Z2451 64),Z3868⟩,⟨Z697,(R Z1627 u28 28),(R u121 Z2945 121),Z3962⟩,⟨Z883,(R u101 Z1936 101),Z3335,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4066,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1014 u28 28) u52 52),(R Z2035 u56 56),Z3445⟩,⟨(R Z349 u69 69),(R u57 Z1245 57),Z2341,Z3689⟩,⟨Z534,Z1536,(R u101 (R u85 Z2742 85) 101),(R Z3906 u100 100)⟩,⟨Z780,(R u114 Z1758 114),(R u127 (R u121 Z3037 121) 127),Z3985⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4085,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1069 85),(R u121 Z2100 121),Z3508⟩,⟨(R u65 Z437 65),Z1339,Z2368,Z3759⟩,⟨(R (R Z591 u28 28) u44 44),Z1556,(R u120 (R u116 Z2898 116) 120),Z3927⟩,⟨Z796,(R (R Z1839 u44 44) u52 52),(R u64 Z3162 64),(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4109 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,Z2169,Z3569⟩,⟨Z477,(R (R u92 (R Z1442 u84 84) 92) u124 124),(R u127 (R u111 Z2416 111) 127),Z3825⟩,⟨(R Z668 u69 69),(R u127 Z1589 127),(R u121 Z2931 121),Z3946⟩,⟨Z821,(R u101 Z1898 101),(R u64 (R (R Z3286 u56 56) u63 63) 64),(R Z4025 u84 84)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4135,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1188,(R (R Z2273 u100 100) u124 124),Z3632⟩,⟨Z512,Z1507,(R u111 Z2465 111),Z3874⟩,⟨Z719,(R Z1656 u128 128),(R u57 Z2950 57),Z3966⟩,⟨(R Z908 u50 50),(R u101 Z1940 101),Z3351,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4070,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1046 21),(R u120 Z2051 120),Z3465⟩,⟨Z376,(R u121 Z1274 121),Z2346,Z3713⟩,⟨Z550,Z1540,(R u120 (R u114 Z2790 114) 120),Z3913⟩,⟨Z784,Z1771,Z3105,Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4092,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R Z2138 u44 44),Z3519⟩,⟨Z460,(R Z1362 u28 28),Z2372,Z3765⟩,⟨(R u92 Z607 92),Z1565,(R u57 Z2916 57),Z3931⟩,⟨Z805,(R u37 Z1873 37),Z3204,(R Z4011 u124 124)⟩⟩,⟨⟨⟨Z149,Z4115,Z149,Z149⟩,(R u21 Z1140 21),(R (R Z2193 u44 44) u47 47),Z3577⟩,⟨Z486,(R u21 Z1449 21),(R u111 Z2421 111),Z3854⟩,⟨Z678,(R u127 Z1597 127),(R u121 Z2935 121),Z3950⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1906 37),Z3319,(R (R Z4031 u84 84) u124 124)⟩⟩,⟨⟨⟨Z287,(R Z4148 u115 115),Z287,Z287⟩,(R Z1206 u56 56),(R Z2299 u47 47),Z3642⟩,⟨Z518,Z1513,(R u114 Z2586 114),Z3888⟩,⟨Z723,(R u37 (R u1 Z1677 1) 37),(R u121 (R u114 Z2977 114) 121),Z3970⟩,⟨Z941,(R u37 Z1970 37),Z3375,Z4051⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4076 u124 124),Z35,Z35⟩,(R u21 Z1057 21),Z2064,Z3489⟩,⟨Z402,Z1296,Z2356,Z3721⟩,⟨Z558,Z1544,(R u114 Z2796 114),Z3919⟩,⟨Z788,Z1775,(R Z3129 u63 63),(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4098 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1102,Z2142,Z3528⟩,⟨Z469,(R Z1366 u28 28),Z2377,Z3784⟩,⟨Z618,Z1580,(R u57 Z2922 57),(R Z3937 u124 124)⟩,⟨Z813,(R u37 Z1885 37),(R Z3208 u128 128),(R Z4017 u84 84)⟩⟩,⟨⟨⟨Z158,Z4122,Z158,Z158⟩,Z1154,(R u111 Z2202 111),Z3603⟩,⟨Z498,(R u85 Z1475 85),(R u127 (R u111 Z2427 111) 127),Z3863⟩,⟨Z690,Z1606,(R u121 Z2940 121),Z3955⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1912 37),Z3325,Z4036⟩⟩,⟨⟨⟨Z293,(R Z4156 u124 124),Z293,Z293⟩,Z1222,(R u101 Z2322 101),Z3656⟩,⟨Z522,Z1518,(R Z2618 u52 52),Z3897⟩,⟨(R Z747 u47 47),(R u101 (R u65 Z1703 65) 101),(R u121 (R u114 Z2981 114) 121),Z3975⟩,⟨Z946,(R u111 (R u101 Z1998 101) 111),Z3412,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4062 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,Z2022,Z3436⟩,⟨Z331,Z1235,Z2336,Z3665⟩,⟨Z531,Z1530,(R u37 (R u21 Z2719 21) 37),Z3902⟩,⟨Z771,(R Z1737 u50 50),(R u57 Z3013 57),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),(R u57 Z2080 57),Z3500⟩,⟨(R u1 Z420 1),(R Z1312 u28 28),Z2365,Z3747⟩,⟨(R (R Z588 u28 28) u44 44),Z1551,(R u127 (R u120 Z2841 120) 127),Z3924⟩,⟨Z793,(R (R Z1814 u100 100) u115 115),(R u127 (R u121 Z3144 121) 127),Z3999⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4105 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),Z2166,Z3560⟩,⟨Z474,(R u92 Z1423 92),(R u111 Z2413 111),Z3810⟩,⟨Z647,(R u127 Z1586 127),(R u57 Z2928 57),(R Z3943 u84 84)⟩,⟨Z818,(R u101 Z1892 101),(R u64 Z3277 64),(R (R Z4022 u84 84) u100 100)⟩⟩,⟨⟨⟨Z172,(R Z4130 u124 124),Z172,Z172⟩,(R u85 Z1168 85),Z2256,Z3614⟩,⟨Z504,Z1501,(R u64 Z2455 64),Z3871⟩,⟨Z702,(R u92 Z1633 92),Z2946,(R Z3963 u84 84)⟩,⟨Z894,(R u101 Z1937 101),Z3337,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4067 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1015 u28 28) u52 52),(R u120 Z2045 120),Z3452⟩,⟨(R Z352 u69 69),(R u57 Z1251 57),Z2342,Z3690⟩,⟨Z542,Z1537,(R u101 (R u85 Z2745 85) 101),Z3908⟩,⟨Z781,(R Z1760 u100 100),(R u127 (R u121 Z3038 121) 127),Z3986⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4086,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),(R u121 Z2106 121),Z3512⟩,⟨(R u65 Z443 65),Z1341,Z2369,Z3762⟩,⟨(R u92 Z599 92),Z1558,(R u120 (R u116 Z2904 116) 120),(R Z3928 u100 100)⟩,⟨Z797,(R (R Z1842 u44 44) u52 52),(R u64 Z3174 64),Z4006⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4111 u100 100) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),Z2170,Z3570⟩,⟨Z478,(R (R u92 (R Z1444 u84 84) 92) u124 124),(R u111 Z2417 111),Z3830⟩,⟨(R Z669 u69 69),Z1591,(R u121 Z2932 121),Z3947⟩,⟨Z822,(R u101 Z1901 101),(R u64 (R (R Z3288 u56 56) u63 63) 64),(R (R Z4027 u84 84) u115 115)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4136,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1193,(R (R Z2274 u100 100) u124 124),Z3635⟩,⟨Z515,Z1510,(R Z2487 u128 128),Z3875⟩,⟨Z720,Z1659,(R u57 Z2952 57),Z3967⟩,⟨(R u114 Z927 114),Z1957,Z3352,(R Z4047 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4072 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1048 21),Z2052,Z3467⟩,⟨Z377,(R u121 Z1277 121),Z2347,Z3715⟩,⟨Z554,Z1541,(R u120 (R u114 Z2791 114) 120),(R Z3915 u124 124)⟩,⟨Z785,Z1772,(R u57 Z3111 57),Z3991⟩⟩,⟨⟨⟨Z88,Z4093,Z88,Z88⟩,(R u21 Z1078 21),(R Z2139 u44 44),Z3521⟩,⟨Z462,(R Z1363 u28 28),Z2373,Z3769⟩,⟨(R u92 Z610 92),Z1570,(R u57 Z2917 57),(R Z3933 u115 115)⟩,⟨Z806,(R u37 Z1875 37),(R Z3205 u128 128),(R Z4012 u124 124)⟩⟩,⟨⟨⟨Z150,(R Z4117 u115 115),Z150,Z150⟩,(R u21 Z1141 21),(R Z2194 u44 44),Z3578⟩,⟨Z491,(R u21 Z1456 21),(R u127 (R u111 Z2424 111) 127),Z3858⟩,⟨Z684,(R u127 Z1598 127),(R u121 Z2936 121),Z3951⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1907 37),Z3321,(R Z4032 u84 84)⟩⟩,⟨⟨⟨Z288,(R Z4149 u115 115),Z288,Z288⟩,Z1216,(R u111 (R u101 Z2304 101) 111),Z3651⟩,⟨Z519,Z1514,(R u114 Z2592 114),Z3892⟩,⟨Z724,(R u37 (R u1 Z1678 1) 37),(R u121 Z2978 121),Z3971⟩,⟨Z943,(R u37 Z1971 37),Z3384,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4077,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2067 57),Z3491⟩,⟨Z403,Z1305,Z2358,Z3722⟩,⟨Z560,Z1545,Z2806,Z3920⟩,⟨Z789,Z1782,(R u127 (R u121 Z3132 121) 127),Z3995⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R Z2143 u44 44),Z3543⟩,⟨Z470,Z1367,Z2379,Z3786⟩,⟨Z621,Z1582,(R u57 Z2923 57),Z3938⟩,⟨Z814,(R u37 (R Z1888 u5 5) 37),(R Z3210 u128 128),(R Z4018 u84 84)⟩⟩,⟨⟨⟨Z159,Z4124,Z159,Z159⟩,(R u85 Z1156 85),(R u111 Z2203 111),Z3604⟩,⟨Z500,(R u85 Z1481 85),(R u127 (R u111 Z2428 111) 127),Z3864⟩,⟨Z692,(R u64 Z1615 64),(R u121 Z2941 121),(R Z3958 u124 124)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1915 37),Z3327,Z4037⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4157 u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u120 Z1223 120),Z2329,Z3658⟩,⟨Z524,Z1519,(R Z2619 u52 52),Z3898⟩,⟨(R Z748 u47 47),Z1712,(R u121 Z2982 121),Z3976⟩,⟨Z954,(R u111 (R u101 Z1999 101) 111),Z3424,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4063,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u52 52),Z2024,Z3437⟩,⟨Z333,(R u57 Z1239 57),Z2339,Z3668⟩,⟨Z532,Z1532,(R u37 (R u21 Z2720 21) 37),Z3904⟩,⟨Z777,(R u114 Z1755 114),(R u57 Z3014 57),Z3983⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4083,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),(R u121 Z2093 121),Z3501⟩,⟨(R u1 Z421 1),(R Z1314 u28 28),Z2366,Z3749⟩,⟨(R (R Z589 u28 28) u44 44),Z1553,(R u120 Z2842 120),Z3925⟩,⟨Z794,Z1819,Z3158,Z4000⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4107 u100 100) u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),Z2167,Z3563⟩,⟨Z475,(R u92 Z1426 92),(R u127 (R u111 Z2414 111) 127),Z3820⟩,⟨(R Z665 u69 69),Z1587,(R u57 Z2929 57),Z3944⟩,⟨Z819,(R u101 Z1894 101),(R u64 Z3280 64),(R Z4023 u84 84)⟩⟩,⟨⟨⟨Z178,Z4131,Z178,Z178⟩,Z1182,Z2262,Z3619⟩,⟨Z506,Z1503,(R (R Z2457 u44 44) u47 47),Z3872⟩,⟨Z705,(R u92 Z1637 92),(R u57 Z2947 57),Z3964⟩,⟨Z897,(R u101 Z1938 101),Z3339,(R Z4043 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1044 21),Z2046,Z3456⟩,⟨Z353,Z1256,Z2343,Z3707⟩,⟨Z547,Z1538,(R u101 (R u85 Z2746 85) 101),Z3909⟩,⟨Z782,Z1765,(R u121 Z3041 121),Z3987⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4089 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2117,Z3515⟩,⟨Z455,Z1353,Z2370,Z3763⟩,⟨(R u92 Z603 92),Z1559,(R (R u120 Z2909 120) u128 128),Z3929⟩,⟨Z798,(R (R Z1843 u44 44) u52 52),Z3183,Z4007⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4112 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R (R Z2191 u44 44) u47 47),Z3572⟩,⟨Z479,(R (R u92 (R Z1445 u84 84) 92) u124 124),(R u127 (R u111 Z2418 111) 127),Z3833⟩,⟨(R Z670 u69 69),(R u127 Z1592 127),(R u121 Z2933 121),Z3948⟩,⟨Z823,(R u101 (R Z1904 u69 69) 101),Z3317,(R Z4028 u84 84)⟩⟩,⟨⟨⟨Z284,(R Z4138 u124 124),Z284,Z284⟩,Z1194,(R u37 Z2284 37),Z3639⟩,⟨Z516,Z1511,Z2488,Z3881⟩,⟨Z721,(R u37 (R u1 Z1666 1) 37),(R u57 Z2953 57),Z3968⟩,⟨(R Z930 u84 84),(R u37 Z1959 37),Z3359,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4073,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1049 21),(R u120 Z2053 120),Z3470⟩,⟨Z379,Z1288,Z2348,Z3716⟩,⟨Z555,Z1542,(R u120 Z2793 120),Z3916⟩,⟨Z786,Z1773,(R u57 Z3112 57),Z3992⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4094,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),(R Z2140 u44 44),Z3524⟩,⟨Z463,(R Z1364 u28 28),Z2374,Z3773⟩,⟨(R u92 Z611 92),(R Z1577 u63 63),(R u57 Z2918 57),Z3934⟩,⟨Z809,(R u37 Z1876 37),(R Z3206 u128 128),Z4013⟩⟩,⟨⟨⟨Z155,Z4119,Z155,Z155⟩,(R u21 Z1143 21),(R (R Z2195 u44 44) u47 47),Z3579⟩,⟨Z492,(R u21 Z1461 21),(R u127 (R u111 Z2425 111) 127),Z3859⟩,⟨Z687,(R u127 Z1599 127),(R u121 Z2937 121),Z3952⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1910 37),Z3322,Z4034⟩⟩,⟨⟨⟨Z289,(R (R Z4151 u115 115) u124 124),Z289,Z289⟩,(R u120 Z1217 120),(R u101 Z2311 101),Z3652⟩,⟨Z520,Z1516,(R Z2615 u52 52),Z3895⟩,⟨Z736,(R u101 (R u65 Z1692 65) 101),(R u121 Z2979 121),Z3972⟩,⟨Z944,(R u111 (R u101 Z1986 101) 111),Z3388,(R Z4053 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4079 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u57 Z2070 57),Z3495⟩,⟨Z404,(R Z1309 u28 28),Z2359,Z3724⟩,⟨Z565,Z1546,(R (R Z2827 u56 56) u63 63),Z3921⟩,⟨Z790,Z1785,(R u121 Z3137 121),Z3996⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),Z2161,Z3546⟩,⟨Z471,(R u92 Z1368 92),(R u111 Z2409 111),Z3789⟩,⟨Z622,(R u127 Z1583 127),(R u57 Z2925 57),Z3940⟩,⟨Z815,(R u101 Z1889 101),(R u127 (R u111 Z3257 111) 127),(R Z4019 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4126 u115 115),Z160,Z160⟩,(R u85 Z1157 85),Z2220,Z3606⟩,⟨Z501,(R u85 Z1487 85),(R u111 Z2430 111),Z3865⟩,⟨Z694,(R u64 Z1621 64),(R u121 Z2942 121),Z3959⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1932 101),Z3328,(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4158,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1224 120),Z2330,Z3660⟩,⟨Z525,Z1524,Z2700,Z3899⟩,⟨(R Z749 u47 47),Z1723,(R u57 Z3001 57),(R Z3978 u124 124)⟩,⟨Z956,Z2011,Z3427,(R Z4058 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4065,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1013 u28 28) u52 52),Z2029,Z3439⟩,⟨Z334,(R u57 Z1242 57),Z2340,Z3670⟩,⟨Z533,Z1533,(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨Z778,Z1756,(R u57 Z3015 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R u121 Z2096 121),Z3506⟩,⟨(R u65 Z434 65),Z1331,Z2367,Z3756⟩,⟨(R (R Z590 u28 28) u44 44),Z1554,(R u120 (R u116 Z2892 116) 120),Z3926⟩,⟨Z795,Z1822,(R u64 Z3161 64),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4108 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1112 85),Z2168,Z3564⟩,⟨Z476,(R u92 Z1432 92),(R u111 Z2415 111),Z3823⟩,⟨(R Z666 u69 69),(R u127 Z1588 127),(R u121 Z2930 121),Z3945⟩,⟨Z820,(R u101 Z1896 101),(R u64 Z3283 64),(R Z4024 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4134 u115 115),Z247,Z247⟩,Z1187,(R (R Z2270 u100 100) u124 124),Z3620⟩,⟨Z509,Z1506,(R u111 Z2462 111),Z3873⟩,⟨Z714,(R u92 Z1643 92),(R u57 Z2949 57),Z3965⟩,⟨(R Z906 u50 50),(R u101 Z1939 101),Z3341,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4069,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1045 21),(R u120 Z2047 120),Z3458⟩,⟨Z375,(R u121 Z1265 121),Z2345,Z3708⟩,⟨Z548,Z1539,(R (R Z2776 u50 50) u56 56),(R Z3911 u115 115)⟩,⟨Z783,Z1770,(R (R (R Z3076 u28 28) u44 44) u52 52),Z3988⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4090 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,Z2135,Z3517⟩,⟨Z459,Z1355,Z2371,Z3764⟩,⟨(R u92 Z605 92),Z1561,(R u57 Z2914 57),Z3930⟩,⟨Z801,(R (R Z1844 u44 44) u52 52),Z3194,Z4008⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,(R u21 Z1133 21),(R (R Z2192 u44 44) u47 47),Z3574⟩,⟨Z480,(R (R u92 (R Z1446 u84 84) 92) u124 124),(R u127 (R u111 Z2420 111) 127),Z3835⟩,⟨Z671,Z1596,(R u121 Z2934 121),(R Z3949 u100 100)⟩,⟨Z830,Z1905,Z3318,(R Z4029 u84 84)⟩⟩,⟨⟨⟨Z286,Z4139,Z286,Z286⟩,Z1199,(R u37 Z2296 37),Z3641⟩,⟨Z517,Z1512,(R Z2511 u50 50),Z3887⟩,⟨Z722,(R u37 (R u1 Z1672 1) 37),(R u57 Z2956 57),(R Z3969 u100 100)⟩,⟨Z936,(R u37 Z1961 37),Z3372,Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4074,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1050 21),(R u120 Z2057 120),Z3488⟩,⟨Z401,Z1294,Z2353,Z3718⟩,⟨Z557,Z1543,(R u120 Z2794 120),Z3918⟩,⟨Z787,Z1774,(R u57 Z3124 57),(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4097 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1082 21),(R Z2141 u44 44),Z3525⟩,⟨Z466,(R Z1365 u28 28),Z2375,Z3774⟩,⟨Z613,(R Z1579 u63 63),(R u57 Z2921 57),Z3935⟩,⟨Z811,(R u37 Z1879 37),(R Z3207 u128 128),Z4014⟩⟩,⟨⟨⟨Z157,(R Z4121 u124 124),Z157,Z157⟩,(R u21 Z1144 21),(R Z2196 u47 47),Z3598⟩,⟨Z496,(R u21 Z1467 21),(R u111 Z2426 111),Z3862⟩,⟨Z689,Z1600,(R u121 Z2939 121),(R Z3954 u115 115)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1911 37),Z3323,Z4035⟩⟩,⟨⟨⟨Z292,(R Z4152 u115 115),Z292,Z292⟩,(R u120 Z1218 120),(R u111 (R u101 Z2317 101) 111),Z3653⟩,⟨Z521,Z1517,(R Z2616 u52 52),Z3896⟩,⟨Z741,(R u101 (R u65 Z1698 65) 101),(R u121 (R u114 Z2980 114) 121),(R Z3974 u115 115)⟩,⟨Z945,(R u111 (R u101 Z1995 101) 111),Z3399,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4080 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1061 85),(R u57 Z2074 57),Z3496⟩,⟨Z405,(R Z1310 u28 28),Z2361,Z3735⟩,⟨Z566,Z1547,(R (R Z2830 u56 56) u63 63),(R Z3922 u84 84)⟩,⟨Z791,Z1787,(R u121 Z3138 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4103 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1107 85),Z2164,Z3551⟩,⟨Z472,Z1393,(R u127 (R u111 Z2411 111) 127),Z3791⟩,⟨(R Z644 u5 5),Z1584,(R u57 Z2926 57),Z3941⟩,⟨Z816,(R u101 Z1890 101),(R (R u127 Z3259 127) u128 128),(R Z4020 u84 84)⟩⟩,⟨⟨⟨Z161,Z4127,Z161,Z161⟩,(R u85 Z1166 85),Z2250,Z3608⟩,⟨Z502,Z1496,Z2435,Z3866⟩,⟨Z695,(R u64 Z1626 64),(R u121 Z2943 121),Z3961⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1933 101),Z3331,Z4039⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4159,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1228 120),Z2332,Z3661⟩,⟨Z528,Z1527,(R u37 (R u21 Z2710 21) 37),(R Z3900 u84 84)⟩,⟨(R u111 Z757 111),Z1727,(R u57 Z3002 57),Z3979⟩,⟨Z962,Z2016,Z3432,Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
