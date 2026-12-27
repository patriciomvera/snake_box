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
private def s2612836 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8486430125394151096454) (lf 8389599297) (lf 9518817198302440767492)) (node (lf 47832447000599) (lf 14430134471) (lf 116558702215196) (lf 47832447000599)) (node (lf 97318121808009) (lf 15906709731) (lf 14362894422) (lf 97318121808009)) (node (lf 12953395353) (lf 2023669) (lf 12953395353) (lf 12953395353))) (node (node (lf 13221666949) (lf 1695939) (lf 3211569) (lf 13221666949)) (node (lf 85837127663781805736230924) (lf 5704851481) (lf 12886237248) (lf 85837127663781805736230924)) (node (lf 12819243183) (lf 66527500754985) (lf 138552693194836) (lf 12819243183)) (node (lf 106115557138605) (lf 8389566549) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 110511187435657) (lf 14027448519) (lf 3391829) (lf 110511187435657)) (node (lf 123705863938201) (lf 121510733455517) (lf 16912449571) (lf 123705863938201)) (node (lf 12550824083) (lf 136904835670185) (lf 12550824083) (lf 12550824083)) (node (lf 7084410014100092207262) (lf 7986798679) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 86321931657363) (lf 1728595) (lf 10939990040) (lf 86321931657363)) (node (lf 29139809902597) (lf 15101288607) (lf 138550545711156) (lf 29139809902597)) (node (lf 11437512784544503480342) (lf 16040911023) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14295834821) (lf 2072827) (lf 14295834821) (lf 14295834821)))) (node (node (node (lf 1204359) (lf 128106595147913) (lf 3227907) (lf 1204359)) (node (lf 118209782161559) (lf 8120885333) (lf 10603487262) (lf 118209782161559)) (node (lf 1925293) (lf 1062977070576468132) (lf 16913031292) (lf 1925293)) (node (lf 1116998272919437480) (lf 2056439) (lf 1116998272919437480) (lf 1116998272919437480))) (node (node (lf 11208417415) (lf 1925339) (lf 3473717) (lf 11208417415)) (node (lf 12819095695) (lf 8120967193) (lf 13423108168) (lf 12819095695)) (node (lf 1450033) (lf 15638257865) (lf 136353804124246) (lf 1450033)) (node (lf 139100905971885) (lf 2040053) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 112710479126669) (lf 1958095) (lf 3482023) (lf 112710479126669)) (node (lf 123708011454617) (lf 139103322218701) (lf 116559507521576) (lf 123708011454617)) (node (lf 11363716799950764785700) (lf 2056427) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12953575601) (lf 16712130791) (lf 12953575601) (lf 12953575601))) (node (node (lf 86321931657349) (lf 14295916691) (lf 13087473688) (lf 86321931657349)) (node (lf 6641602578041397330052) (lf 15101190303) (lf 123157516910646) (lf 6641602578041397330052)) (node (lf 16711606453) (lf 16040911055) (lf 16711606453) (lf 16711606453)) (node (lf 117111747289221) (lf 2056379) (lf 117111747289221) (lf 117111747289221)))) (node (node (node (lf 1597587) (lf 1044945627757707400) (lf 3473689) (lf 1597587)) (node (lf 10805780629) (lf 6510272537) (lf 123155906297886) (lf 10805780629)) (node (lf 1053944579064430754) (lf 1892455) (lf 15772221512) (lf 1053944579064430754)) (node (lf 35738221977629) (lf 2056403) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 22541666230281) (lf 14832771277) (lf 3408183) (lf 22541666230281)) (node (lf 35736342749201) (lf 1810525) (lf 14362632278) (lf 35736342749201)) (node (lf 12953460911) (lf 2040041) (lf 136354475212896) (lf 12953460911)) (node (lf 1564735) (lf 16980549845) (lf 1564735) (lf 1564735))) (node (node (lf 7674638256168252850312) (lf 14027448465) (lf 3416479) (lf 7674638256168252850312)) (node (lf 319523) (lf 121510330736797) (lf 138549740404776) (lf 319523)) (node (lf 11363716799950764670996) (lf 16980484301) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1614019) (lf 2023639) (lf 1614019) (lf 1614019))) (node (node (lf 117110136316053) (lf 102762974726246480931749908) (lf 123155503644696) (lf 117110136316053)) (node (lf 56628540137479) (lf 1761439) (lf 116561118134336) (lf 56628540137479)) (node (lf 12282306713) (lf 1071986469257216176) (lf 12282306713) (lf 12282306713)) (node (lf 118211393167559) (lf 1139548161054703836) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 13221568645) (lf 1695949) (lf 3408169) (lf 13221568645)) (node (lf 32437673631771) (lf 6510256201) (lf 12080021539) (lf 32437673631771)) (node (lf 12684992677) (lf 9076870068535266394310) (lf 123159530176596) (lf 12684992677)) (node (lf 106115557187765) (lf 1728691) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 110512261111943) (lf 13758931085) (lf 3440961) (lf 110512261111943)) (node (lf 123705863954585) (lf 123709890978005) (lf 1925155) (lf 123705863954585)) (node (lf 12953460905) (lf 16712016041) (lf 16644923512) (lf 12953460905)) (node (lf 12953575607) (lf 16443416757) (lf 12953575607) (lf 12953575607))) (node (node (lf 1220629) (lf 14027432081) (lf 117657408552976) (lf 1220629)) (node (lf 1368227) (lf 8265136760400524181660) (lf 116560312827956) (lf 1368227)) (node (lf 11437260579116744491030) (lf 16980484269) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 11953832472922519257092) (lf 2039929) (lf 11953832472922519257092) (lf 11953832472922519257092))) (node (node (lf 6641530511650192507012) (lf 1098995421161226388) (lf 138548666662936) (lf 6641530511650192507012)) (node (lf 8486322021408760414342) (lf 15101304993) (lf 136352327729216) (lf 8486322021408760414342)) (node (lf 16711688373) (lf 958515) (lf 16711688373) (lf 16711688373)) (node (lf 118210990497927) (lf 1139544861982818492) (lf 118210990497927) (lf 118210990497927))))) (node (node (node (node (lf 1106053) (lf 8486466157489704943750) (lf 8389402689) (lf 1106053)) (node (lf 47832447049751) (lf 1108003719927611542) (lf 117658213859356) (lf 47832447049751)) (node (lf 11342749833) (lf 15906414757) (lf 15033983072) (lf 11342749833)) (node (lf 16711688361) (lf 2056437) (lf 16711688361) (lf 16711688361))) (node (node (lf 13221798021) (lf 1794255) (lf 3375413) (lf 13221798021)) (node (lf 8117414157133615890572) (lf 8120868889) (lf 1597475) (lf 8117414157133615890572)) (node (lf 16040468655) (lf 57731273269289) (lf 123159664394326) (lf 16040468655)) (node (lf 139101174472885) (lf 8389566517) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 110512261243017) (lf 1712335) (lf 3359079) (lf 110512261243017)) (node (lf 106113677893777) (lf 123709890928845) (lf 16912769148) (lf 106113677893777)) (node (lf 6863008549520194945170) (lf 1941739) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1581121) (lf 7986798647) (lf 1581121) (lf 1581121))) (node (node (lf 117108257235091) (lf 5839167571) (lf 92369177608216) (lf 117108257235091)) (node (lf 11611218085) (lf 15101255887) (lf 109963377180726) (lf 11611218085)) (node (lf 9076653868811560468630) (lf 1958095) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 117111478853765) (lf 16980599003) (lf 117111478853765) (lf 117111478853765)))) (node (node (node (lf 1335431) (lf 1044949476249747652) (lf 3252619) (lf 1335431)) (node (lf 118209782145159) (lf 5839167513) (lf 109961766567966) (lf 118209782145159)) (node (lf 1532079) (lf 1099005867595432100) (lf 116561655005256) (lf 1532079)) (node (lf 1116998272785121432) (lf 2023651) (lf 1116998272785121432) (lf 1116998272785121432))) (node (node (lf 13356032135) (lf 1053962173398220994) (lf 3506485) (lf 13356032135)) (node (lf 1318945) (lf 8120770585) (lf 14227767331) (lf 1318945)) (node (lf 35737416572945) (lf 16712016103) (lf 138552827412566) (lf 35737416572945)) (node (lf 139100905971869) (lf 16712114389) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 774704907479523460) (lf 1695887) (lf 3391859) (lf 774704907479523460)) (node (lf 123708011454609) (lf 123709890863261) (lf 117659019165736) (lf 123708011454609)) (node (lf 11363716799950764785684) (lf 2072813) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12953559217) (lf 16712130775) (lf 12953559217) (lf 12953559217))) (node (node (lf 99516339658901) (lf 14430134419) (lf 109961363914776) (lf 99516339658901)) (node (lf 1368103) (lf 1843359) (lf 136351656640566) (lf 1368103)) (node (lf 12953510057) (lf 16040927409) (lf 12953510057) (lf 12953510057)) (node (lf 14295801989) (lf 2072701) (lf 14295801989) (lf 14295801989)))) (node (node (node (lf 873787397950718084) (lf 1044949476249747592) (lf 3391773) (lf 873787397950718084)) (node (lf 10268876937) (lf 8120885321) (lf 136350046027806) (lf 10268876937)) (node (lf 3288702989) (lf 108203214782563847118798886) (lf 136352864600136) (lf 3288702989)) (node (lf 68723839311925) (lf 2056371) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 40134926082057) (lf 15906513101) (lf 3473719) (lf 40134926082057)) (node (lf 53330676293663) (lf 68725987057749) (lf 15033172003) (lf 53330676293663)) (node (lf 11879686313) (lf 1908937) (lf 138553498501216) (lf 11879686313)) (node (lf 35738356211759) (lf 16980549813) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 7674638256168252833928) (lf 123709085556937) (lf 3383707) (lf 7674638256168252833928)) (node (lf 417827) (lf 139103053717661) (lf 105565196386356) (lf 417827)) (node (lf 12685058213) (lf 16980484269) (lf 12685058213) (lf 12685058213)) (node (lf 1630403) (lf 2023607) (lf 1630403) (lf 1630403))) (node (node (lf 117108525670533) (lf 1098999269653364932) (lf 126454038577176) (lf 117108525670533)) (node (lf 127005338443943) (lf 1695903) (lf 117660629778496) (lf 127005338443943)) (node (lf 16711606441) (lf 130857723101360) (lf 16711606441) (lf 16711606441)) (node (lf 127007486189767) (lf 1139548161054703804) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 11074117765) (lf 1679555) (lf 3457321) (lf 11074117765)) (node (lf 50029859676187) (lf 8120967253) (lf 12080930868) (lf 50029859676187)) (node (lf 11611185293) (lf 9076870068535266394278) (lf 126458065109076) (lf 11611185293)) (node (lf 139101174472891) (lf 9224480056518695862450) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 84122371432581) (lf 14832738445) (lf 3473729) (lf 84122371432581)) (node (lf 123708011454623) (lf 139103322218715) (lf 1925283) (lf 123708011454623)) (node (lf 12953460881) (lf 15638012073) (lf 16913358972) (lf 12953460881)) (node (lf 12953575599) (lf 2023543) (lf 12953575599) (lf 12953575599))) (node (node (lf 29139004497941) (lf 15101206729) (lf 123154966773776) (lf 29139004497941)) (node (lf 1466531) (lf 9298167940976811278492) (lf 117659824472116) (lf 1466531)) (node (lf 11437512784544503578662) (lf 1957999) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117111747322053) (lf 991351) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 7822230218758660702340) (lf 9003002017000365523092) (lf 10469269532) (lf 7822230218758660702340)) (node (lf 1384489) (lf 123709823778976) (lf 138551351017536) (lf 1384489)) (node (lf 12148088985) (lf 974899) (lf 12148088985) (lf 12148088985)) (node (lf 127008023109831) (lf 1958079) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 1335429) (lf 1646665) (lf 8120967233) (lf 1335429)) (node (lf 118207768879251) (lf 6510272597) (lf 123155772080156) (lf 118207768879251)) (node (lf 10994736881380318609442) (lf 1099008067021586628) (lf 16643981379) (lf 10994736881380318609442)) (node (lf 16711688345) (lf 2007267) (lf 16711688345) (lf 16711688345))) (node (node (lf 10134560903) (lf 1925327) (lf 3391797) (lf 10134560903)) (node (lf 34636831121431) (lf 8120967241) (lf 1597603) (lf 34636831121431)) (node (lf 12819226791) (lf 66527500509225) (lf 126458199326806) (lf 12819226791)) (node (lf 139101174472877) (lf 7852433461) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 6198790635083801870468) (lf 1695943) (lf 3408231) (lf 6198790635083801870468)) (node (lf 123708011454621) (lf 139103322218709) (lf 105564391079976) (lf 123708011454621)) (node (lf 1482805) (lf 1958123) (lf 1482805) (lf 1482805)) (node (lf 11806208975238779502624) (lf 7986667575) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 117108525670547) (lf 14430150867) (lf 98966247473176) (lf 117108525670547)) (node (lf 12148121765) (lf 1843415) (lf 116560447045686) (lf 12148121765)) (node (lf 12953510069) (lf 1958063) (lf 12953510069) (lf 12953510069)) (node (lf 13490495621) (lf 16980598971) (lf 13490495621) (lf 13490495621)))) (node (node (node (lf 1597575) (lf 936859236700815496) (lf 3514795) (lf 1597575)) (node (lf 1253401) (lf 6510272585) (lf 116558836432926) (lf 1253401)) (node (lf 1925295) (lf 1099008066618687652) (lf 117661166649416) (lf 1925295)) (node (lf 12819341499) (lf 2023635) (lf 12819341499) (lf 12819341499))) (node (node (lf 7305658333200028598407) (lf 5167947789) (lf 3522869) (lf 7305658333200028598407)) (node (lf 35736342749213) (lf 1810651) (lf 14228414548) (lf 35736342749213)) (node (lf 11215841098488869093392) (lf 15638257865) (lf 126458870415456) (lf 11215841098488869093392)) (node (lf 139100905906333) (lf 16712114357) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 918828891648401540) (lf 14027448521) (lf 3449251) (lf 918828891648401540)) (node (lf 1335331) (lf 139103322218653) (lf 123156577386536) (lf 1335331)) (node (lf 11363716796102272647188) (lf 1941709) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12953460897) (lf 16712130743) (lf 12953460897) (lf 12953460897))) (node (node (lf 117108525703317) (lf 8043744303020015894674) (lf 116558433779736) (lf 117108525703317)) (node (lf 56628540153895) (lf 1794263) (lf 13087801408) (lf 56628540153895)) (node (lf 12953510041) (lf 130857723298000) (lf 12953510041) (lf 12953510041)) (node (lf 7822338331541218279556) (lf 8389615677) (lf 7822338331541218279556) (lf 7822338331541218279556)))) (node (node (node (lf 10000343173) (lf 1044949476249731208) (lf 3490077) (lf 10000343173)) (node (lf 720660063086346376) (lf 5839069209) (lf 11274616867) (lf 720660063086346376)) (node (lf 11879686309) (lf 108203214755541699262988326) (lf 138551887888456) (lf 11879686309)) (node (lf 68723839311901) (lf 1859795) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 84122371432583) (lf 14832738501) (lf 3375425) (lf 84122371432583)) (node (lf 53330676293661) (lf 53332555767837) (lf 15033720928) (lf 53330676293661)) (node (lf 12953460909) (lf 1908905) (lf 136354877866086) (lf 12953460909)) (node (lf 35738356211743) (lf 2007253) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 12013707411) (lf 14027432137) (lf 86871082516496) (lf 12013707411)) (node (lf 811043) (lf 139103053652125) (lf 13087703092) (lf 811043)) (node (lf 12148056213) (lf 15906480301) (lf 12148056213) (lf 12148056213)) (node (lf 1728707) (lf 16577781975) (lf 1728707) (lf 1728707))) (node (node (lf 117110136348821) (lf 990909030104334484) (lf 15771828248) (lf 117110136348821)) (node (lf 6715398561535624495238) (lf 1008926177661403294) (lf 123158187999296) (lf 6715398561535624495238)) (node (lf 16711606425) (lf 130857454665904) (lf 16711606425) (lf 16711606425)) (node (lf 113812943986823) (lf 1139548161054572732) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 13221601413) (lf 1794253) (lf 3195179) (lf 13221601413)) (node (lf 102814874558611) (lf 6510256153) (lf 12214255651) (lf 102814874558611)) (node (lf 15906218149) (lf 9076870068535266164902) (lf 15772319828) (lf 15906218149)) (node (lf 139100906021045) (lf 8121131093) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 110511187370117) (lf 8707854109071898083468) (lf 3178821) (lf 110511187370117)) (node (lf 88521223381137) (lf 123709890977949) (lf 16643981347) (lf 88521223381137)) (node (lf 7084346957107568115856) (lf 16712016073) (lf 138555109113976) (lf 7084346957107568115856)) (node (lf 12819325111) (lf 8121147479) (lf 12819325111) (lf 12819325111))) (node (node (lf 46731190542357) (lf 14027399313) (lf 136349106503696) (lf 46731190542357)) (node (lf 1859747) (lf 15101288663) (lf 123157382692916) (lf 1859747)) (node (lf 11437512784544503578646) (lf 1958119) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 13758963909) (lf 991337) (lf 13758963909) (lf 13758963909))) (node (node (lf 1237015) (lf 1098999269653250196) (lf 105563585773596) (lf 1237015)) (node (lf 10920940892388331929636) (lf 1859683) (lf 13423370312) (lf 10920940892388331929636)) (node (lf 16711590057) (lf 811059) (lf 16711590057) (lf 16711590057)) (node (lf 127008023044231) (lf 137455464202430) (lf 127008023044231) (lf 127008023044231))))) (node (node (node (node (lf 1597573) (lf 114912455614601) (lf 3187075) (lf 1597573)) (node (lf 118207768879239) (lf 5839167561) (lf 136349911810076) (lf 118207768879239)) (node (lf 1433773) (lf 1099008067021586596) (lf 16644595832) (lf 1433773)) (node (lf 16711491737) (lf 2007251) (lf 16711491737) (lf 16711491737))) (node (node (lf 13355786375) (lf 1794243) (lf 3424565) (lf 13355786375)) (node (lf 34636696870935) (lf 6510157849) (lf 13422362659) (lf 34636696870935)) (node (lf 12819226767) (lf 1908967) (lf 15772336214) (lf 12819226767)) (node (lf 139101174472861) (lf 16980582645) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 15944059559941) (lf 16040714439) (lf 3539303) (lf 15944059559941)) (node (lf 123705863905425) (lf 123709890928797) (lf 13087604776) (lf 123705863905425)) (node (lf 11363464594523139899412) (lf 1925347) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12953575613) (lf 2040055) (lf 12953575613) (lf 12953575613))) (node (node (lf 117110136283283) (lf 14698586323) (lf 105563317338136) (lf 117110136283283)) (node (lf 12148056197) (lf 1843407) (lf 117659958689846) (lf 12148056197)) (node (lf 12282405017) (lf 16040714415) (lf 12282405017) (lf 12282405017)) (node (lf 14295867589) (lf 2056411) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 1335443) (lf 8560226109437932765320) (lf 3547567) (lf 1335443)) (node (lf 10330320810210796666888) (lf 8120967255) (lf 117658348077086) (lf 10330320810210796666888)) (node (lf 1925307) (lf 1099008067021340836) (lf 123158724870216) (lf 1925307)) (node (lf 1548349) (lf 2056419) (lf 1548349) (lf 1548349))) (node (node (lf 1122313) (lf 14027432133) (lf 3359031) (lf 1122313)) (node (lf 53328528793629) (lf 16846135515) (lf 14362001443) (lf 53328528793629)) (node (lf 11879702697) (lf 15638257833) (lf 15772418144) (lf 11879702697)) (node (lf 7084401006900703232156) (lf 2072821) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 927837191354318991) (lf 15101206735) (lf 3219847) (lf 927837191354318991)) (node (lf 303139) (lf 139103053717709) (lf 136350717116456) (lf 303139)) (node (lf 93091568025196665124454420) (lf 1941677) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 565315) (lf 2023655) (lf 565315) (lf 565315))) (node (node (lf 117108257235077) (lf 1744981) (lf 117657945423896) (lf 117108257235077)) (node (lf 56628540203047) (lf 1761487) (lf 109964048269376) (lf 56628540203047)) (node (lf 16711688375) (lf 130857723297968) (lf 16711688375) (lf 16711688375)) (node (lf 1630279) (lf 139104127525053) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11074084997) (lf 12175328519692063703106) (lf 3375401) (lf 11074084997)) (node (lf 17044376608787) (lf 8120885273) (lf 11275624488) (lf 17044376608787)) (node (lf 12685025453) (lf 108203214782563847118569510) (lf 117661971955796) (lf 12685025453)) (node (lf 68723570810909) (lf 1859763) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 110511187370119) (lf 15906480325) (lf 3408193) (lf 110511187370119)) (node (lf 53330676293649) (lf 68725987057693) (lf 15435874339) (lf 53330676293649)) (node (lf 11879686289) (lf 16712016073) (lf 16643981419) (lf 11879686289)) (node (lf 12953575611) (lf 2007221) (lf 12953575611) (lf 12953575611))) (node (node (lf 7748434236364146507923) (lf 15101206733) (lf 9663963152) (lf 7748434236364146507923)) (node (lf 1351843) (lf 9298167940976811344076) (lf 109963242962996) (lf 1351843)) (node (lf 9002857884217955877012) (lf 16980484301) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1859779) (lf 16577650871) (lf 1859779) (lf 1859779))) (node (node (lf 117110136283269) (lf 1098999269653364884) (lf 136349643374616) (lf 117110136283269)) (node (lf 8486285992611741450374) (lf 1843297) (lf 15772155968) (lf 8486285992611741450374)) (node (lf 12953493657) (lf 129757943038128) (lf 12953493657) (lf 12953493657)) (node (lf 127008023060679) (lf 1139548160517701820) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 11074183301) (lf 1925325) (lf 3244331) (lf 11074183301)) (node (lf 85837127663781805736280084) (lf 8120868937) (lf 12885426211) (lf 85837127663781805736280084)) (node (lf 15906349229) (lf 1908841) (lf 136353669906516) (lf 15906349229)) (node (lf 139100906021021) (lf 8121131061) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 110512261111941) (lf 1695823) (lf 3162443) (lf 110512261111941)) (node (lf 106113677893785) (lf 139103053766869) (lf 16644333688) (lf 106113677893785)) (node (lf 3691421747) (lf 15638012073) (lf 3691421747) (lf 3691421747)) (node (lf 12819292335) (lf 8121147447) (lf 12819292335) (lf 12819292335))) (node (node (lf 46732801187861) (lf 15101206673) (lf 10200834072) (lf 46732801187861)) (node (lf 1351717) (lf 1843419) (lf 136351522422836) (lf 1351717)) (node (lf 11437512780695877238806) (lf 16040911055) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 112713432342661) (lf 136905708437736) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 30238650343447) (lf 1761367) (lf 109961632350236) (lf 30238650343447)) (node (lf 10920940888539839889416) (lf 1892579) (lf 14228676692) (lf 10920940888539839889416)) (node (lf 16711590041) (lf 111830139851395718072385586) (lf 16711590041) (lf 16711590041)) (node (lf 7896134315035445444742) (lf 8389599329) (lf 7896134315035445444742) (lf 7896134315035445444742))))))
set_option maxRecDepth 65536 in
private def p2612836 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fe28b828f0a31 0x14fc14d82890a45 0x6dc0dd81108a7f 0x13611c804c836f) (w 0xfde1fc838307ed 0xc3a1fcc453085d 0xfc2184c309070a 0xec41f1830f8696)) (q (w 0x9f41c38274870b 0x20c09f815c84eb 0xec41f083f082bb 0x1dc0f1827884fb) (w 0x13e40c384c480ef 0x15061a58520885f 0x104a2a1c38907e1 0xf841fa441388a2))) (q (q (w 0x151e03882768a8b 0x10ba2a4c451086d 0x604267454b830a 0x1512217c42f0a96) (w 0xe9c1ef454b8766 0x153e1d583de8a9b 0xb2213c44d084d 0xfe4211402d83f2)) (q (w 0x11062288440889b 0x1546235833708ed 0xc122a9c34b0609 0x152421245558676) (w 0x51e0a38549838a 0x11da2abc1f70505 0x10bc23184670306 0x156e0ed82728ab3)))) (q (q (q (w 0x151a2aec3e107e5 0xfe421a45478772 0x10e421381508abf 0x51e0a381c506f2) (w 0x546256851d036d 0xbea1bcc1db04e9 0x4fc0a6442784b6 0x15861a583f68873)) (q (w 0x442206c40d0829 0x66c0d2834506ca 0x9da20ac3f306de 0x8bc109456384ca) (w 0x114421245658422 0x12fc2838012884b 0xb541a883f68a0f 0x6f60de81108acf))) (q (q (w 0x13ca2a6c3c70a99 0x13d22b4c5230192 0x110a2b5c0c1017e 0xd2c1b6444388a6) (w 0x13340c3853088a7 0xab411a822a8adb 0xde22b7c2fb048a 0x78413c437985a2)) (q (w 0x11b40bf84d88ae3 0x15d60f0830a8ae7 0x4422bbc3ab0ae1 0x56a0cec19d0352) (w 0x6b408841a9827e 0x10f40ec4579833e 0x76610b843f080e 0x57210bc3a907bd))))) (q (q (q (q (w 0xfa4088415d878a 0x101e120837487d3 0x620584090001 0x10b2204c3a90609) (w 0x107c082440b881e 0x6660cc8110881f 0xc1a20fc34b060d 0x112420d442d86b2)) (q (w 0xfa61a483e88837 0xf161e281b502c1 0x56221ec3e107f9 0x57a0acc16106f6) (w 0x7ac1854161827e 0x10fe0f5827486f7 0x9ca224c1e10429 0x6d40d4457b83c2))) (q (q (w 0x6660d081988afb 0x11c20d0c44d0295 0x8cc1b7444d85ca 0x96c1b9457f86ea) (w 0x138e19b84e28b03 0xbea2c1c25b0429 0x1616164825384a6 0xdd22c3c33d0a15)) (q (w 0xfca2c4c25b0666 0x1c413c458b8696 0x6f60df81bc8b1b 0xff20dfc34b0619) (w 0xa54289458f87d2 0x164e16282768b23 0x16560d2819b0221 0xc622cbc3af07e5)))) (q (q (q (w 0x29c04f459985fe 0x7402640a5814a 0x13606c80f8803b 0x80a07cc0db0285) (w 0x74c100414383a6 0x7fe0e981fe8403 0x7b2101c1d504d9 0x36407a41ed83a2)) (q (w 0x3de06c80f681eb 0x153a074c0d701d1 0xe7c21c426d8796 0x15d61da85748873) (w 0xdea216c3af0859 0xee42c6437b876a 0xf1604183c48b1b 0x4122b7c1d10add))) (q (q (w 0x112c1bf4105883a 0x113c082437f88a2 0x8861108012820b 0x4a0eac1d50025) (w 0x128c00941d183a2 0x74e0e98012883b 0x4a0ebc1d70025 0x89c009421b8436)) (q (w 0x112e2638012844f 0x4a227c4fd0025 0x13b4009445189fe 0x131e28480128947) (w 0x4a276c5010025 0x140c009446988d2 0x4e26a801289fb 0x8aa008c0110455)))))) (q (q (q (q (q (w 0x1c11544a5894a 0x36006822a800f 0x1072115c4bb0949 0x3740eb441d819a) (w 0x112e24b844a83af 0x1142227c4a9089d 0x12842514451895a 0x128e26184c68943)) (q (w 0x11a2252c4b109d9 0x12d427e446988c2 0x4e24d80128977 0x6d40ae855f0389) (w 0x112619984488937 0x4428344c784b6 0x135629c8007001a 0x13b61a6825706d9))) (q (q (w 0x13f616f82e70019 0x13fe12d833f0425 0x140614482930a15 0xcbe197835d06dd) (w 0x57224dc1910935 0x5760da813f0342 0xc6c1a780f307d1 0xf3c1ae832f07fa)) (q (w 0x147a079c33505fe 0xe4414141a1853a 0x34406780fc853b 0x140e17684d487d3) (w 0x156a18ac0ed0629 0x442504509859e 0x1da2adc007001a 0xd4c2ae40778772)))) (q (q (q (w 0x33c07f455f836e 0xd741ba459b81a2 0x167e01980fe8b3b 0xecc0ab839307e9) (w 0x35c01181d082af 0x156e27b855a8727 0x168620283ff09f5 0x168e13c823505b5)) (q (w 0x12922d2c01103a5 0x149c0088007001a 0x7e404582828b4f 0x76c10645a987ae) (w 0xbb401284d504aa 0x9941e882ef0506 0x6dc2c7402583f2 0x13522c7c1350262))) (q (q (w 0xd742bf45ab87c6 0x16b61ae858f065a 0x16be126825509a9 0xe4a2d8c3e507e5) (w 0x4c40884393801a 0x7e42d24131826a 0xf0c18a45a583e2 0x84c00c820a862b)) (q (w 0x19e03382788033 0x16ce1a882cf04f9 0x144a2dac3c707bd 0x56a153c2a9054e) (w 0x3be1e181b301de 0x6ce03f81b502b1 0x10f22dbc2450285 0xebc18745b987a6))))) (q (q (q (q (w 0x163a2dec3e30b77 0x8022dfc3cf06ba 0xd341bb4201804e 0x170e1da82788b83) (w 0x7522e2c3ff09a1 0xffc26745c7806e 0xe041c5830a8b93 0x9ee181827a8b97)) (q (w 0x9d2181c2650505 0x99413945cd83c2 0x174617f839a8b9f 0x86139802104ed) (w 0xcdc1ef45d38756 0x175e1da82768bab 0x176603981e304e9 0xda61b481f30631))) (q (q (w 0xf842dd45db879e 0x162e1d7858a8bbb 0xa0a2efc05f0295 0x47407445e187aa) (w 0x155e1ea85568bc7 0xebc1f081a507e5 0xec42c945e586b2 0xb141d8830e8bcf)) (q (w 0x17a61228282861f 0x9e22f5c33d0b69 0x9da2f6c277046a 0x9241fe45a38b46) (w 0x17c612a82148bdf 0xcf619e83a90b69 0xf24195c32b07bd 0x17d616182748be7)))) (q (q (q (w 0xf7a2fbc3ad0b69 0x17ee1d485f98796 0x17ea2fec3a70bf1 0xa414145ff8662) (w 0xf241d4832a8053 0xfcc0a983068793 0x180e19b854c8c03 0x181609f83a30295)) (q (w 0x14222b8c3b50ae1 0x852284c2650762 0xe441fa4607849a 0x182e09f814a8c13) (w 0x15ea306c3e1061d 0x9942a3460f84ca 0x173603885cc8c23 0x16c2309c26904ed))) (q (q (w 0x4841b945b18696 0x185613485708243 0x82a30bc3e10b15 0xcc42da461983c2) (w 0x64e0c981488c37 0x158a2abc26b0aad 0x85a30ec3ab00da 0x187e1e382178662)) (q (w 0x14a310c2b10bb9 0x6ac2c540498092 0x9341ba462387c2 0x93419986188c4b) (w 0xd9c1b7461983e2 0x18a612183728c4f 0xc12315c3950609 0xe1c1ca830b0bc6))))))) (q (q (q (q (q (q (w 0x185603186148bc7 0x9ca316c3d702c5 0x9f2317c2c50762 0x442284631858a) (w 0x18ce28e800d000e 0x85412380270285 0xf3c18c46358416 0xd741e7831c8c6f)) (q (w 0x18e601180e8863b 0xe3c18384090232 0x18ee1a5856107e2 0x2ce05b80b308a9) (w 0x1c006801108d1 0x6f42dc40b788ea 0x47c0c6811088ab 0x183a23ac3f507e2))) (q (q (w 0x34c0c945b9876a 0xce424a4193819e 0x64e1d181928c1f 0x129a31ec4030965) (w 0x3442cf463f866e 0x100424f459f819e 0x190e20084bc8c83 0x1152322c6410981)) (q (w 0x33420084c106ca 0x41c0b484bd0972 0x142323c165093e 0x1912028c25f018e) (w 0x12e40668199033a 0x6663238169097a 0x13f400880070839 0xb2415d82e70c8b)))) (q (q (q (w 0x100425984c10a96 0x5a425e84b9080a 0x59424f41698332 0xd442ae416982d2) (w 0x152e17584888333 0x34420b83f9078a 0x34008841c8c8f 0x8ec156841d800e)) (q (w 0x14402982fb0496 0x4ac22b80c704be 0x166c1f4802f0252 0x442017c4b90c8e) (w 0x54c07283610b62 0xbfc1a5830706da 0xc8425384b704b6 0x127c017831f064a))) (q (q (w 0x5ec0bb84bd092a 0x33417284af02fe 0xecc0b4849d0972 0xa2c17284ae805f) (w 0x129a028c02f08be 0xa5c15584af0b72 0x117c02884ab058a 0xe242c54051805e)) (q (w 0x12f41d9831f07be 0xe2c20f40e580a2 0xc7c072815307be 0x3961d98051097a) (w 0x14425e83b30b69 0x14419b84bc82a7 0x6cc2a5423b82a6 0xcc07f841707f2))))) (q (q (q (q (w 0x344072823b094e 0x1274017845f019e 0x2040af402f82d2 0xbc0bc849e81cb) (w 0x54c3078051097a 0x117a017c051097a 0xbc259817f0522 0x1442fc84ae80a3)) (q (w 0xcc31f40518766 0x14619880508067 0x162a07fc2650ae1 0x12cc202849f0346) (w 0xf8402884bd005e 0xd741e7843c805f 0x54e201849e80a3 0xeec1e1832b096d))) (q (q (w 0x6ce1d68169093a 0x5e424f82e50c79 0xdfa11dc02f0982 0x35406983a104c6) (w 0xc7c019859a8523 0x10cc20d85f70067 0x125422f808102be 0x34c068817d02fe)) (q (w 0x12bc0d98169093a 0x130432181698476 0xa5c25e402f805e 0x12ca11dc1690367) (w 0x12bc154832b85ca 0x127c0bb845f0476 0xbe0b484bd005e 0x1b40a7819708f5)))) (q (q (q (w 0xe8c06780d300b2 0x129a0a7c02f0932 0x10940a781698ae2 0xa4c25e414f8956) (w 0x53c0c9849f030a 0xe8c1bf8261084a 0x34c06a802f0932 0xbc0c98498829f)) (q (w 0x5a619281688327 0x127c0b7c16f0365 0x10940a7845f0326 0x167c0c184948367) (w 0xa5c25e8577094e 0x2040af84330836 0x12f2040c0d301a2 0xbea0b4c1690aee))) (q (q (w 0x12cc12d82c7018a 0x12540c184bd07fe 0x20414a84a702d2 0x53402c805b08f6) (w 0x64c24f81b3093a 0xdfc130814f08be 0xe8c06a80cf01a6 0x1094255802f0932)) (q (w 0x2061b1862480b7 0x52206ac3ab0b69 0x109402d814f87da 0x12641d180cf01a6) (w 0xcc2a7405b805e 0x12f40b983cd092a 0x12ac0b7849f0802 0x1272019c05b0832)))))) (q (q (q (q (q (w 0x34c068803301ca 0x12ca019c05b0862 0x127c20180e585d6 0x12740af80830912) (w 0x34c068805b0862 0x5be1ff80e482d3 0x12240b48185097a 0x34424e815f0106)) (q (w 0x117c02d843101a6 0x190425e405b8066 0x117c02d817502da 0x6140a940338066) (w 0x54e2be854a80b7 0x16c2598185093e 0x16e017849901a2 0x57c041816f0911))) (q (q (w 0x34c068805b097a 0x10940a7829080b7 0x33c069805b0862 0xcc01784990746) (w 0x53e0b6849e80b7 0x5a602d849d0802 0x12f402d81750939 0xa2c22f405b82d2)) (q (w 0x12f2019c03300b6 0xb341fa405b8512 0x17c0c7847b02d3 0x33c069814d0292) (w 0x5360178499074a 0x53421183f902a5 0x12740c2849f07c2 0xa2c259845f02ea)))) (q (q (q (w 0xbc24c80d1050a 0xcc260805b074e 0x16c06a84aa80b7 0x54e2058446829b) (w 0x3920a6c3310299 0x12240a684bd051e 0x34c068815f0106 0x3961b2859481a3)) (q (w 0xec416286090b25 0x5bc14784b282df 0x10e40a48059031e 0x34c0688431084a) (w 0x130402d84ab019e 0x53425e839f0066 0x53a017c02f0932 0xbc24e845f080a))) (q (q (w 0xbea067c14d097a 0x34e06480d18486 0xd5c16f84b90c89 0x9f408f84550492) (w 0xec425c80cd0a8a 0x130406784b3058a 0x127402d84ab0066 0x53425e8297005e)) (q (w 0xf042f984b6805f 0xea401783bd097a 0xbe01783bd097a 0x12ba019c33104d9) (w 0x16e198802f0bf6 0x155a067c4b90839 0xf4421e411f810a 0x33a0a4c31306b6))))) (q (q (q (q (w 0xd8c17685950332 0x12e4066843d06ca 0xf442af802f095e 0x12e40668405093e) (w 0x16c25e802f095e 0x8e01181ec819f 0x16540db83650879 0xf4425c80cd034a)) (q (w 0x12aa066c02f095e 0x33406783b10536 0x16c25e8405093e 0xbc257832b0982) (w 0x12f41ff832a819b 0xbc25780cd00b6 0x16e1d58562805f 0x16c2066c3b50af5))) (q (q (w 0xafc1c240cf875e 0x53e056849a829b 0x18ea0b7c3cf0b59 0x87c0b741938752) (w 0x64e198819282df 0xfdc0ab839104f5 0x1d40d582d307ea 0x6ae008839282af)) (q (w 0x6ce14782a50a19 0x103a000c02f0001 0xbc082423b805e 0x47408a8370805f) (w 0x1c00684ba820b 0xdb2124c52f0022 0x10f2130c35104aa 0x42c0d740e581ca)))) (q (q (q (w 0x6442ef4107820e 0xa7c28b410b874a 0x83213dc5010a1a 0xa460f18275002a) (w 0xd0c1a2825b06d9 0xd0c1a485968627 0xcae17285a6864b 0x87c1828023060d)) (q (w 0x14ea011c3470686 0xc9c18d437187fe 0xe1607681a886ff 0x18e21c9c3310a71) (w 0xcc4204830702f2 0xd1c1a181090752 0xb641f883708743 0x89412483430692))) (q (q (w 0x14e21b8c229043e 0x78428883a3854a 0xdc416b80a2875b 0x8c31c81550626) (w 0x8a410f8109060e 0x28e19283470686 0x556199829f0a21 0x1474084801d0146)) (q (w 0x740aa8304803b 0x761a383430a3a 0x14bc051c2930655 0xc1419985110746) (w 0x8a411283470686 0x28a0aac539043e 0x14441148225043e 0xeb40f0852f0147)))))))) (q (q (q (q (q (q (q (w 0x7340e5801d02aa 0x761d085390276 0xe041a2834907f9 0xe6a00ec1c9003a) (w 0x4e400e40f981f2 0xc1c31c8304803b 0xd1412f836c82ab 0x1840e941c98686)) (q (w 0x73605e809500d2 0x18ba10fc4050a71 0xc4c051422584ca 0x7427b84050a5e) (w 0x7420184f68147 0x28c29c854d0a76 0xbac0b981c08453 0xd24114852f07fa))) (q (q (w 0x74087810d068a 0x43e0518539078e 0x8a0b9c40509ed 0x153c201853b074e) (w 0x9741e3801d09ee 0x14bc051853906da 0x424087813d0392 0x741a1810d068a)) (q (w 0x13dc10f83310047 0xc3c29d40a3803a 0xd24144851d0802 0xb94293801d09ee) (w 0x8c1c980a30a5e 0x8e0158028803b 0x741a1834506dd 0x63c0a540298662)))) (q (q (q (w 0xd241e883fc8147 0x1cc21f4109868a 0x43602184fe80e7 0xd1414985810a21) (w 0xa429c801d0686 0xb94293401d8a5e 0x5cc00ec52f003a 0x72087c0290a72)) (q (w 0x5ce0148539051e 0x42429d81c70649 0x5cc293801d07fe 0x760148539021e) (w 0x4a014c2b10ac1 0x426003800d0022 0x1382087c2eb0915 0xca418e41738bba))) (q (q (w 0xd7417f86368383 0x30421341c7864e 0x87e0b684f48393 0xf3c17f835d06fd) (w 0xb5e07683168453 0xaec16482e70211 0x42600e84dd02e6 0xc120b9c38f0609)) (q (w 0xd64074430f864e 0xc3e17f830e8627 0x4420dbc01d036d 0x742b74111803a) (w 0xc7600e8578862f 0x16520dec01d0379 0x740ce4325803a 0x1e00e8006833b))))) (q (q (q (q (w 0x42006c01d0019 0x7427e4011803a 0xd0e00e858e8657 0x16fa098c01d0261) (w 0x742d24345803a 0xd2600e8474868f 0x6aa1acc01d08a9 0x7407241ab803a)) (q (w 0x4e0038012803b 0x396194835d0c6d 0x160a1b7c0110945 0x4a1b8c043067e) (w 0x112a1bfc011001a 0xdba1c9c0070022 0x13d21b7c007001a 0x4cc08843a18802))) (q (q (w 0x48c0ce43a3825e 0x95413083f306ee 0x1382091c3b306a2 0xcfc1ba41098212) (w 0x341c943ad84b6 0xcfc31a83ac8727 0x73c0ec43bb8272 0xd2c1d78172839f)) (q (w 0x10b20b9c5bb066a 0xd8418d40e381c6 0xb7c16584d483b3 0x97c17d436185ce) (w 0xd9e1b3837284bf 0xef61a58335060d 0xf0615e82cb0021 0xfa61a681dd0611)))) (q (q (q (w 0xfb616f82e709a9 0x50a16cc2ad05b1 0xfde10882150482 0x96c086831706e1) (w 0xdc612b82fa821b 0x1352205c25506ed 0xb2426a440f85be 0x161428944178576)) (q (w 0xb8426a44198a62 0x11dc05c841905d2 0x35c1de40b98a62 0xba62f281b685c3) (w 0x17ba1a1c36b0685 0xaec1c9436b87c2 0x6940d18638877b 0xd2c2c58409060e))) (q (q (w 0x10761c58389074e 0xebc18283130615 0x794073830a8627 0x6ac126837681cf) (w 0xc141f1813103ba 0x162c067838f060e 0x33e199834b075e 0x3422741ab8a1e)) (q (w 0xb8220fc011000e 0xdda170c0dd075e 0xd62216c25506a2 0x6b618e81ad06ca) (w 0x162c0aa8119060d 0xd2c1d783890716 0xb9c20b44398662 0x124a21fc5dd087b)))))) (q (q (q (q (q (w 0x90c1b6444782ba 0xd5c16a83f086db 0x4410180f885ab 0x16d4068830105be) (w 0xfc41e381750182 0xb540b4819f059a 0x6ba07cc3a707c2 0x4fc0854169831a)) (q (w 0xfd406885aa8217 0x11dc06082cd0832 0xdac207418d8a62 0xfc408383570692) (w 0xf841d784bf0a8a 0x67e19983e8820f 0x17520abc3b702ad 0xedc07341af8752))) (q (q (w 0x80e1cf860a81cf 0xe1216ac32d06d1 0xf0c16b43018786 0xe2c1a5860085af) (w 0x143a1a4c1af0712 0x15442da43578c06 0xe1621c83de86d3 0x574087439f874e)) (q (w 0xe9407c847f0322 0xe7c271833709ae 0x9bc1ab836902ea 0xa2c14383a704fe) (w 0x10740d740f9850a 0x3e423584670aa2 0x28a087c2870516 0xcdc1cf40a3884a)))) (q (q (q (w 0x5740c284ee82bb 0x3e614380f9021e 0x11ac1d385510691 0x3e41458287021f) (w 0x16d207cc0f902fe 0x11ac1d381758682 0x61c07c828b050e 0x8d41f840f981f2)) (q (w 0xd2619985528683 0x63c0c8818d090d 0x10f4068840e831b 0x73a1abc5310832) (w 0x27c138822d0136 0x10dc20984410142 0x6c40a381c501c2 0xac420b823f06d6))) (q (q (w 0x53c27583d3020e 0x98c26f83a50322 0x2ac05c84930a6e 0x117409580c1090e) (w 0xd5c06484f9018e 0x14c41458477050e 0x26e07c84cf050a 0xf3c17f832903b1)) (q (w 0xf1407580ed0a6a 0x6740e2843507f2 0x13ac0da8617031e 0x13e4095809b02ce) (w 0x2ac06380c908ba 0x133c05c849306ae 0x14c41458477097e 0x3e41438513050a))))) (q (q (q (q (w 0x2e40c684468137 0x5c427583af074a 0x11dc14282870136 0x156407c84df0516) (w 0x5ec145809b01f6 0x26c07c828b08ee 0xa14143850e8137 0x14409282288173)) (q (w 0xccc09182d880a3 0x3861f086230b76 0x2e201dc03b0129 0x14c41d383c70baa) (w 0x17c26b40b9850a 0xb340c940eb88fe 0x3e40ae80ea81f3 0x26e05c809b050e))) (q (q (w 0xa1c04d817f021d 0x10fc05c409b8516 0x4a04dc09b0173 0xb9c16f832b0022) (w 0xa1c0ba846a8027 0x61c1d3809b0516 0x26e14480b90136 0x34008800703ad)) (q (w 0xafc16783928173 0xdec00f827481d7 0xb2431940f983d6 0xca42ba41078576) (w 0xb3c26a410f85fe 0x8dc1394123857e 0x51e0328506824b 0x7420aec2970b21)))) (q (q (q (w 0x79c115800d0022 0x6b42b3417583d6 0x18c03784ba831b 0x7540e8862e8327) (w 0x3400380110456 0xbec068814d04ae 0xd8c22940d1858a 0xafc09185af0666)) (q (w 0xa3c14685130bba 0x15c2091c3b10c36 0xd2c0f083330c56 0x99c13941ad8762) (w 0xbd20e7c3b1057e 0x76615f83ef0c52 0x720f5c24503fd 0xdca0d2c1a5036e))) (q (q (w 0x90c08bc353022e 0x8fe0d28616845b 0x9161d883310709 0x16ec0b983e302e9) (w 0xd8c17981d882e7 0x18c415f81cb0492 0xec42d985dd0aba 0x72e091827f0696)) (q (w 0xd9a0ecc2930a1d 0x66e0cd83250262 0x8b61b1822d06b1 0xdcc2488129029d) (w 0x13a41b1824305e6 0xafc2428249045a 0xd2c2ee858b05a6 0x12d427a83e10b66))))))) (q (q (q (q (q (q (w 0x53e0e5812309ba 0x62c06880910bcd 0x53c16285bb0722 0xa4c0d540918396) (w 0x116a0a7c4b50346 0x4a4095837304a2 0xf141fc8435038a 0xbcc24880ad036a)) (q (w 0x8b429684e901da 0x674124836500a2 0x17742ae82bf031e 0xd2c0a784f50b66) (w 0x12d429884cd090a 0x2440ab81230762 0xb3c12440518c1a 0x53e0b98091857e))) (q (q (w 0x38c1d186270221 0xcd41a5838f07ca 0x53c1b1836c81c7 0x144091834b066a) (w 0xa5c149846a829f 0x16ec071817282af 0x1440a782c505c2 0x38e14a847080a3)) (q (w 0x144287824502fe 0x61c071414f8246 0x48c2878051029e 0xe2c1a5840881c7) (w 0x38c0f0833707be 0x153a071c0510762 0xb1419885bb0712 0x53e11581d48247)))) (q (q (q (w 0x146028812301c5 0x14428c828d0a15 0xcd420a40e38136 0x13c42a0813907c2) (w 0xebc25683eb080a 0x48c0c1851e8247 0x48e04d80510a32 0x41e2ee82e7020d)) (q (w 0x38e028809b01c6 0x41e04d8051020d 0x33c0aa838b0039 0x1794174833301c2) (w 0xebc25683eb0a82 0x76028809b01c6 0x101428f85870a99 0x81400e80e189e2))) (q (q (w 0x14404d851901c6 0x14428c80e10246 0x41c07182050136 0x146064810c803b) (w 0x83a070c28f03b1 0x178a071c33b03c2 0x9c105410780de 0x954003410d842a)) (q (w 0xa342894123849a 0xcc42fe41558a62 0x60e1af859882e7 0x9ca00cc01903a1) (w 0x58a083c275020e 0xac07a41638112 0x16f207ac31b0632 0x3741cd418b8576))))) (q (q (q (q (w 0x26c31940db81b6 0x95c1bf41a38b4e 0x72e1c085428357 0x14a0ecc3890539) (w 0x13a029c25d026e 0x2a6054804f8496 0x8a209bc2a90341 0x9ca015c1c70056)) (q (w 0xed420f81750586 0xbbc176837e8343 0x82c01180188453 0x660fb83d5023e) (w 0x7b2011c01d09b5 0x8dc00281af0a9e 0x35c198830b060e 0x12fc1e380dd0752))) (q (q (w 0x9941d880da823f 0x7420084c281b7 0x2c00284a10962 0xf8406d41af801e) (w 0xb9420284b481b7 0x2c00284a1035e 0xf4406d41af801e 0x35c1d781be81b7)) (q (w 0x6bc08f41bf81ba 0x8b60c284be83db 0x37406b83330ae9 0xb941ff84b481bb) (w 0x36c22842458986 0x129417284b50536 0x1400780db803a 0x94a122c2450016)))) (q (q (q (w 0xb7c115824b8586 0x12a4128c0c905ce 0xa3c1498451096a 0x3c12284b10512) (w 0x7b4230800b000a 0x7b60f68461045a 0x8b625682890961 0x14f2129c3b904e5)) (q (w 0x1bc13c4263803a 0x60e0fd818284e3 0x7ee2b881e10bc5 0xdc2033c3b900cd) (w 0x9a4033428d8586 0x296052815e80cf 0x9da0f1c1e304e1 0x1540e942718582))) (q (q (w 0xd542054055803e 0xb360428282853b 0x88e10c822305b5 0x7c61a381f1000d) (w 0x2520f3c1e70be9 0x31c12f42d380d2 0x97e17284dc818f 0x6aa16cc00300f1)) (q (w 0x187c26f41ab849e 0x1702174c28905c3 0x67a179c33304aa 0xbcc09480fd01be) (w 0x136c14d825e81bf 0x15a07ec2e105d2 0xf540c140578282 0x60e1a6830e8283)))))) (q (q (q (q (q (w 0x7fe0e3802b03fd 0xa0410682370681 0xf42e342e9870e 0xc1e193814085eb) (w 0x38a0fec1fd0bc1 0x8a2071c03903ea 0x97c1ff84e10b66 0x2416c422985c2)) (q (w 0xa0c10482008013 0xaac28642018bd2 0x8260ae852902ae 0x2c622d80b10921) (w 0x97e1da81750609 0x9e413982c10011 0xb0c1c9427984ce 0x94423442d98572))) (q (q (w 0xa5c0a8844f096a 0x12c41448293051e 0x3c002800b048a 0xed42e84151836e) (w 0xae416184d4836f 0x2a609380a8848b 0x552048c2c50121 0x35c02a412781c2)) (q (w 0x556046820880ab 0xb320b1c3d702c5 0x9942e1420984d6 0x6606c801884a3) (w 0xba206cc3b5020d 0x7740c141078722 0x32415684268307 0x20604080b6851f)))) (q (q (q (w 0x6be0a881af0379 0x13ca0dec3450b39 0xb3627c84f10512 0xb8604280870975) (w 0x159a174c0650c25 0x22c316430f831e 0xb4e01e82d28117 0x33210bc3cd042d)) (q (w 0x14f218cc2670572 0x54218dc61f0512 0x4e419780f3069e 0x5461e781b681e7) (w 0x6de13382b90a8d 0xdba192c07103cd 0x14cc0db832505ce 0x13ec202853c836f))) (q (q (w 0x1682192c17702fe 0xc940db432982ee 0x3d619380f4836f 0x14ac17283290a65) (w 0x6de0db85210636 0x6de0db817f0a79 0x9d2009c28d0025 0x1040e641e983d2)) (q (w 0x5c2ba41cd83f2 0x422192c3950bc6 0x187c26f8401080a 0xee034803a8213) (w 0xbe407e801309b1 0xb9414b84da8027 0x42426980c908ca 0x4c17d861f09be))))) (q (q (q (q (w 0x1362009c2df0356 0x1384011822901fa 0x137c00984dd07fe 0x18d427640138c3e) (w 0x34c12b85a68047 0xb9c2d340d385f6 0x34e06982c301fb 0x6cc13d852305be)) (q (w 0x34e14780d28213 0x66e1a5819b07e5 0x16cc0a685a7049a 0xffc29583e10762) (w 0x42425880d30a46 0x1034052815a81a7 0x80c211842b07f2 0x5b427380ed027e))) (q (q (w 0x5dc009805f032e 0xb2c29585250906 0xb9c2d382c902de 0x109c158828f0962) (w 0x145c1ed80510996 0x34c29f82eb091e 0xb9c0d140518212 0x3440c5827b0b0a)) (q (w 0x1004202852b0a46 0x3f2028c05109e6 0x55414684270572 0x145c154852307b2) (w 0x146028846f0546 0x16ec15d82c901f9 0x5dc00940a587c2 0x34e0cb820281a3)))) (q (q (q (w 0xb7c2d340fd80be 0xac2c481ea8213 0x14941ae8345038e 0xd7417f80f48057) (w 0xa8c23740f5879e 0x4220b7c0510192 0x5bc28b82e70b66 0x90c0cd41098a7e)) (q (w 0x169c1d884b107c2 0x177408482cf057e 0x96c19681bc8213 0x9d40ed85a682df) (w 0x55416f82f905ce 0x16402e851702ef 0x148c062848307b2 0x14ac1ff856908de))) (q (q (w 0x17602881c30212 0xeea0c5c3d902a9 0x106c06f419b84b6 0x3b4047841101bf) (w 0x76c0cd84cb0062 0x145c16f82e70b4e 0x1740c583dd0546 0x15a423780ab00fe)) (q (w 0x116405d848f0386 0x14ac1ff85230196 0xc618880510212 0x50c10682910089) (w 0x76c0cd81650012 0x5dc17c82e70b4e 0x3141ec82a30a2e 0x70c2b4846f0196))))))))) (q (q (q (q (q (q (q (q (w 0x139c16f831100a2 0xffc291825b0062 0xf640aa81090a56 0xffc0e1856908de) (w 0xac02881090a56 0x42429583ff0a46 0x15240a5402b8962 0x148a018c13f0322)) (q (w 0x1004202852b014a 0x140a015c02b09e6 0xb0c0f4405185de 0x23e04381fc80bb) (w 0x296295831b0a41 0x160a055c1790025 0x96c18b85b7004e 0x2ee0fa820a804f))) (q (q (w 0xa72062c1650025 0x5bc0a140cb826a 0x5c10c825b041e 0x67c0ef8003000a) (w 0x11ba084c2e50666 0x1a09ac46d0512 0x42608482df05ce 0x52e24182890901)) (q (w 0x5562d382890c65 0xb9c14b816d016d 0x82a05bc02b05be 0x7c4006801103a2) (w 0x8aa0bbc2e305ba 0x5dc0bcc2dd05c6 0x42405b833304b6 0x32c074819e816f)))) (q (q (q (w 0x5960b581650666 0x5ae29282890a35 0x2de0848165016d 0x143414680c902ad) (w 0xb9c20f4109816e 0x42605b810905be 0x59617182dd083d 0x59410c821d0341)) (q (w 0x42605b810904ca 0x142c14482e50a19 0x11e205bc0b70212 0x742914109836e) (w 0xb2c15e800682cb 0x5f60be801282ef 0x7520bfc17f0025 0xd604a803b006a))) (q (q (w 0x9c201dc3ab0b9d 0x1c0a7418b84ce 0xbb40ba414f801a 0xbbc075819b84e6) (w 0x741d884cb04ca 0x3ae30f84cf0b8a 0x68630f8289099d 0x13420d5c61f0b91)) (q (w 0x132c1e881ab047e 0x125c07584c90342 0x30c09d804881d7 0x30e16885b88093) (w 0x4ee03682d10bad 0xb620d0c06d0ae1 0xe4a0d5c2fb05ce 0xa340d5824f05be))))) (q (q (q (q (w 0x132c14484c88357 0x133c06482e50356 0x6ae07584cd0c3e 0x118c17282970995) (w 0x133c07584cd0356 0x78406c40eb8c3e 0x1d603a801281b3 0xbbc2ee82c90779)) (q (w 0x3ae07584c48357 0x6ac26541b38802 0x133c0d984d1003a 0x101407541ab8c3e) (w 0xff2075c1ab099a 0x5a2090c3650242 0x45e1f083fd022e 0x3ae075861f099d))) (q (q (w 0x1ea035c06b0025 0x1ee16381770782 0x4a02ec06f00b9 0x51403c407180e2) (w 0x5a61db801280f3 0x4a0bbc3b30025 0x5ec00941ab8772 0x59e0b3801282f7)) (q (w 0x3a20c4c1450311 0x163400940e9828a 0x6760ce80128367 0x4a03bc0770025) (w 0x5142f141b78b9a 0x76e3088012837b 0x4a0f4c1450625 0x94c00940e781ce)))) (q (q (q (w 0x19e033801283d7 0x220fac14504f1 0x5141924009828a 0x4e084801283fb) (w 0x362084c14503f5 0x51408b40d9828a 0x1ee0a2807a822f 0xc220a2c02b0a51)) (q (w 0x7ee1a68377045e 0x14f20a3c5d9028d 0x83e00e82038806 0x13d428780cf0a65) (w 0x26c18d40cf896a 0xb0c15c855a8137 0x52e0a58486843b 0x4fc0af80a70351))) (q (q (w 0xd341998304814f 0x21c04a41a983ba 0x18410d4229806e 0x48c10a406180d2) (w 0x187c29440698666 0x13aa117c02b0457 0x1122121c16d0c0a 0x93e30a80dd05ea)) (q (w 0x362129c23105b5 0x9340a740d98666 0x185413382718462 0x53a06cc0d9049e) (w 0x155410882330482 0xe540f083b50676 0x185406e82f504ce 0x6da06cc0d9049e)))))) (q (q (q (q (q (w 0x99c12780d904e2 0xdc0e940d98c2a 0x13e201bc2150416 0xab400641b78806) (w 0xdc12680cd0462 0x18541da81e30666 0x9060f080d901ba 0x84416d804303d1)) (q (w 0x9040e9822703ae 0xccc01b823104b6 0x6cc0d080cd03c6 0xed406e861501b2) (w 0xd2c12f403783c2 0xab405cc2db0172 0x82c118825b049a 0x542066c33303c2))) (q (q (w 0x99c157857100aa 0x43c0c182db00ab 0x7406cc2230286 0xbdc06683b504fe) (w 0x14240e780b882a3 0x68630c833303c2 0x32c00f813901d1 0x7e199819f05e6)) (q (w 0x168400f82ad05b5 0xac17b80ff0342 0xb140b2415182a2 0x3341da80d88367) (w 0xdd206cc1510366 0x3a40088101048e 0x15c400b811d00f2 0xe2c1c685cb060a)))) (q (q (q (w 0xccc01b81e1076a 0x131c161831904b6 0x5c00881d282a3 0x37417f810f05aa) (w 0xc6416181510b6e 0x36606680d9098e 0xfc00a81fd0ae1 0x404074401583c2)) (q (w 0xb6c0cf82f3022a 0x6841998015055a 0x94a01fc0d905ca 0x68401f8215055a) (w 0xccc0f080d905ca 0x17ac00f81b6807f 0xab416d83b501fe 0x14f429882e50342))) (q (q (w 0xed417281a10bd6 0x60c0a1401f807e 0x4041d640d98432 0x88c123810501d2) (w 0xfdc0a18207002a 0x7c066833303c2 0x91402a80b881ff 0x36419980ff03e6)) (q (w 0x7c01f83b5019a 0x7c01f8529003a 0xfc08785b6807f 0x7e30f801f019a) (w 0xe40d484c705b5 0x15c40d68109072a 0x7c001800903ea 0xccc01b81e1076a))))) (q (q (q (q (w 0x9a407c80788007 0xc1398275072a 0xccc01b81e1076a 0xe4303800c8007) (w 0x99c0de81d50352 0x9cc03982e9072a 0xccc0f083b501ba 0x93407140098006)) (q (w 0x9a40a781bd03aa 0x7e19981e101ba 0xe6006824d0175 0x15d412e81030089) (w 0x74c0eb82110416 0x37400f857100ca 0xb441608039006e 0x78419980030012))) (q (q (w 0x7c00a8068803f 0x78400180090582 0x39c11040038666 0x62c1ca814f0072) (w 0x37403a83790ae2 0xc0338333076a 0x96c05c400983c2 0x8840ea820b03d6)) (q (w 0xccc06e81d30436 0x240f0800300ce 0xe412a810c8013 0x39c1ca8076802b) (w 0x78400a8008803f 0x261998003003e 0x78400182ad03d5 0x14ca001c00904ce)))) (q (q (q (w 0x6a412440098742 0x14c200ac38f07ce 0xed42f6401f8806 0xfe090819c8073) (w 0xd442b381210639 0x604075404584aa 0x19614a850a80ab 0x19e272828909cd)) (q (w 0x1ce11b82330419 0x1d604280870a0d 0x3aa03bc0030a3d 0xffc25d408582fa) (w 0x1034053809e8173 0x33619c80ea8177 0x108c21583f90175 0x244092827c8177))) (q (q (w 0x36617682ef0492 0xd740ff8345080d 0x922071c327038e 0xbb418383270afe) (w 0x39e25a834506ba 0x6ec0dc80f301e9 0x3ce1e48531096a 0xc9c07185db0029)) (q (w 0xe3c1c180e7096a 0xd741e780f307fa 0x95417a8106802b 0xf4412482090506) (w 0xc540f782ed05de 0x12d40da815b06fa 0x10c407683bf02ca 0x69406740e3888a))))))) (q (q (q (q (q (q (w 0x12d407184f507a2 0x1f4287816507d6 0x52203ec07f08e2 0x5640af81b106fa) (w 0x3b41df816500fa 0x2c203ec4450862 0xebc1a4407f8166 0x2ce14a844e8163)) (q (w 0x2cc0e880dd0459 0x7b40e8811f094a 0x130a067c1d105ca 0x187c28381d101b6) (w 0x141c06784bb07fe 0x128c0df80cf8c3e 0x12941e8823e81b7 0x37625180db003a))) (q (q (w 0x141a071c01d0945 0x89425d8173080a 0x128c06780dd0942 0x128a06ec0e3094a) (w 0x38e0eb80cf0162 0x107a073c33f01d5 0x89c110829f01c6 0x37422880db0436)) (q (w 0x36e00780da81c7 0x582024c2590091 0x79403440f3877e 0xd605e803480d3) (w 0x3aa07ac1850485 0x4cc07540f9830e 0x40609c80ea81ff 0x3aa081c33501d5)))) (q (q (q (w 0x10c0754105825e 0x41e0b880ea8087 0x132075c17b01d5 0x3ec07b404d81f6) (w 0x3a607d80e881ef 0x622084c0fb0279 0x5cc28340fb81f6 0x89c11081a301c6)) (q (w 0x128c06e80db0436 0x924071c3ff01bb 0x884113821b05ca 0xcc4087c507021b) (w 0x1e403d8272822b 0x141a03cc3b504a2 0x5a406e85f90802 0xaac283407b822a))) (q (q (w 0x128406884690156 0x474074407b80f6 0xea4204830b0157 0x33c08a810f023b) (w 0xc1203dc07b03ae 0x141a055c30b0156 0x436086810f8c3e 0x37420080550941)) (q (w 0x2340f6807a822b 0x113a03dc4a5022a 0x113a03dc07b006e 0x1ee03d80030526) (w 0xa2425281ed0219 0x1ee03d8451011a 0x23603d80f90a0d 0xea419880ab02fd))))) (q (q (q (q (w 0x1ec28381d7019e 0xcc408e407b811a 0x2341518506811b 0x1ec23481d7019e) (w 0xffc0bc84ba822b 0xea41a6850701ba 0x43406b830b0612 0x4540eb80cf0206)) (q (w 0x1144066826c81af 0x75c067808d01ae 0x2340718506811b 0x1ec171807881c7) (w 0x38c25d80cf04ca 0x129203cc0d708a2 0x1ec2348079052e 0x2e203cc61f0a0e))) (q (q (w 0x2e606e810f05ca 0x2e42528289021d 0x114400180b2819f 0x11a405c84a5019e) (w 0x414088407b80f6 0x39c10940b381fe 0x6c07440b98086 0xd34186823d0236)) (q (w 0x30c291401b84ae 0x1464155850f052e 0x186417682490546 0xaac28c85230a1e) (w 0x13d2061c2a3052e 0x33e2008015802a 0x35e061803708e1 0xdda02bc09d00ad)))) (q (q (q (w 0x1ec13580570166 0x1840ef823705c2 0x159412a81f9042a 0x10e0738043096a) (w 0x1ec17681f10411 0x2e204ec3d1096a 0x27417681f10246 0x35c29f8043096a)) (q (w 0x92204ec0c308e2 0x7e417680b9049a 0x30c2388043013a 0x92204ec0d70a7e) (w 0xf403440b385de 0x37a06ec2ed05c2 0x7ea071c0ed0642 0x32c02b80e90262))) (q (q (w 0x254169820100f6 0x6d427a856b01a2 0x7e403081f707a2 0xbc42488281096a) (w 0x714187801280c3 0x13d403f84010256 0xbc4030830101a2 0x11c425a81cd08b6)) (q (w 0x7dc29680e30876 0x38c219847101ba 0x14ca030c1f70a5a 0x634004407f8802) (w 0x184274800982da 0x14a030c471096a 0x22c0d780a9017a 0xd407d806a80a7)))))) (q (q (q (q (q (w 0x13a01ac2f50092 0xb402980350242 0x8340ef823900f6 0x7641cc82f500e6) (w 0x18417882090506 0xbb4059825501ba 0x11c41ec84b5013a 0x35c29f83d10186)) (q (w 0xe1c1ca81a8805b 0xd606e83d10506 0x7e40fb80090099 0x2625a8043006a) (w 0x2401ac2ed0165 0x11c406b853f005a 0xbbc29140098186 0xb41768248805b))) (q (q (w 0x1b413280390a46 0xa7c28c84710a46 0x30c004850f01c2 0xb630f85308013) (w 0xcf429840098012 0x16cc12440398a1e 0x10e200853305de 0x12613283b501b1)) (q (w 0x5d418a82fd0155 0xb8421185e90886 0x168c02c806f01a6 0x99417680490a66) (w 0x153c29881270a46 0x1361da8009090a 0xf1c1e881270a45 0xc8c102804d009f)))) (q (q (q (w 0xed402485a2809b 0x7bc18180870326 0x148c1768265009a 0x24027854f024e) (w 0xb3c03f4049840a 0x9941da817504e6 0x17a40b684f50492 0x99402484e90112)) (q (w 0x49c29182ed0a62 0x126102804f0a9e 0x1514026c2ef0121 0x63c0cb85330762) (w 0x5603f801480a7 0x541d8809104ed 0x14b4177808f0326 0x49c29182650092))) (q (q (w 0x814027854f0a62 0x5401b850e802b 0x18140a982d6802b 0x5b41b984e906b6) (w 0x8c420084f50686 0x9240ba834d04e6 0xb8418185e903de 0xbb42d1805900de)) (q (w 0xc7c25a852d076a 0x14c13283d1002a 0x33c2998009090a 0x2440cd40498a66) (w 0x99402483b105de 0x148c01b80e08093 0x14c2024c049009f 0x5602480150662))))) (q (q (q (q (w 0x168a024c04f0a61 0x76c026826505da 0x14c402781ab00e2 0x56004801502fe) (w 0x1361e480cf0a61 0x14cc196835d04c1 0xbb41778249009a 0x14c429f829f0a1e)) (q (w 0x13600a85190792 0xebc03e80a30331 0x10a2027c13f0642 0x13c29980fd01be) (w 0x3b42878321073a 0x13e27a80d100be 0xd402782f10921 0xd4401f404f8a5a))) (q (q (w 0xf8425a819904aa 0x109408580b302ee 0x1244200853300fa 0x14b4190804f05e2) (w 0xfe28782ed07a2 0x2c2027c16709d1 0xe5c0584053872a 0x16a407b83fb02c6)) (q (w 0xfc408b823500a6 0xd4409081c30332 0xf441f0803504aa 0x13c2008533075e) (w 0xfc274821f09d2 0x121429f829f0a1e 0x13400a85190012 0xbc429f4015805a)))) (q (q (q (w 0x9bc00a80f90a62 0x14641788048807f 0x352024c491007e 0x54024804d819a) (w 0xfe248803f0a32 0x14ca024c04d0a61 0x148c2008043029a 0x5401b804901c2)) (q (w 0x14cc073842c806f 0xc401a81290802 0xa7c274850f036a 0xe9402f856d020e) (w 0x121401f80ad002a 0x2601b85190012 0x26004801501d5 0xdc004853f0ad9))) (q (q (w 0x5402a4009802a 0xb2004c00909ea 0x24238850f0556 0xa8401c40158006) (w 0x11c400a85190546 0xccc2f840098012 0xf440d2401583ba 0x6741188120805b)) (q (w 0xf841a8819907e2 0xa6c278403182ee 0xbbc176855b0b66 0x36a016c617005a) (w 0xaa01ac0050016 0xd4202801d005a 0x22016c00907fe 0xa9428a40358536)))))))) (q (q (q (q (q (q (w 0xffc01a85210006 0xb94016c009005a 0x7600e802b006b 0x40c1a780ff06ed) (w 0x29420082cc806f 0xe600e83d9006a 0x145401a82930055 0xda00ec01d0802)) (q (w 0x1c41ca804b0036 0x79c1a68273047a 0x17406383b502ea 0x6e14680c104ae) (w 0xb9c16f821d0ab6 0x55c01c802d003a 0xe400180350056 0xde19384ec803b))) (q (q (w 0x1c008800d00f1 0xfe01a827a8073 0x32414682df0071 0xfc00e82e702ae) (w 0xe601680350056 0xac01c80d102ad 0x1ea01cc01d006a 0x1e008800d000e)) (q (w 0x2c03c400d85ce 0x72008c00f000a 0x2dc016403f80aa 0x10e01c8205003a) (w 0x5bc07380270171 0xa2400e846d04b6 0xb401c82e50056 0x40416f8080804f)))) (q (q (q (w 0x9c125803f01ce 0xe40168011003a 0x3cc06f8432804f 0x55407683210106) (w 0xa3c173816b091a 0x19c236816f05d6 0xac1448011003a 0x9c01c82e50086)) (q (w 0xb7c0064011805a 0xe401680110496 0xb4172802b052e 0xac14b8134801b) (w 0x340648011806a 0xe4001802d003a 0x340688010801b 0x3601c8003003a))) (q (q (w 0xbbc1768045000d 0x1a008c3d107c2 0x504003401d85da 0xc400e402785da) (w 0x15fc013401d85de 0x761e8801c804f 0xd7416f8037000d 0x14005807a800f)) (q (w 0x16cc0284005801e 0x3e31082028017 0xbb40a3837909a9 0x175a012c02505de) (w 0x14008402b80da 0x3e2ff800e8023 0x187c016c2e50a61 0x41c275400f801e))))) (q (q (q (q (w 0x13d415984fa8063 0xc153403589e2 0xde30f84770a62 0xad424381a70051) (w 0x13e429880370a3e 0xa9a014c00f0c3e 0xac4159851f004a 0x14f423b82b7090e)) (q (w 0xb9430f85310052 0x5d403a85e8804b 0xad428f802104e6 0x72c1c883e3090e) (w 0x15841a585bb034e 0x14f427c82b1075e 0x86298800f004a 0x147c24382650055))) (q (q (w 0x14c401082b3056e 0x8617280250562 0x21c2f4814d02e9 0x16c2e98063011a) (w 0x13c427d82650076 0xac423e82b5056e 0x61400784f50796 0xd2014c0250042)) (q (w 0xac4014861d02e6 0x3c0128021030a 0xc09b400f85ca 0x2c29e4021854e) (w 0x4429e40258806 0x8429840118806 0x14088402188ee 0xae00281308053)))) (q (q (q (w 0x7201ac0050689 0xb940104005800a 0x3d2010c42f003b 0xed42d180590176) (w 0x99429a83c3001e 0x2c29e819705da 0x741788493015e 0x8407684870a62)) (q (w 0x2e275853509f2 0x2c01bc2990a3d 0x9a005c5310a26 0x2c193835d006a) (w 0x13e400e816d09f2 0x2e298802505ca 0x147c29882990a25 0x3a2005c2e50016))) (q (q (w 0x32c0cf8015002e 0xccc17782ed09aa 0x5e00584f90042 0x108400080470259) (w 0x714089802f0476 0x6d404c809701e2 0x3bc1e18191014e 0x10dc04f80a1027e)) (q (w 0x10ac21283f9081a 0x147c02f810b0846 0x14dc282800f004a 0xc424380b50322) (w 0x14d400e82f10926 0x422000c531002e 0x185c17980410232 0xd440908015033e)))))) (q (q (q (q (q (w 0x135410181c307c2 0x417782ed0b5e 0x74005801707a2 0x16bc00c40018a62) (w 0x3940e082ed072a 0x4007c32d03ee 0x6172801d0016 0xdc132813b00a1)) (q (w 0x14c42898001003a 0x7404980148017 0x32c1b28028802b 0x15c100802b0afe) (w 0x8a404a850704d6 0xbb416984d5002a 0xf4400e80bf05de 0x56005800109f2))) (q (q (w 0x1d401e82ed00d1 0x5600e800b002a 0x2c29880110001 0x2a000c2e5002a) (w 0x74000800f05ca 0x98c29440018c3e 0xa2c03b815c8017 0x11dc000800f8a52)) (q (w 0x5614280768023 0xbdc00081270a51 0x560008529002a 0x144a00bc2870a3d) (w 0xb7c00d4019850e 0x14c4173801107da 0x42948017002a 0xb9c12240118a26)))) (q (q (q (w 0x5c00a85310022 0x4628980010a52 0xccc0ee80070045 0x96c00083ed05ce) (w 0x600a85310022 0x2008c3610391 0x1a000c00d0c3e 0x4002400785ce)) (q (w 0x34019853c800b 0x340054015800a 0x4042400b802a 0x2e30f800a802b) (w 0x3aa00bc00d08ed 0x100c004401b8002 0x740f383ec803b 0x34427c80710016))) (q (q (w 0x2e00b800d0002 0x2a003c0070a69 0x14a40168003054e 0x144c0058295001a) (w 0xe30f800d0006 0x8bc00284030025 0x34427c400b8002 0x2c00ec00d08ee)) (q (w 0x34107400b8002 0x4dc000801d0016 0xc2b9400b8006 0x187c005401d8002) (w 0x86006851e8017 0x31200ec003003a 0x40b440238002 0x9e0008166804b))))) (q (q (q (q (w 0x5fa009c0010025 0x406840298002 0xae00685308003 0x4c04d8005045d) (w 0x17e400b4013803a 0x9600d8103004a 0x11bc144801508ed 0x5600e801b004a)) (q (w 0xfb2004c00b0011 0x2b40e2812905e6 0x10d4008814b032a 0x124c0da83c507f2) (w 0x46001802905d6 0x3b400880290031 0x24172800d0456 0x4600e8013002a))) (q (q (w 0xb9400880290599 0x600180010012 0x11da008c00b089a 0x4423782890c3e) (w 0xaa000c01d0002 0x4005852d0792 0xa400080068017 0x5a003c00d0016)) (q (w 0x400384730792 0x1e17280088003 0x3a004c0650a2d 0xa84286400b867a) (w 0x22007c0030a2e 0x2c00780030516 0x60008007001a 0x4006861f09d5)))) (q (q (w 0x1e00180208003 0x7c00680050a79 0x1630f82e5001a 0x1c144802708ed) (w 0x85c0008005045e 0xa2c0a240078002 0x1c00280030042 0x13e2001c001042e)) (w 0xc000800d0046 0x1042e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2612836 : (runProg 5 (evenMask 217) (s2612836,get4 s2612836 0) p2612836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h64 h92 h111 h114 h120 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1814,(R u64 Z3277 64),(R (R u1 Z18 1) u5 5)⟩,⟨Z522,(R u111 Z2207 111),Z3950,Z522⟩,⟨Z1027,(R u114 Z2568 114),Z4084,Z1027⟩,⟨(R u92 Z1437 92),(R u121 Z2930 121),(R u92 Z1437 92),(R u92 Z1437 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1894 101),Z3546,(R u65 Z70 65)⟩,⟨Z697,(R u44 Z2238 44),Z3988,Z697⟩,⟨(R u85 Z1157 85),Z2656,Z4122,(R u85 Z1157 85)⟩,⟨Z1537,(R u57 Z2952 57),Z1537,Z1537⟩⟩,⟨⟨Z185,(R u101 Z1985 101),Z3708,Z185⟩,⟨Z816,Z2362,Z4013,Z816⟩,⟨(R u121 Z1280 121),Z2693,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1600,(R u57 Z3013 57),Z1600,Z1600⟩⟩,⟨⟨Z486,Z2064,Z3921,Z486⟩,⟨Z897,(R u111 Z2412 111),Z4048,Z897⟩,⟨(R Z1366 u28 28),(R u120 Z2839 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u114 Z1752 114),(R u127 (R u121 Z3132 121) 127),(R u114 Z1752 114),(R u114 Z1752 114)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1854,Z3321,(R u65 Z25 65)⟩,⟨Z548,(R u44 Z2226 44),Z3961,Z548⟩,⟨(R u85 Z1064 85),(R u114 Z2590 114),Z4100,(R u85 Z1064 85)⟩,⟨(R u92 Z1442 92),(R u121 Z2935 121),(R u92 Z1442 92),(R u92 Z1442 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1901 101),Z3568,(R u65 Z128 65)⟩,⟨(R u111 Z770 111),(R u44 Z2242 44),Z3994,(R u111 Z770 111)⟩,⟨Z1182,(R u114 Z2676 114),Z4130,Z1182⟩,⟨Z1544,(R u121 (R u114 Z2974 114) 121),Z1544,Z1544⟩⟩,⟨⟨Z288,(R u111 (R u101 Z1998 101) 111),Z3830,Z288⟩,⟨Z822,Z2369,Z4023,Z822⟩,⟨(R Z1310 u28 28),(R u101 (R u85 Z2746 85) 101),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u92 Z1637 92),(R u121 Z3027 121),(R u92 Z1637 92),(R u92 Z1637 92)⟩⟩,⟨⟨Z496,(R u121 Z2100 121),Z3927,Z496⟩,⟨Z930,(R u111 Z2417 111),Z4056,Z930⟩,⟨(R u92 Z1424 92),(R u127 Z2849 127),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z1756,(R u127 (R u121 Z3144 121) 127),Z1756,Z1756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1868 u108 108),Z3436,(R u65 Z32 65)⟩,⟨(R u92 Z603 92),(R u44 Z2230 44),Z3972,(R u92 Z603 92)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2594,Z4109,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1512,(R u121 Z2940 121),Z1512,Z1512⟩⟩,⟨⟨Z158,(R u101 Z1933 101),Z3574,Z158⟩,⟨Z785,Z2329,Z3998,Z785⟩,⟨(R u120 Z1217 120),(R u120 (R u114 Z2684 114) 120),Z4138,(R u120 Z1217 120)⟩,⟨Z1553,(R u121 Z2978 121),Z1553,Z1553⟩⟩,⟨⟨Z404,(R u120 Z2047 120),Z3875,Z404⟩,⟨(R u21 (R u1 Z842 1) 21),Z2373,Z4032,(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1314 u28 28),(R u120 Z2793 120),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u127 (R u121 Z3037 121) 127),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z501,Z2142,Z3931,Z501⟩,⟨Z956,(R u127 (R u111 Z2427 111) 127),Z4068,Z956⟩,⟨(R u92 Z1428 92),(R u120 Z2908 120),(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z1796,(R Z3205 u128 128),Z1796,Z1796⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1889 101),Z3509,(R u65 Z65 65)⟩,⟨Z621,(R u44 Z2234 44),Z3983,Z621⟩,⟨(R u85 Z1107 85),Z2641,Z4115,(R u85 Z1107 85)⟩,⟨Z1527,(R u121 Z2944 121),Z1527,Z1527⟩⟩,⟨⟨Z177,(R u101 Z1938 101),Z3616,Z177⟩,⟨Z810,Z2356,Z4006,Z810⟩,⟨(R u120 Z1226 120),(R u114 Z2688 114),Z4157,(R u120 Z1226 120)⟩,⟨(R u127 Z1586 127),(R u121 Z2982 121),(R u127 Z1586 127),(R u127 Z1586 127)⟩⟩,⟨⟨Z459,(R u120 Z2053 120),Z3908,Z459⟩,⟨(R u85 (R u65 Z868 65) 85),Z2377,Z4039,(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1362 u28 28),(R u114 Z2797 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z1735 u50 50),Z3052,(R Z1735 u50 50),(R Z1735 u50 50)⟩⟩,⟨⟨Z506,(R Z2167 u108 108),Z3938,Z506⟩,⟨Z986,(R u111 Z2465 111),Z4076,Z986⟩,⟨(R u92 Z1433 92),(R u57 Z2918 57),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z1800,(R Z3210 u128 128),Z1800,Z1800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1817,(R u64 Z3280 64),(R u65 Z19 65)⟩,⟨Z531,(R Z2220 u108 108),Z3951,Z531⟩,⟨(R u92 Z1029 92),(R u114 Z2586 114),Z4086,(R u92 Z1029 92)⟩,⟨(R u92 Z1438 92),(R u121 Z2931 121),(R u92 Z1438 92),(R u92 Z1438 92)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1895 101),Z3563,(R u65 Z71 65)⟩,⟨Z723,(R u44 Z2239 44),Z3990,Z723⟩,⟨(R u85 Z1159 85),Z2657,Z4124,(R u85 Z1159 85)⟩,⟨Z1539,(R u57 Z2953 57),Z1539,Z1539⟩⟩,⟨⟨Z187,(R u111 (R u101 Z1986 101) 111),Z3784,Z187⟩,⟨Z817,Z2366,Z4014,Z817⟩,⟨Z1282,(R u101 (R u85 Z2736 85) 101),Z1282,Z1282⟩,⟨Z1606,(R u57 Z3014 57),Z1606,Z1606⟩⟩,⟨⟨Z489,(R u57 Z2067 57),Z3922,Z489⟩,⟨(R u114 Z922 114),(R u111 Z2413 111),Z4053,(R u114 Z922 114)⟩,⟨Z1393,(R u127 (R u120 Z2840 120) 127),Z1393,Z1393⟩,⟨Z1753,(R u121 Z3137 121),Z1753,Z1753⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1865 u108 108),Z3322,(R u65 Z26 65)⟩,⟨Z558,(R u44 Z2227 44),Z3969,Z558⟩,⟨(R u85 Z1066 85),(R u114 Z2591 114),Z4103,(R u85 Z1066 85)⟩,⟨(R u92 Z1446 92),(R u121 Z2936 121),(R u92 Z1446 92),(R u92 Z1446 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R Z1904 u69 69) 101),Z3569,(R u65 Z130 65)⟩,⟨Z777,(R u44 Z2243 44),Z3995,Z777⟩,⟨Z1199,(R u120 Z2678 120),Z4131,Z1199⟩,⟨Z1545,(R u121 Z2975 121),Z1545,Z1545⟩⟩,⟨⟨(R Z294 u69 69),(R u111 (R u101 Z1999 101) 111),Z3835,(R Z294 u69 69)⟩,⟨Z823,Z2370,Z4024,Z823⟩,⟨(R Z1311 u28 28),(R u120 (R u114 Z2790 114) 120),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u92 Z1643 92),(R u121 Z3028 121),(R u92 Z1643 92),(R u92 Z1643 92)⟩⟩,⟨⟨Z497,(R u121 Z2106 121),Z3928,Z497⟩,⟨Z936,(R u127 (R u111 Z2418 111) 127),Z4062,Z936⟩,⟨(R u92 Z1425 92),(R u120 Z2892 120),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u114 Z1758 114),Z3158,(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1869 u108 108),Z3452,(R (R u65 Z34 65) u69 69)⟩,⟨(R u92 Z605 92),(R u44 Z2231 44),Z3978,(R u92 Z605 92)⟩,⟨(R u21 Z1079 21),Z2616,Z4111,(R u21 Z1079 21)⟩,⟨Z1513,(R u121 Z2941 121),Z1513,Z1513⟩⟩,⟨⟨Z161,(R u101 Z1934 101),Z3577,Z161⟩,⟨Z787,Z2341,Z3999,Z787⟩,⟨(R u120 Z1221 120),(R u120 (R u114 Z2685 114) 120),Z4139,(R u120 Z1221 120)⟩,⟨Z1558,(R u121 Z2979 121),Z1558,Z1558⟩⟩,⟨⟨Z405,Z2048,Z3881,Z405⟩,⟨(R u21 (R u1 Z847 1) 21),Z2374,Z4035,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u92 Z1325 92),(R u120 Z2794 120),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u127 (R u121 Z3038 121) 127),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z503,(R Z2164 u108 108),Z3933,Z503⟩,⟨Z969,(R u127 (R u111 Z2428 111) 127),Z4069,Z969⟩,⟨(R u92 Z1429 92),(R (R u120 Z2909 120) u128 128),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z1797,(R Z3206 u128 128),Z1797,Z1797⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 Z1890 101),Z3512,(R u65 Z67 65)⟩,⟨Z622,(R u44 Z2235 44),Z3984,Z622⟩,⟨(R u85 Z1108 85),Z2642,Z4117,(R u85 Z1108 85)⟩,⟨Z1530,(R u121 Z2945 121),Z1530,Z1530⟩⟩,⟨⟨Z178,(R u101 Z1940 101),Z3617,Z178⟩,⟨Z813,Z2358,Z4008,Z813⟩,⟨(R u120 Z1228 120),(R u114 Z2689 114),Z4159,(R u120 Z1228 120)⟩,⟨(R u127 Z1588 127),Z2999,(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩,⟨⟨Z471,(R u120 Z2054 120),Z3909,Z471⟩,⟨(R u85 (R u65 Z873 65) 85),Z2379,Z4040,(R u85 (R u65 Z873 65) 85)⟩,⟨(R Z1363 u28 28),Z2806,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z1749,(R u64 (R u44 Z3058 44) 64),Z1749,Z1749⟩⟩,⟨⟨Z509,Z2168,Z3941,Z509⟩,⟨Z989,(R (R Z2487 u108 108) u128 128),Z4077,Z989⟩,⟨(R u92 Z1434 92),(R u57 Z2922 57),(R u92 Z1434 92),(R u92 Z1434 92)⟩,⟨Z1808,(R u127 (R u111 Z3257 111) 127),Z1808,Z1808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1818,(R u64 Z3283 64),(R u65 Z22 65)⟩,⟨Z542,(R u44 Z2224 44),Z3952,Z542⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u114 Z2588 114),Z4097,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1439 92),(R u121 Z2932 121),(R u92 Z1439 92),(R u92 Z1439 92)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1896 101),Z3564,(R u65 Z116 65)⟩,⟨Z730,(R u44 Z2240 44),Z3992,Z730⟩,⟨(R u85 Z1166 85),Z2667,Z4126,(R u85 Z1166 85)⟩,⟨Z1541,(R u57 Z2956 57),Z1541,Z1541⟩⟩,⟨⟨Z188,(R u111 (R u101 Z1995 101) 111),Z3786,Z188⟩,⟨Z819,Z2367,Z4019,Z819⟩,⟨Z1288,(R u101 (R u85 Z2742 85) 101),Z1288,Z1288⟩,⟨(R Z1627 u28 28),(R u57 Z3015 57),(R Z1627 u28 28),(R Z1627 u28 28)⟩⟩,⟨⟨Z492,(R u121 Z2093 121),Z3923,Z492⟩,⟨(R u114 Z927 114),(R u127 (R u111 Z2414 111) 127),Z4054,(R u114 Z927 114)⟩,⟨(R u92 Z1421 92),(R u127 (R u120 Z2841 120) 127),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u114 Z1754 114),(R u121 Z3138 121),(R u114 Z1754 114),(R u114 Z1754 114)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1866 u108 108),Z3337,(R u65 Z27 65)⟩,⟨Z565,(R u44 Z2228 44),Z3970,Z565⟩,⟨(R u85 Z1068 85),(R u114 Z2592 114),Z4104,(R u85 Z1068 85)⟩,⟨(R u85 Z1475 85),(R u121 Z2937 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z139,(R u37 Z1912 37),Z3570,Z139⟩,⟨Z780,(R u111 (R u101 Z2304 101) 111),Z3996,Z780⟩,⟨(R Z1205 u56 56),(R u120 Z2679 120),Z4134,(R Z1205 u56 56)⟩,⟨Z1546,(R u121 Z2976 121),Z1546,Z1546⟩⟩,⟨⟨(R Z296 u69 69),(R u120 Z2043 120),Z3861,(R Z296 u69 69)⟩,⟨Z830,Z2371,Z4025,Z830⟩,⟨(R Z1312 u28 28),(R u120 (R u114 Z2791 114) 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u92 Z1649 92),(R u121 Z3029 121),(R u92 Z1649 92),(R u92 Z1649 92)⟩⟩,⟨⟨Z498,Z2112,Z3929,Z498⟩,⟨Z945,(R u127 (R u111 Z2420 111) 127),Z4066,Z945⟩,⟨(R u92 Z1426 92),(R (R u120 Z2906 120) u128 128),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z1760,(R u64 Z3162 64),Z1760,Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1870 u108 108),Z3456,(R u65 Z63 65)⟩,⟨(R Z613 u108 108),(R u44 Z2232 44),Z3981,(R Z613 u108 108)⟩,⟨(R u85 Z1103 85),Z2618,Z4112,(R u85 Z1103 85)⟩,⟨Z1516,(R u121 Z2942 121),Z1516,Z1516⟩⟩,⟨⟨Z172,(R u101 Z1936 101),Z3614,Z172⟩,⟨Z793,Z2342,Z4000,Z793⟩,⟨(R u120 Z1223 120),(R u120 (R u114 Z2686 114) 120),Z4151,(R u120 Z1223 120)⟩,⟨Z1559,(R u121 (R u114 Z2980 114) 121),Z1559,Z1559⟩⟩,⟨⟨(R u65 Z440 65),(R u120 Z2049 120),Z3897,(R u65 Z440 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2375,Z4037,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u92 Z1328 92),(R u120 Z2795 120),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u121 Z3039 121),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z504,(R Z2165 u108 108),Z3935,Z504⟩,⟨Z983,(R u111 Z2430 111),Z4070,Z983⟩,⟨(R u92 Z1430 92),(R (R u120 Z2910 120) u128 128),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z1798,(R Z3207 u128 128),Z1798,Z1798⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1891 101),Z3519,(R u65 Z68 65)⟩,⟨Z650,(R u44 Z2236 44),Z3985,Z650⟩,⟨(R u85 Z1109 85),Z2645,Z4119,(R u85 Z1109 85)⟩,⟨Z1533,(R u57 Z2949 57),Z1533,Z1533⟩⟩,⟨⟨Z182,Z1957,Z3632,Z182⟩,⟨Z814,Z2359,Z4011,Z814⟩,⟨Z1229,(R u120 Z2690 120),Z4165,Z1229⟩,⟨(R u127 Z1592 127),(R u57 Z3002 57),(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩,⟨⟨Z472,(R u120 Z2056 120),Z3915,Z472⟩,⟨(R u85 (R u65 Z875 65) 85),(R u111 Z2409 111),Z4041,(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1364 u28 28),(R u127 (R u120 Z2837 120) 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u114 Z1750 114),(R u64 (R u44 Z3069 44) 64),(R u114 Z1750 114),(R u114 Z1750 114)⟩⟩,⟨⟨Z512,(R Z2169 u108 108),Z3946,Z512⟩,⟨(R Z1011 u28 28),Z2488,Z4080,(R Z1011 u28 28)⟩,⟨(R u92 Z1435 92),(R u57 Z2927 57),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z1811,(R (R u127 Z3259 127) u128 128),Z1811,Z1811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1851,Z3318,(R u65 Z23 65)⟩,⟨Z547,(R u44 Z2225 44),Z3958,Z547⟩,⟨(R u85 Z1060 85),(R u114 Z2589 114),Z4098,(R u85 Z1060 85)⟩,⟨(R u92 Z1440 92),(R u121 Z2933 121),(R u92 Z1440 92),(R u92 Z1440 92)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1898 101),Z3566,(R u65 Z118 65)⟩,⟨Z736,(R u44 Z2241 44),Z3993,Z736⟩,⟨(R u85 Z1169 85),(R u120 (R u114 Z2674 114) 120),Z4128,(R u85 Z1169 85)⟩,⟨Z1542,(R u121 Z2973 121),Z1542,Z1542⟩⟩,⟨⟨Z258,(R u101 Z1996 101),Z3792,Z258⟩,⟨Z821,Z2368,Z4021,Z821⟩,⟨(R Z1309 u28 28),(R u101 (R u85 Z2745 85) 101),(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨(R u92 Z1633 92),(R u127 (R u121 Z3026 121) 127),(R u92 Z1633 92),(R u92 Z1633 92)⟩⟩,⟨⟨Z495,(R u121 Z2096 121),Z3925,Z495⟩,⟨(R u114 Z929 114),(R u127 (R u111 Z2416 111) 127),Z4055,(R u114 Z929 114)⟩,⟨(R u92 Z1423 92),(R u120 Z2842 120),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u114 Z1755 114),(R u127 (R u121 Z3143 121) 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1867,Z3339,(R u65 Z31 65)⟩,⟨(R Z586 u28 28),(R u44 Z2229 44),Z3971,(R Z586 u28 28)⟩,⟨(R u85 Z1073 85),(R u114 Z2593 114),Z4105,(R u85 Z1073 85)⟩,⟨Z1500,(R u121 Z2939 121),Z1500,Z1500⟩⟩,⟨⟨Z141,(R u101 Z1932 101),Z3572,Z141⟩,⟨Z781,(R u101 Z2310 101),Z3997,Z781⟩,⟨(R u120 Z1215 120),(R u120 Z2680 120),Z4136,(R u120 Z1215 120)⟩,⟨Z1547,(R u121 (R u114 Z2977 114) 121),Z1547,Z1547⟩⟩,⟨⟨(R Z350 u69 69),(R u120 Z2045 120),Z3868,(R Z350 u69 69)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2372,Z4031,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1313,(R u120 (R u114 Z2792 114) 120),Z1313,Z1313⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u127 (R u121 Z3036 121) 127),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z500,Z2117,Z3930,Z500⟩,⟨Z954,(R u127 (R u111 Z2425 111) 127),Z4067,Z954⟩,⟨(R u92 Z1427 92),(R (R u120 Z2907 120) u128 128),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z1765,Z3204,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 (R Z1888 u5 5) 37),Z3508,(R u65 Z64 65)⟩,⟨Z619,(R u44 Z2233 44),Z3982,Z619⟩,⟨(R u85 Z1104 85),Z2619,Z4114,(R u85 Z1104 85)⟩,⟨Z1519,(R u121 Z2943 121),Z1519,Z1519⟩⟩,⟨⟨Z176,(R u101 Z1937 101),Z3615,Z176⟩,⟨Z797,Z2345,Z4003,Z797⟩,⟨(R u120 Z1224 120),(R u114 Z2687 114),Z4156,(R u120 Z1224 120)⟩,⟨(R u127 Z1583 127),(R u121 (R u114 Z2981 114) 121),(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨Z455,(R u120 Z2051 120),Z3898,Z455⟩,⟨(R u85 (R u65 Z862 65) 85),Z2376,Z4038,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1339,(R u114 Z2796 114),Z1339,Z1339⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z3041 121),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z505,(R Z2166 u108 108),Z3937,Z505⟩,⟨Z985,Z2435,Z4074,Z985⟩,⟨(R u92 Z1432 92),(R (R u120 Z2911 120) u128 128),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z1799,(R Z3208 u128 128),Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1892 101),Z3521,(R u65 Z69 65)⟩,⟨Z694,(R u44 Z2237 44),Z3987,Z694⟩,⟨(R u85 Z1111 85),Z2647,Z4121,(R u85 Z1111 85)⟩,⟨Z1536,(R u57 Z2950 57),Z1536,Z1536⟩⟩,⟨⟨Z183,Z1958,Z3661,Z183⟩,⟨Z815,Z2361,Z4012,Z815⟩,⟨(R u57 Z1239 57),(R u120 Z2692 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u127 Z1597 127),(R u57 Z3003 57),(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩,⟨⟨Z478,(R u120 Z2057 120),Z3920,Z478⟩,⟨Z883,(R u127 (R u111 Z2411 111) 127),Z4047,Z883⟩,⟨(R Z1365 u28 28),(R u120 Z2838 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z1751,(R (R Z3099 u108 108) u128 128),Z1751,Z1751⟩⟩,⟨⟨Z518,Z2170,Z3949,Z518⟩,⟨(R Z1013 u28 28),(R u121 (R u114 Z2516 114) 121),Z4082,(R Z1013 u28 28)⟩,⟨(R u92 Z1436 92),(R u57 Z2929 57),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z1813,(R u64 Z3276 64),Z1813,Z1813⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2612836 ok2612836)
