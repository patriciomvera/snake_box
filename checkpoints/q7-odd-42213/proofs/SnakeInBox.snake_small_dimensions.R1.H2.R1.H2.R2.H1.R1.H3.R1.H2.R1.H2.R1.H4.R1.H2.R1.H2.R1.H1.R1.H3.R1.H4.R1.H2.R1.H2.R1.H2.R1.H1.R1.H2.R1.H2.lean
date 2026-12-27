import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2665295 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 136903762043033) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 118209782161559) (lf 16980484301) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879686309) (lf 138548666662936) (lf 11879686309) (lf 11879686309)) (node (lf 1630403) (lf 14362935368) (lf 1630403) (lf 1630403))) (node (node (lf 7231862348606289805445) (lf 123709890977949) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 118757524668552) (lf 2072757) (lf 118757524668552) (lf 118757524668552)) (node (lf 11879686313) (lf 1753123) (lf 11879686313) (lf 11879686313)) (node (lf 8560262142083443769540) (lf 16913186940) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 110511187370119) (lf 123710025212113) (lf 110511187370119) (lf 110511187370119)) (node (lf 53328528793625) (lf 3391797) (lf 53328528793625) (lf 53328528793625)) (node (lf 31339638497305) (lf 138549740404776) (lf 31339638497305) (lf 31339638497305)) (lf 16040714383)) (node (node (lf 10403111059) (lf 15638257893) (lf 10403111059) (lf 10403111059)) (node (lf 100616656707719) (lf 3416479) (lf 100616656707719) (lf 100616656707719)) (node (lf 9298010295745849426076) (lf 1753270) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1531274456545656852))) (node (node (node (lf 1597573) (lf 123709622395033) (lf 1597573) (lf 1597573)) (node (lf 118209782210711) (lf 1076488969238724782) (lf 118209782210711) (lf 118209782210711)) (node (lf 15906349229) (lf 138548935098396) (lf 15906349229) (lf 15906349229)) (node (lf 7822338331541218279556) (lf 138551887888456) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 13355786375) (lf 139103322218701) (lf 13355786375) (lf 13355786375)) (node (lf 120409073868947) (lf 1711436585126035516) (lf 120409073868947) (lf 120409073868947)) (node (lf 11879653521) (lf 1884195) (lf 11879653521) (lf 11879653521)) (node (lf 1794255) (lf 16644833376) (lf 1794255) (lf 1794255))) (node (node (lf 7379454317793767399556) (lf 123709958062288) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 53328528744465) (lf 3457353) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819325083) (lf 109963242962996) (lf 12819325083) (lf 12819325083)) (lf 15101206735)) (node (node (lf 46732801187861) (lf 136904835915945) (lf 46732801187861) (lf 46732801187861)) (node (lf 1384489) (lf 138548129792016) (lf 1384489) (lf 1384489)) (node (lf 106115691372703) (lf 2031798) (lf 106115691372703) (lf 106115691372703)) (lf 999917878962077846))) (node (node (node (lf 1335443) (lf 14832853147) (lf 1335443) (lf 1335443)) (node (lf 1253401) (lf 130857454665904) (lf 1253401) (lf 1253401)) (node (lf 11745419407) (lf 11274616867) (lf 11745419407) (lf 11745419407)) (node (lf 118210990497927) (lf 15772319828) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 13355901063) (lf 139103053652125) (lf 13355901063) (lf 13355901063)) (node (lf 85837127663781805736230924) (lf 794689) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1387139475112755220) (lf 2031779) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 15906513101) (lf 138553766936676) (lf 15906513101) (lf 15906513101))) (node (node (lf 112711552868493) (lf 1603340847750348836) (lf 112711552868493) (lf 112711552868493)) (node (lf 1368227) (lf 3490133) (lf 1368227) (lf 1368227)) (node (lf 106115557187741) (lf 125356405981236) (lf 106115557187741) (lf 106115557187741)) (lf 15101206733)) (node (node (lf 7822230220957683957892) (lf 15638241449) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1044928033423917192) (lf 98966247473176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 864796144299262110) (lf 123158187999296) (lf 864796144299262110) (lf 864796144299262110)) (lf 123709622509781))) (node (node (node (lf 11074084997) (lf 53332555767837) (lf 11074084997) (lf 11074084997)) (node (lf 84122774184073) (lf 2040021) (lf 84122774184073) (lf 84122774184073)) (node (lf 11879702697) (lf 1597603) (lf 11879702697) (lf 11879702697)) (node (lf 8486430125394151096454) (lf 15302574180) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 40133852274697) (lf 123710025162911) (lf 40133852274697) (lf 40133852274697)) (node (lf 18144022470681) (lf 3408153) (lf 18144022470681) (lf 18144022470681)) (node (lf 12282282134) (lf 14362673192) (lf 12282282134) (lf 12282282134)) (node (lf 14966989007) (lf 2031723) (lf 14966989007) (lf 14966989007))) (node (node (lf 927837190414786694) (lf 130857454854342) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8412526040113757855906) (lf 3391845) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557073053) (lf 12886392896) (lf 106115557073053) (lf 106115557073053)) (lf 15101206673)) (node (node (lf 17044108140551) (lf 1958123) (lf 17044108140551) (lf 17044108140551)) (node (lf 1532077) (lf 14362542104) (lf 1532077) (lf 1532077)) (node (lf 106115624304816) (lf 14228676692) (lf 106115624304816) (lf 106115624304816)) (lf 136904298930391)))) (node (node (node (node (lf 1106053) (lf 123709622493385) (lf 1106053) (lf 1106053)) (node (lf 100615985488019) (lf 16980484269) (lf 100615985488019) (lf 100615985488019)) (node (lf 12684992677) (lf 98966515908636) (lf 12684992677) (lf 12684992677)) (node (lf 55531042054213) (lf 123158724870216) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 9597689991) (lf 139103053766869) (lf 9597689991) (lf 9597689991)) (node (lf 50029859676187) (lf 16712016089) (lf 50029859676187) (lf 50029859676187)) (node (lf 106114751766673) (lf 1753251) (lf 106114751766673) (lf 106114751766673)) (node (lf 8560262142083443769480) (lf 125359358771296) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 92919001325701) (lf 1013431976714764496) (lf 92919001325701) (lf 92919001325701)) (node (lf 18143888220177) (lf 3473717) (lf 18143888220177) (lf 18143888220177)) (node (lf 35737953443865) (lf 12215287860) (lf 35737953443865) (lf 35737953443865)) (lf 44535523123217)) (node (node (lf 29139004497941) (lf 16712016103) (lf 29139004497941) (lf 29139004497941)) (node (lf 127005875314855) (lf 3506557) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691405495) (lf 15033876576) (lf 106115691405495) (lf 106115691405495)) (lf 122610110881943))) (node (node (node (lf 1204359) (lf 136904298930329) (lf 1204359) (lf 1204359)) (node (lf 118209782145159) (lf 130857723298000) (lf 118209782145159) (lf 118209782145159)) (node (lf 8707709976289488437388) (lf 98966650126366) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8412670172895966150788) (lf 14363033684) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 11208351879) (lf 123709890863261) (lf 11208351879) (lf 11208351879)) (node (lf 837756402579759250) (lf 139104060407996) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953460881) (lf 1884323) (lf 12953460881) (lf 12953460881)) (node (lf 1794243) (lf 138553498501216) (lf 1794243) (lf 1794243))) (node (node (lf 15944059559941) (lf 123709823844560) (lf 15944059559941) (lf 15944059559941)) (node (lf 303139) (lf 3244363) (lf 303139) (lf 303139)) (node (lf 35738221977629) (lf 116560312827956) (lf 35738221977629) (lf 35738221977629)) (lf 123709085573265)) (node (node (lf 99516071190675) (lf 128108608430249) (lf 99516071190675) (lf 99516071190675)) (node (lf 89464347826474012186542088) (lf 85772107743256) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691307167) (lf 16912924796) (lf 106115691307167) (lf 106115691307167)) (lf 122060287959190))) (node (node (node (lf 1597587) (lf 122060556427418) (lf 1597587) (lf 1597587)) (node (lf 10330320810210796666888) (lf 129757943038128) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16040583343) (lf 12080021539) (lf 16040583343) (lf 16040583343)) (node (lf 127007083520135) (lf 16644735060) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 13356032135) (lf 6510338079) (lf 13356032135) (lf 13356032135)) (node (lf 1302559) (lf 3227907) (lf 1302559) (lf 1302559)) (node (lf 1387141674136010772) (lf 16912449571) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 14832738501) (lf 1925350) (lf 14832738501) (lf 14832738501))) (node (node (lf 918828892453732493) (lf 1062977070777794724) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 55528894308389) (lf 3539285) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472891) (lf 15436513332) (lf 139101174472891) (lf 139101174472891)) (lf 123709085556881)) (node (node (lf 7822230220957885309060) (lf 16712016073) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1044931881915957384) (lf 12215058456) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1581121) (lf 125357211287616) (lf 1581121) (lf 1581121)) (lf 136903762043093))) (node (node (node (lf 13221568645) (lf 68725718556701) (lf 13221568645) (lf 13221568645)) (node (lf 84122707067016) (lf 2039989) (lf 84122707067016) (lf 84122707067016)) (node (lf 106114751783057) (lf 13422362659) (lf 106114751783057) (lf 106114751783057)) (node (lf 1646665) (lf 1884374) (lf 1646665) (lf 1646665))) (node (node (lf 40134926082057) (lf 123710025097375) (lf 40134926082057) (lf 40134926082057)) (node (lf 53328528793629) (lf 3522841) (lf 53328528793629) (lf 53328528793629)) (node (lf 104465886920854) (lf 123156577386536) (lf 104465886920854) (lf 104465886920854)) (node (lf 14966972615) (lf 2031851) (lf 14966972615) (lf 14966972615))) (node (node (lf 927837191354310790) (lf 130857454854310) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8412526040113556504708) (lf 3457381) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139101174472877) (lf 1597622) (lf 139101174472877) (lf 139101174472877)) (lf 1744981)) (node (node (lf 118207768879251) (lf 16980484325) (lf 118207768879251) (lf 118207768879251)) (node (lf 1532079) (lf 123155503644696) (lf 1532079) (lf 1532079)) (node (lf 12953567408) (lf 1884355) (lf 12953567408) (lf 12953567408)) (lf 123709622509721)))) (node (node (node (node (lf 1204357) (lf 136903762026649) (lf 1204357) (lf 1204357)) (node (lf 118209782145171) (lf 9298226494919463764140) (lf 118209782145171) (lf 118209782145171)) (node (lf 15906218149) (lf 12215091228) (lf 15906218149) (lf 15906218149)) (node (lf 125907840344261) (lf 15436677192) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 10134560903) (lf 123709890928845) (lf 10134560903) (lf 10134560903)) (node (lf 120409073885339) (lf 16712007896) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953460909) (lf 15033172003) (lf 12953460909) (lf 12953460909)) (node (lf 12175328519692063703106) (lf 15436873824) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 7379454313395251101828) (lf 123709958095064) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 53328528777241) (lf 3522869) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819341499) (lf 105565196386356) (lf 12819341499) (lf 12819341499)) (lf 53331750363153)) (node (node (lf 46731190542357) (lf 15638257865) (lf 46731190542357) (lf 46731190542357)) (node (lf 127005875364007) (lf 98965710602256) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691405471) (lf 15302312036) (lf 106115691405471) (lf 106115691405471)) (lf 119311441649815))) (node (node (node (lf 1335431) (lf 136903761928345) (lf 1335431) (lf 1335431)) (node (lf 7895918115861830975622) (lf 130857723297968) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702695) (lf 16644292638) (lf 11879702695) (lf 11879702695)) (node (lf 118211393167559) (lf 123159530176596) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 13355835527) (lf 139103322218653) (lf 13355835527) (lf 13355835527)) (node (lf 1286173) (lf 1024097) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 1925283) (lf 1482805) (lf 1482805)) (node (lf 1053962173398220994) (lf 15436906596) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 42333143965709) (lf 59930430971941) (lf 42333143965709) (lf 42333143965709)) (node (lf 319523) (lf 3391829) (lf 319523) (lf 319523)) (node (lf 68723570810909) (lf 14362771508) (lf 68723570810909) (lf 68723570810909)) (lf 123709085556937)) (node (node (lf 99516071190661) (lf 16712016101) (lf 99516071190661) (lf 99516071190661)) (node (lf 792726454291169416) (lf 10200834072) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 105015911309471) (lf 109964048269376) (lf 105015911309471) (lf 105015911309471)) (lf 118761685827734))) (node (node (node (lf 873787397950718084) (lf 1810525) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10330428896601853558792) (lf 2072825) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040452239) (lf 12080930868) (lf 16040452239) (lf 16040452239)) (node (lf 127008023109831) (lf 138552693194836) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1122313) (lf 123710025195735) (lf 1122313) (lf 1122313)) (node (lf 999903581552459926) (lf 3252619) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12752183462) (lf 98967321215016) (lf 12752183462) (lf 12752183462)) (node (lf 13758931085) (lf 2031846) (lf 13758931085) (lf 13758931085))) (node (node (lf 96217938927759) (lf 128108608413863) (lf 96217938927759) (lf 96217938927759)) (node (lf 95119098552453) (lf 3408225) (lf 95119098552453) (lf 95119098552453)) (node (lf 139100906021021) (lf 16644472884) (lf 139100906021021) (lf 139100906021021)) (lf 14027432081)) (node (node (lf 1237015) (lf 16712016041) (lf 1237015) (lf 1237015)) (node (lf 1044931881915941000) (lf 105563317338136) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 106115624304816) (lf 16644571200) (lf 106115624304816) (lf 106115624304816)) (lf 119311441764505))) (node (node (node (lf 13221601413) (lf 123709890978005) (lf 13221601413) (lf 13221601413)) (node (lf 118757524684948) (lf 2072805) (lf 118757524684948) (lf 118757524684948)) (node (lf 12953460911) (lf 14227767331) (lf 12953460911) (lf 12953460911)) (node (lf 12101532530700077006856) (lf 1925334) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 84122371432583) (lf 1843297) (lf 84122371432583) (lf 84122371432583)) (node (lf 18144022437905) (lf 3522845) (lf 18144022437905) (lf 18144022437905)) (node (lf 35737953542185) (lf 15436415016) (lf 35737953542185) (lf 35737953542185)) (node (lf 16040714439) (lf 16913358972) (lf 16040714439) (lf 16040714439))) (node (node (lf 936845489248256140) (lf 127558852591782) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1368103) (lf 3539301) (lf 1368103) (lf 1368103)) (node (lf 139101174472861) (lf 13423263816) (lf 139101174472861) (lf 139101174472861)) (lf 186923151433748)) (node (node (lf 100615582834823) (lf 15906676941) (lf 100615582834823) (lf 100615582834823)) (node (lf 1532067) (lf 15436283928) (lf 1532067) (lf 1532067)) (node (lf 12953551024) (lf 2031683) (lf 12953551024) (lf 12953551024)) (lf 136903762043081)))) (node (node (node (node (lf 1335429) (lf 136904298930377) (lf 1335429) (lf 1335429)) (node (lf 100615985488007) (lf 16040911055) (lf 100615985488007) (lf 100615985488007)) (node (lf 12684992653) (lf 16644276252) (lf 12684992653) (lf 12684992653)) (node (lf 8412670172896167502018) (lf 16644636744) (lf 8412670172896167502018) (lf 8412670172896167502018))) (node (node (lf 11208302727) (lf 139103322218709) (lf 11208302727) (lf 11208302727)) (node (lf 120409073901723) (lf 8389500989) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953460905) (lf 15301640227) (lf 12953460905) (lf 12953460905)) (node (lf 1794253) (lf 15772418144) (lf 1794253) (lf 1794253))) (node (node (lf 7379454317793767399558) (lf 123709958095056) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35736342700049) (lf 3547567) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685107355) (lf 13087703092) (lf 12685107355) (lf 12685107355)) (lf 14027448521)) (node (node (lf 46732801155093) (lf 15638257833) (lf 46732801155093) (lf 46732801155093)) (node (lf 8486285992611741450374) (lf 16644177936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691372719) (lf 1884342) (lf 106115691372719) (lf 106115691372719)) (lf 122060287959238))) (node (node (node (lf 1597575) (lf 14967087323) (lf 1597575) (lf 1597575)) (node (lf 7896026202252887867526) (lf 130857723101360) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819226791) (lf 138549069316126) (lf 12819226791) (lf 12819226791)) (node (lf 127008023060679) (lf 15436775508) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 11208417415) (lf 139103053717709) (lf 11208417415) (lf 11208417415)) (node (lf 85837127663781805736280084) (lf 1024065) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1387141674337476628) (lf 2031651) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14027432133) (lf 16644866148) (lf 14027432133) (lf 14027432133))) (node (node (lf 112710479126669) (lf 1603338648727093284) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351843) (lf 3473749) (lf 1351843) (lf 1351843)) (node (lf 106115557187765) (lf 123157382692916) (lf 106115557187765) (lf 106115557187765)) (lf 14027432137)) (node (node (lf 7822230220957885309074) (lf 15638241481) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1044931881915957412) (lf 10939990040) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 105015642808479) (lf 116561118134336) (lf 105015642808479) (lf 105015642808479)) (lf 122060220711062))) (node (node (node (lf 10000343173) (lf 68725987057749) (lf 10000343173) (lf 10000343173)) (node (lf 10330428900450345582600) (lf 2040037) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106114751783081) (lf 1491107) (lf 106114751783081) (lf 106114751783081)) (node (lf 7896134315035445444742) (lf 15034138720) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 22541666230281) (lf 123710025162959) (lf 22541666230281) (lf 22541666230281)) (node (lf 999903581552427150) (lf 3547567) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12752183446) (lf 12215189544) (lf 12752183446) (lf 12752183446)) (node (lf 15906611405) (lf 16913318012) (lf 15906611405) (lf 15906611405))) (node (node (lf 113810124972175) (lf 131407143297191) (lf 113810124972175) (lf 113810124972175)) (node (lf 125905692598437) (lf 3514795) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557138605) (lf 138550545711156) (lf 106115557138605) (lf 106115557138605)) (lf 15101206729)) (node (node (lf 17044108140563) (lf 15638012073) (lf 17044108140563) (lf 17044108140563)) (node (lf 1433773) (lf 116558433779736) (lf 1433773) (lf 1433773)) (node (lf 12953567420) (lf 138551351017536) (lf 12953567420) (lf 12953567420)) (lf 123709622509769))) (node (node (node (lf 11074183301) (lf 139103322218715) (lf 11074183301) (lf 11074183301)) (node (lf 118757524684936) (lf 2072789) (lf 118757524684936) (lf 118757524684936)) (node (lf 106114751766697) (lf 14228414548) (lf 106114751766697) (lf 106114751766697)) (node (lf 119310502125705) (lf 2031830) (lf 119310502125705) (lf 119310502125705))) (node (node (lf 92919001325703) (lf 12986944728738600452128) (lf 92919001325703) (lf 92919001325703)) (node (lf 35736342749209) (lf 3408169) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953542169) (lf 16644374568) (lf 35737953542169) (lf 35737953542169)) (node (lf 13893165199) (lf 16913465468) (lf 13893165199) (lf 13893165199))) (node (node (lf 936845489248239752) (lf 57731139051561) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 127005338443943) (lf 3482023) (lf 127005338443943) (lf 127005338443943)) (node (lf 7084401006900703232156) (lf 14228570196) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 186922681532436)) (node (node (lf 118207768879239) (lf 15906676909) (lf 118207768879239) (lf 118207768879239)) (node (lf 1053944579064430754) (lf 16644243480) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 1614019) (lf 2031811) (lf 1614019) (lf 1614019)) (lf 119311441666201)))))
set_option maxRecDepth 65536 in
private def p2665295 : Prog := (q (q (q (q (q (q (q (q (w 0xf0614d82a1077d 0x5960b2816b01fd 0x9720b5c2e10599 0x63c0f642cd81c6) (w 0xf1613982a48787 0x5f208fc11f01fd 0xa541ab43c7824e 0x9ec15543578536)) (q (w 0xf2e14f83928793 0xa541aa43cd852a 0x38409c43cf8542 0xf4615683be81c3) (w 0x521e9c2e10581 0xaaa1eac33106fe 0x8c611883d78502 0xf660ff820d073d))) (q (q (w 0xf641c382010701 0xb4616b82d087b3 0x9dc06780d101e1 0xf6e114824285af) (w 0x5ea1eec0e30271 0x4e418b43df824e 0x5740be43e181a2 0x86403481dc87c7)) (q (w 0xa54156830087cb 0x34c12f824e87cf 0xfae0b1817687d3 0x59215dc2b70575) (w 0xfb60be817b02b2 0x21f7c0650605 0xa12000c2b50566 0x6c614682910362)))) (q (q (q (w 0xa161a4818306a1 0xb1206fc0df01fd 0xb2c0d24291856e 0x53e0a780fe834b) (w 0xae201ac035012d 0xb0409842b385c2 0xade16f82c8856b 0xae2160c06707dd)) (q (w 0xacc15a42c582d6 0x19c159c0d3012e 0xec14b83570762 0xba409583ec856b) (w 0x3040648309061e 0x3061de80d1018a 0xa340d8810902f9 0x30415a8341024e))) (q (q (w 0x9541de8389052e 0xac41bb818f04ae 0xdac07183408183 0xa5406083570282) (w 0x3061d083e7055a 0x302062c2c503b9 0xd02060c295055a 0xab41ca41b1855a)) (q (w 0x30614a80c104af 0x30215ac12300b9 0x83415240c18532 0xb2e14a83a08593) (w 0xb2c174c2010549 0x162060c0c104aa 0x55c0a740598222 0x30615680c0829f))))) (q (q (q (q (w 0xd0a088c11100b5 0xf120abc1410536 0x4940be4207840e 0x58c0b382cb81fe) (w 0x3dc07c81708613 0x14001808c82e3 0xc3e086817a811b 0x7b21a1c23503cd)) (q (w 0xb641274351810a 0xb2a16cc2bf05c2 0xc3c0a742e1829e 0xdd41dd80d102ee) (w 0x5440ac80fe877b 0x434087817a82a3 0x5660b182ca821b 0xd12062c0c50125))) (q (q (w 0x55c1b442cb8536 0xc4019813882af 0x58c0b382e0868b 0xa6c19883bb026a) (w 0xa6c1da42e182ae 0x53c0ac83bc87cf 0xf9c07283310776 0x55e17081570536)) (q (w 0xa920acc14106a6 0xef60fc82e184c6 0x7e415243e7869a 0xd541f3815887db) (w 0xdd20abc14102ae 0x55e0a081570596 0x27a0acc10f01cd 0xd140ac42cb804e)))) (q (q (q (w 0x2040f68139026e 0xf9e10582a482b3 0xfbe034814d0265 0x5ec0be816702a1) (w 0x3fc0a883ea87e3 0x5461f88125023a 0x73611481cd0495 0x922051c0a3015d)) (q (w 0x2041f040af8472 0x9220acc15907c3 0x9121f5c1c9046e 0xe6a1f8c2350442) (w 0x82c074836702b2 0xfd614a83b687e7 0xfde0ab83f305f9 0x4e2161c2c307dd))) (q (q (w 0xfbe04081ed04aa 0xb6a1fcc20b05c1 0x5c04e42db85be 0xfe41fb42df813e) (w 0x5f4091816487f7 0xc240bb416582ee 0xa940fc82f88613 0x55c1fb83fb04c6)) (q (w 0xfee0b180fe87ef 0xda20f4c23503d1 0x4d21fec17307ee 0xc22187c167061e) (w 0xeec0a7c30f029e 0xff61fe817307ee 0xf041fe82af06e9 0x9940d143fd8536)))))) (q (q (q (q (q (w 0xa6c19843ff83ae 0x3fa1fec3fd0803 0xc3e0ad8153061e 0x3fa201c0270029) (w 0x100a202c15b02a6 0xad2201c09f05be 0x63c022805103a6 0xd4407381ad0222)) (q (w 0x9c11a823701fe 0x5a40b181670806 0xb7c09b813903d6 0x9e0fd8081013e) (w 0x44607b80fb02c1 0xe7a0b0c29d075d 0xd5409e8375004e 0xff407483bb06fe))) (q (q (w 0x82c17083f2804f 0xd461f78158856b 0xd2a013c2b5004d 0xb841b3437f8532) (w 0x9e01383690416 0xd541b3c14105fd 0xbc40a1815687df 0xfda0a1c3fd004e)) (q (w 0x9c1f78143027a 0xad4177402787fa 0x9c18a81410662 0x64c1ff402787fa) (w 0xae0158058827b 0x66202cc2790511 0x6040cb41438302 0x61e0bf818682af)))) (q (q (q (w 0x6220c5c17f0315 0x344073418982fe 0x36e06780da81cf 0xaf2067c0cf01b1) (w 0x5fc00a40d9858e 0x6060c0801482ff 0x520c9c1ab0029 0xd6c00a419786f2)) (q (w 0x6ae1bd80148333 0x6b200ac3470029 0xc640d640138026 0x2600481ac8513) (w 0xa22007c00f0359 0xc7c0cb41ad865a 0x66618b8198832f 0x520d5c32b0355))) (q (q (w 0x34c0984015862a 0x106020813c8513 0x24007801307a9 0x40406d413d8776) (w 0x724121410181e2 0x46c09183fa8393 0x5ea15ac17d02ee 0x101408d82bd82ce)) (q (w 0x1940f042c7856a 0x25c16281e085df 0xc5e1e9812e858b 0x46e091811b01fd) (w 0x33606680cb01d5 0x4ea091c03b012d 0x22409d40e581ca 0x4ec01981ee8633))))) (q (q (q (q (w 0x1d406e813a8067 0xcae009818081bb 0xdd206ec0dd01d5 0x73c09e40eb8562) (w 0xb6406641c7838e 0x47407f40cd8196 0x64419542d9824a 0x6c0d04191831a)) (q (w 0x62c0d041a38346 0x1c400580448317 0xcae16f809d013e 0x272184c30f0611) (w 0x9f4149430f8102 0xcfc14a81b0865b 0xd1e04081ec8363 0x9604e80250141))) (q (q (w 0x30612c80c104b5 0xa4a177c18305dd 0xef419e435b83ae 0xcfc0d8833b0672) (w 0x7860c181e08363 0x90e0eb81f70485 0x4ba19ec1d9048d 0x574155412f80d2)) (q (w 0x62e0d1818a86f3 0xb721bdc1cb0491 0x6ec0f642dd8522 0xc40f541bb83d6) (w 0xa40f643bd83ce 0x8d410943ef813e 0xfce13a82a48427 0x13e0ea804f00bd)))) (q (q (q (w 0xd1a078c0e301e1 0x4c0cb40298052 0x65e1c8800f0012 0x84a08fc117023d) (w 0x5c07641d5843e 0x22c0704017803e 0x38614d832e803f 0x27a109c037012d)) (q (w 0xa6418e40298052 0xe460618096868f 0x6f612d81bd02ad 0x6e612281b90495) (w 0x80e0eb82030495 0xb6c09982a704a1 0x78416982cf0522 0xc6c10b818300ce))) (q (q (w 0xccc193832505da 0xa5c0fc820103fa 0xa641528295063a 0x38418980cb04ea) (w 0xec06640cb8642 0xc6c0c1825f0282 0x8040fe832705da 0xc4419082a5052e)) (q (w 0x32e07083130196 0xd1c06582630651 0x10e02180a08197 0xf0a065c0cb065d) (w 0x76405740cd80f6 0x3860e8824a815f 0x102066c1ff0199 0xc02440418412))))))) (q (q (q (q (q (q (w 0x140394047808e 0xb74127404980de 0xc038406f8262 0x1ac04e40738016) (w 0xab41c4406b80f6 0x74411582468263 0x8260c7834283c3 0x93e0e981cb0011)) (q (w 0xe7a000c0cb0001 0xbe2065c2ff03ea 0x32e06581f3040a 0x32c1c5820105ed) (w 0x3cc00c80ee83e7 0x7d60fd824a8033 0x4ba06fc0d101bd 0xa8c060412f8296))) (q (q (w 0x7e41ce40c184f2 0xeec17080c1074e 0x19c04a40c18766 0x9e01381b0840b) (w 0xc5a017c02f0595 0xb40a1425180ce 0x9e60b4817a805b 0xa3a151c22d06f1)) (q (w 0x75c0d0428f83b2 0x34407f42a784ca 0x4dc09c816302ce 0x5740bc42cb8182) (w 0x3fe06080fe85bb 0x5920a7c0c1029d 0x30420241658182 0x26060800885db)))) (q (q (q (w 0x46a15ac0c10569 0x304007411b8182 0x4e0608012801f 0xc2216cc0c105b1) (w 0x3040a842f78182 0x646060819082a3 0x47a163c0c1058d 0x304127411f8182)) (q (w 0x30606080de849f 0x66200ac0090029 0x6aa06fc0090026 0xc260048013001e) (w 0x4c00ac00f0029 0x5dc0b1811e8623 0x47c15e431382fa 0x47e189815305da))) (q (q (w 0xb04175806905e1 0x5bc0b680fe80d3 0x37e00780de82db 0x4d20b7c16301fd) (w 0x59c0b7413581c6 0x3cc13880da82cf 0x100418a40ed81da 0x9a40de825c82df)) (q (w 0xc1c03282fe837b 0xaf615783be80cb 0x4a160c1d90495 0x3ca175c2210456) (w 0x82c1f941018202 0x88417580148627 0x88607181bc802b 0xa920e7c1cf0525))))) (q (q (q (q (w 0xf9c17942eb84d2 0xb340cf80f285e7 0x8a409e40f381c6 0x59c0ba4315843e) (w 0xeb218bc28302eb 0x84a136c26304da 0x81c1a440c98192 0x97c0b04213869e)) (q (w 0x5e617681788637 0xe1a18ec2f706d1 0x57a190c26304ca 0x7dc1044145828a) (w 0x3ce13580f282bf 0x25e0638039012d 0xb72063c3d30511 0x46c02e42098256))) (q (q (w 0x8ec02b80b684d7 0x87c114819680af 0x88401882cc8477 0x41406d422184d2) (w 0x4f200cc0ef0032 0xb32077c223045e 0x35407841058302 0x21c041810502da)) (q (w 0x5f408782ec8107 0x9ec00c408782f6 0x6613380c1051a 0x3061738039070d) (w 0x34c12f818300dd 0x356143825880df 0x4161ca82ad0719 0xa1c0f2834502ad)))) (q (q (q (w 0x55e12d825d0272 0xe7a07ec0fd0155 0x87c122416d852a 0x3f600880fc83cb) (w 0x840c9808b0065 0x14c14e8187019e 0x69c05580f90292 0x39407f402181fa)) (q (w 0x56c155403382ce 0x50c01980538506 0x2c03080a903de 0x1240d480470042) (w 0x7ec0ea82c70542 0x87c0f281f703e2 0x5e2010c11f046a 0x4ea019c0550236))) (q (q (w 0x22405b80330056 0xae0d480a702d2 0xa8c05282d9062d 0x754015802102ba) (w 0x7940fc8331046a 0xc8c17b4021846a 0x6340f340218042 0xbdc14f831e8057)) (q (w 0xa54198811e8067 0x8dc0fb802a808f 0x12606382b88057 0xebc03380bd0565) (w 0xa5414e83cf061a 0x11c0138033006e 0x5ac0ee405582d2 0xafc06e809480c3)))))) (q (q (q (q (q (w 0x19c06980c70572 0x15414e83cf075e 0xdc02380270066 0xcc4163829505ce) (w 0xa54023833f052a 0x71c0fb824a8067 0xa741d7825f070e 0xc6c1c34037867e)) (q (w 0xcc01b83150056 0x11c010833f05fe 0xa9a010c16d052a 0x24184817f0322) (w 0xce0fb800f0026 0x8417b83e10645 0x1c402280a08043 0xdc1f58008806f))) (q (q (w 0x7ec195807f00f6 0xde10f822d0452 0x6e40fa81d1032d 0x11e0fd8245046a) (w 0x6e401081d101bd 0x7ec122823503ea 0x79a01bc03700ab 0x3c00981ad0302)) (q (w 0x7ec0e58241049e 0xc52045c21f0452 0xa540fd8249046e 0x76c0458036812b) (w 0x15602a809500aa 0x8ec11b837b006d 0xde02a81fb044e 0x15401b829f008d)))) (q (q (q (w 0x7a400940378542 0x1cc03880990286 0x7ec14f80ed0032 0x43407d80f70542) (w 0x45c0bd811307c6 0x7440fa4019806e 0x6402ac229008f 0x9403d81988033)) (q (w 0x7ec0108019013a 0x6400b80428033 0xdc0fd8117021a 0x6611a81e4802f) (w 0x1540d682ed078d 0x7ec01b8019002e 0x4f200bc1fb07d6 0x6400b81cd0056))) (q (q (w 0x7ca00bc1fb052a 0xa5412b40258122 0x9601282e0806f 0x39a021c0810715) (w 0x4dc09c810f005e 0xe32017c20b0626 0x94021802f006e 0xde13480f0804b)) (q (w 0xb22021c1f907e5 0x19c037405584e6 0x8d410e824480df 0x50401d820480e7) (w 0x22e11a83bc80f7 0x38204ac19501a9 0x5ac0ef4099844a 0x28611a81ea813b))))) (q (q (q (q (w 0x16a052c18f054d 0x38418840a7822a 0xba054c237046a 0xfe41a9402f87f2) (w 0x2f611583108157 0xfac0f080150489 0x2a60548244802b 0xc0c1ab821b06fd)) (q (w 0xc2c05782e4818f 0x2f2057c0b90186 0xfac00a80a9046a 0xec05782c4802b) (w 0xa1418180c700d2 0x541098335004e 0xbc411e804304e6 0xd2c14b81f90156))) (q (q (w 0xd340fc82a50532 0xa2c08e8058802b 0x16615683568077 0x7aa01dc03b0525) (w 0x1641aa40698112 0x16400a834e80b3 0x2240f7401586aa 0x2260e080a680b3)) (q (w 0x4e204ac2610129 0x4ac1474085810a 0x740da8188814f 0xc01f8100803b) (w 0x834100829b037a 0x1e4000400384d2 0x18c1c8400180ee 0xf740a181ec807f)))) (q (q (q (w 0x89409e401f803e 0x8b419e4077843a 0x2960fb80a480f3 0x1ba043c0d1010d) (w 0x1f4014406f8282 0xce0d680328053 0xca03ec0670139 0x29404a815f030a)) (q (w 0x25614c83948067 0x23404780830269 0x7e41754005800a 0x20e1a083b70742) (w 0xdaa046c22b0581 0x20c07483a106a2 0x62a047c20b054a 0xd5a04ec1a10366))) (q (q (w 0xc04041838900de 0xa5c04a83b1011e 0x3cc0ab4083840e 0x6fc016408f81c6) (w 0x9e1ef8026805b 0xe02039c1f100e5 0xa9413a82e102b2 0x15602a835d07b2)) (q (w 0xe8204ac29b0029 0x59c1b040a5855a 0x2a40ad80a48153 0xf140fe817b02fa) (w 0x2ae0b183608153 0x2ac0bb81530149 0xf140fe80a905b2 0x2961e281fd0646)))))))) (q (q (q (q (q (q (q (w 0x29605282950261 0xa9410381fd072d 0xe12054c0a504e6 0x7e41c040ab85c2) (w 0x29405483830156 0x9940c781a2814b 0x924107824a8153 0x2be0a780148157)) (q (w 0xd6205ec2350485 0x20c1d540c7855e 0x34614a836a819f 0xdcc1b7806f06d9) (w 0x37614a83aa81ab 0x1bc17d8201072d 0xb840528299071a 0x33e15780ce81cb))) (q (q (w 0x3941b882af01b9 0x33a06ec2970746 0x49c04740cf852a 0xcec067837105c2) (w 0x2541b1826301ba 0x35606a82f481bb 0xe641c0806f05f1 0xb0c16d83e881cb)) (q (w 0x31c04140d381a6 0x98c1f683608107 0x39419c40c781ba 0x81c0fc82210716) (w 0xa6c00a83f905c2 0x37414c8297018e 0x7e4072838a818f 0x81c14c802f05c2)))) (q (q (q (w 0x31c14b829b002a 0x7e41ee833901ba 0xbe06e80c705c2 0x66c14a80a50105) (w 0xd82041c0dd005e 0x5403783370086 0x20c1ae829706ca 0x37414c802f06be)) (q (w 0x37401782f30536 0x344017c2ad04c6 0xdc00280da8087 0x63c0cf812105ae) (w 0x23c0ab83dd0062 0x38c152800304ba 0x98c021829b052e 0xa5401783a08007))) (q (q (w 0x98c0fe82a4800b 0xba41804031800a 0xe54018838900de 0x1401783b10682) (w 0x5414b8299052a 0xe00182630536 0xfd2002c29506ed 0x8dc0e4402f8006)) (q (w 0xde0e883da8063 0x52021c12d00e1 0xf0400a406d80da 0x20e096811080e3) (w 0x51200ac06b0029 0xe401f406b825a 0xa4c0d782528073 0x48c1c3403f84fa))))) (q (q (q (q (w 0xa640158076811f 0xcc40a840778406 0x74c028826a818f 0x16c00f813d008a) (w 0x7ec050809f0376 0xb2c07c80f70662 0x21c1df401f8102 0x2cc00f83a9055a)) (q (w 0xb2c09283d5010a 0xf9200fc0810336 0x8cc11f82d502d6 0xf41738219038a) (w 0x2b405d80430136 0xc1a005c00b03b6 0x7ec1d4800b018e 0x2e040801f0052))) (q (q (w 0xea415682f7077d 0x20419882df03f6 0x2e1b4839f0016 0x7e1f583150495) (w 0xe7c014c0030735 0x10e1e883a8807b 0x50a022c067012d 0x6a40fc83430116)) (q (w 0x8a41eb40518006 0x21611a813c80b7 0x6c2043c0950751 0x2541b4408b81ea) (w 0x1b404381fb061e 0x2541ea406d807a 0x1b404381fb002a 0x1fc1f74015807a)))) (q (q (q (w 0xf400a808703f6 0x541568070802b 0x1b60b780ae802b 0xc14023c22b008d) (w 0x1441f580d301be 0x66c00a818306c6 0xfcc0ac81b100aa 0x9b401e82010006)) (q (w 0xab401e8201054a 0xd7a00ac00307ea 0x5614c8015004a 0xbfa012c1250215) (w 0x6c201ec30d017e 0x9d40d8405584ee 0x21e09081b080ff 0x6c204bc1270361))) (q (q (w 0x4a40d8409b84e2 0x28608c81b0813f 0xf52057c0d70361 0x9a059c1ab0006) (w 0x194051402782d2 0x2940024065860e 0xc00a82fc800b 0x21c05080fe8147)) (q (w 0x21611b8084810f 0xa4a050c1f90061 0x74413e80970136 0x17c011805c8177) (w 0x17e03f82a48047 0x2ca03fc055039d 0x26004800f0026 0xb402c400f8132)))))) (q (q (q (q (q (w 0xfac039800e8027 0x11c004400f83e2 0x22a016c3eb07e2 0x6e12981890036) (w 0x2ac12581b70011 0x2ca023c1f70056 0x1e0088007001a 0xcb2006c18300f9)) (q (w 0x7412940118136 0x7613f80af004a 0x33a012c0bd00a1 0xaf41e580518562) (w 0x74400f407380a2 0x7e00c8031027a 0x7dc1c3806f02c1 0x112045c2ff003e))) (q (q (w 0xebc1c3800d0572 0xb9c043801100fe 0xa040e8808d02aa 0x64018813d0462) (w 0xd2006c007027e 0x8e4042804f007a 0x1141738079013e 0x4617f8067027e)) (q (w 0x60c008807d0571 0x7dc1c3829d075e 0x3617f808b001a 0x1cc15883a9042a) (w 0x4602882bd00a2 0x440fd801f0579 0x14410a82b10752 0x4dc0b8806a8023)))) (q (q (q (w 0x7c02d81e306d2 0x5cc15e8239010a 0x640188008806b 0x4401a82bd006e) (w 0x85402882b10752 0x11419e82e68033 0xe4c1c382510572 0x52c00c81f103ee)) (q (w 0xd418382ff027e 0x14415883a90022 0x7ec00f4011842a 0xea400882150033) (w 0x14415e82b100a2 0xc10b83b68023 0xc60038150803f 0xa54082801f0749))) (q (q (w 0xda200fc0030532 0x14c0ae809702ea 0x1240644037800e 0xda40b3820905ce) (w 0xf241d7803706ce 0xbfc033821500a6 0xe4c10c830702ba 0x7c1ba83a9053e)) (q (w 0xea41e880070022 0x841b4401f803e 0x86c00783928043 0x841df8307006f) (w 0xf60088375003e 0xf4022c03106d1 0xda201ec01106ea 0x384004404982a2))))) (q (q (q (q (w 0xf40fc80a1004a 0xc1a00fc215003e 0xefc1e682190092 0x1c1d4801106ea) (w 0xefa012c3a9055a 0xdd400f8017006e 0xb2008c0250022 0x94008830703f6)) (q (w 0x4600f8015003e 0x3ac02180070639 0x1c0b240178752 0x16412a8318803f) (w 0xb611c8068804b 0xad201bc00701fd 0x1c0b3403d800e 0x1260078016800f))) (q (q (w 0x8c02e8089014d 0x5a400381070212 0x1e0ec803d02f6 0xe4c03082b90071) (w 0x18c1c380110092 0xb9c018830705fe 0xdd404b8369000e 0x40c00d4023802e)) (q (w 0x1d4165801d04fe 0x25c05d809b018a 0x67412681328037 0x13400081a50386) (w 0x2c403282a90096 0x36415b82e30126 0xb3c16882bb0522 0xebc177818305a6)))) (q (q (q (w 0xc3402483930036 0xee40088023004e 0x534031838706fa 0x30c0608021077e) (w 0xc1c04b800705ce 0x5c1ba83690062 0x11c1ad400185fe 0x40eb809700aa)) (q (w 0xfa000c01706ea 0xdc00480250206 0x20c0a382110026 0x91c02b80b5016e) (w 0x4ac11c8169003e 0x2e4173830d03b2 0x1ec047803900ea 0x4405680610572))) (q (q (w 0xd9c00b83750042 0x1bc1d7806706d2 0xbfc1c380490726 0x11418340018002) (w 0xea000c3750002 0xcc01581d7008e 0x4137801706ea 0xc8404e824a800f)) (q (w 0x1dc0cd83b5031e 0x400381d703ee 0x1e1578001802e 0x26000829d0579) (w 0xbbc1698291025d 0x4e17f8387027e 0xf34003c007077d 0xc1c00483af0026))))))) (q (q (q (q (w 0xe4a004c0010022 0x5c116829f001a 0x415e80090002 0xc5401a82428013) (w 0x400b80090056 0x8b40064007800e 0x1c03b83930002 0x415e80170012)) (q (w 0x10c07780528003 0xb2c04880cb0376 0xc32003c0010102 0x1c1c9800b04f2) (w 0xda404082cb024a 0x1e1ba83870002 0x7ec016800b0619 0x3c1c983690002))) (q (q (w 0x1e1c38375000e 0xfac18a40098562 0xaf400081fb0032 0x1e00483a9000e) (w 0x33402080a907a9 0x7fc00b81d7076a 0xba000c001000e 0xe92003c001055a)) (q (w 0x1c001805f03f2 0x1bc1c740078002 0xa5c00180a3075a 0x405280070532) (w 0xa5c14c80d48007 0xe00380010006 0xe00180510001 0x66c00082ad0009)))) (q (w 0x81c1b840058006 0xc0cd80a5000a 0x5400080510002 0xe1cf80018002) (w 0x600180010051 0x40384003812a 0xdd4000806c800b 0xc0028369055e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2665295 : (runProg 5 (evenMask 217) (s2665295,get4 s2665295 0) p2665295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h59 h63 h64 h80 h92 h120 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2665295 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2259,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z548,(R u120 Z2793 120),Z548,Z548⟩,⟨(R u85 Z1103 85),Z3938,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4104 u43 43),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z87,Z2359,Z87,Z87⟩,⟨(R (R Z617 u80 80) u92 92),(R u122 (R u121 Z2979 121) 122),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u120 Z1221 120),(R Z3997 u43 43),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1865,(R Z4131 u43 43),Z1865,Z1865⟩⟩,⟨⟨Z176,Z2463,Z176,Z176⟩,⟨Z784,Z3564,Z784,Z784⟩,⟨Z1408,Z4032,Z1408,Z1408⟩,(R u101 Z2000 101)⟩,⟨⟨(R u65 Z443 65),(R u120 Z2674 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z970,Z3875,Z970,Z970⟩,⟨Z1551,(R (R Z4055 u27 27) u43 43),Z1551,Z1551⟩,(R (R Z2143 u44 44) u58 58)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2267,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z557,(R Z2858 u127 127),Z557,Z557⟩,⟨(R u85 Z1111 85),Z3959,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1760,Z4112,Z1760,Z1760⟩⟩,⟨⟨(R u65 Z118 65),Z2369,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z663,(R (R Z3183 u58 58) u61 61),Z663,Z663⟩,⟨(R u120 Z1227 120),(R Z4003 u51 51),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R u101 Z1895 101),(R Z4138 u60 60),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z193,(R (R Z2486 u80 80) u128 128),Z193,Z193⟩,⟨Z795,Z3656,Z795,Z795⟩,⟨(R u85 Z1487 85),Z4038,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u120 Z2045 120)⟩,⟨⟨Z478,Z2682,Z478,Z478⟩,⟨Z989,Z3916,Z989,Z989⟩,⟨Z1585,(R (R Z4062 u27 27) u60 60),Z1585,Z1585⟩,(R Z2218 u105 105)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z2311 101),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z565,(R (R u120 Z2910 120) u128 128),Z565,Z565⟩,⟨(R u85 Z1167 85),Z3981,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1800,Z4119,Z1800,Z1800⟩⟩,⟨⟨(R u65 Z129 65),Z2375,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z697,(R u64 (R u63 Z3274 63) 64),Z697,Z697⟩,⟨(R (R Z1312 u25 25) u58 58),(R Z4012 u60 60),(R (R Z1312 u25 25) u58 58),(R (R Z1312 u25 25) u58 58)⟩,⟨(R u101 Z1934 101),Z4146,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z289,(R (R Z2566 u49 49) u58 58),Z289,Z289⟩,⟨(R u85 (R u65 Z868 65) 85),Z3713,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1529,Z4042,Z1529,Z1529⟩,(R u120 Z2051 120)⟩,⟨⟨Z510,(R u120 Z2686 120),Z510,Z510⟩,⟨(R Z1039 u92 92),Z3923,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1603 u127 127),Z4070,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2250⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2342,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z593,(R u122 (R u121 Z2975 121) 122),Z593,Z593⟩,⟨(R u120 Z1215 120),Z3992,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1814,(R Z4125 u43 43),Z1814,Z1814⟩⟩,⟨⟨Z159,Z2415,Z159,Z159⟩,⟨Z778,Z3433,Z778,Z778⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z4024 u43 43),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨(R u101 Z1986 101),(R Z4156 u60 60),(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z2641 u113 113) u123 123),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z931,Z3776,Z931,Z931⟩,⟨Z1540,(R Z4050 u27 27),Z1540,Z1540⟩,(R u120 Z2057 120)⟩,⟨⟨Z517,(R u101 (R u85 Z2742 85) 101),Z517,Z517⟩,⟨(R u85 Z1062 85),(R Z3930 u43 43),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R Z1656 u80 80) u128 128),Z4082,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2260,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z550,(R u120 Z2794 120),Z550,Z550⟩,⟨(R u85 Z1107 85),Z3944,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1726,Z4105,Z1726,Z1726⟩⟩,⟨⟨(R u65 Z115 65),Z2361,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z622,(R u122 Z3092 122),Z622,Z622⟩,⟨Z1222,(R Z3998 u43 43),Z1222,Z1222⟩,⟨Z1869,Z4133,Z1869,Z1869⟩⟩,⟨⟨Z181,(R Z2482 u128 128),Z181,Z181⟩,⟨Z788,Z3568,Z788,Z788⟩,⟨Z1411,(R Z4034 u27 27),Z1411,Z1411⟩,Z2018⟩,⟨⟨Z471,(R u120 Z2678 120),Z471,Z471⟩,⟨Z971,Z3878,Z971,Z971⟩,⟨Z1580,(R Z4056 u27 27),Z1580,Z1580⟩,Z2203⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2268,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z558,(R (R u120 Z2906 120) u128 128),Z558,Z558⟩,⟨Z1128,Z3964,Z1128,Z1128⟩,⟨Z1763,(R Z4114 u43 43),Z1763,Z1763⟩⟩,⟨⟨(R u65 Z126 65),Z2370,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z665 u69 69),(R (R Z3208 u125 125) u128 128),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u120 Z1228 120),(R Z4004 u51 51),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u101 Z1898 101),Z4139,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨Z258,(R (R Z2487 u80 80) u128 128),Z258,Z258⟩,⟨(R u21 (R u1 Z836 1) 21),Z3665,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1512,Z4039,Z1512,Z1512⟩,Z2046⟩,⟨⟨Z488,Z2683,Z488,Z488⟩,⟨Z1013,Z3918,Z1013,Z1013⟩,⟨Z1587,(R Z4063 u27 27),Z1587,Z1587⟩,(R (R Z2219 u105 105) u123 123)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2325 u105 105) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z587 u44 44),(R (R u120 Z2911 120) u128 128),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u85 Z1170 85),Z3983,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1801,(R Z4121 u60 60),Z1801,Z1801⟩⟩,⟨⟨(R u65 Z130 65),(R u63 Z2392 63),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z724,Z3321,Z724,Z724⟩,⟨(R (R Z1313 u25 25) u58 58),Z4013,(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,⟨(R u101 Z1936 101),(R Z4149 u51 51),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R Z297 u69 69),(R Z2590 u113 113),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z898,Z3715,Z898,Z898⟩,⟨Z1530,(R Z4043 u51 51),Z1530,Z1530⟩,Z2052⟩,⟨⟨Z511,(R u120 Z2690 120),Z511,Z511⟩,⟨(R Z1040 u92 92),(R Z3924 u27 27),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1606,Z4071,Z1606,Z1606⟩,Z2252⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2348,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z612 u80 80) u92 92),(R u122 (R u121 Z2976 121) 122),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1216,Z3993,Z1216,Z1216⟩,⟨Z1818,(R (R Z4126 u43 43) u51 51),Z1818,Z1818⟩⟩,⟨⟨Z161,Z2417,Z161,Z161⟩,⟨Z781,Z3439,Z781,Z781⟩,⟨(R (R Z1393 u89 89) u123 123),Z4025,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R u101 Z1995 101),(R Z4157 u60 60),(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R Z352 u69 69),(R (R Z2642 u113 113) u123 123),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z934,Z3780,Z934,Z934⟩,⟨Z1541,(R Z4052 u27 27),Z1541,Z1541⟩,Z2117⟩,⟨⟨Z542,(R u120 Z2790 120),Z542,Z542⟩,⟨(R u85 Z1066 85),Z3931,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z4090 u51 51),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,Z2256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2265,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z554,Z2804,Z554,Z554⟩,⟨(R u85 Z1109 85),(R Z3945 u27 27),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1750,(R Z4107 u51 51),Z1750,Z1750⟩⟩,⟨⟨(R u65 Z116 65),Z2366,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z654,(R (R (R Z3103 u92 92) u123 123) u128 128),Z654,Z654⟩,⟨(R u120 Z1223 120),Z3999,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z4134 u51 51),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z190,(R (R Z2484 u80 80) u128 128),Z190,Z190⟩,⟨Z790,Z3570,Z790,Z790⟩,⟨(R u85 Z1475 85),Z4035,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2029⟩,⟨⟨Z472,(R u120 Z2679 120),Z472,Z472⟩,⟨Z980,Z3901,Z980,Z980⟩,⟨Z1582,(R Z4057 u27 27),Z1582,Z1582⟩,Z2205⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2269,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z560,(R (R u120 Z2907 120) u128 128),Z560,Z560⟩,⟨(R u85 Z1156 85),(R Z3978 u60 60),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1796,Z4115,Z1796,Z1796⟩⟩,⟨⟨(R u65 Z127 65),Z2371,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z671,(R u64 (R u63 Z3267 63) 64),Z671,Z671⟩,⟨Z1288,Z4008,Z1288,Z1288⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4141 u51 51),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z262,Z2554,Z262,Z262⟩,⟨(R u21 (R u1 Z842 1) 21),Z3708,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1519,(R Z4040 u43 43),Z1519,Z1519⟩,Z2048⟩,⟨⟨Z499,(R u120 Z2684 120),Z499,Z499⟩,⟨(R Z1036 u92 92),Z3920,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1591,Z4067,Z1591,Z1591⟩,(R (R Z2220 u105 105) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2329,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z589 u44 44),(R u122 (R u121 Z2973 121) 122),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u85 Z1171 85),Z3984,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1808,Z4122,Z1808,Z1808⟩⟩,⟨⟨Z141,Z2409,Z141,Z141⟩,⟨(R Z773 u80 80),Z3322,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z4017,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨(R u101 Z1938 101),(R (R Z4151 u51 51) u60 60),(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨Z334,Z2630,Z334,Z334⟩,⟨Z921,Z3759,Z921,Z921⟩,⟨Z1536,(R Z4047 u60 60),Z1536,Z1536⟩,(R u120 Z2053 120)⟩,⟨⟨Z512,(R u120 Z2691 120),Z512,Z512⟩,⟨(R Z1041 u92 92),Z3925,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z4076 u60 60),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,Z2253⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2356,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z614 u80 80) u92 92),(R u122 (R u121 Z2977 121) 122),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u120 Z1217 120),Z3995,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z1844 u44 44),(R Z4128 u43 43),(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨Z172,Z2435,Z172,Z172⟩,⟨Z782,Z3458,Z782,Z782⟩,⟨Z1405,(R Z4027 u51 51),Z1405,Z1405⟩,⟨(R u101 Z1996 101),Z4159,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z2644 u113 113) u123 123),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z936,Z3783,Z936,Z936⟩,⟨Z1542,(R Z4053 u27 27),Z1542,Z1542⟩,(R (R (R Z2140 u41 41) u44 44) u58 58)⟩,⟨⟨Z546,(R u120 Z2791 120),Z546,Z546⟩,⟨(R u85 Z1069 85),(R Z3933 u51 51),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z4097 u60 60),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,Z2257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2266,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z555,(R u120 Z2838 120),Z555,Z555⟩,⟨(R u85 Z1110 85),(R Z3958 u60 60),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1759,(R Z4111 u60 60),Z1759,Z1759⟩⟩,⟨⟨(R u65 Z117 65),Z2367,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z660,(R u64 Z3173 64),Z660,Z660⟩,⟨(R u120 Z1226 120),Z4001,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u101 Z1891 101),Z4136,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z192,(R (R Z2485 u80 80) u128 128),Z192,Z192⟩,⟨Z794,Z3620,Z794,Z794⟩,⟨(R u85 Z1481 85),Z4037,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u120 Z2043 120)⟩,⟨⟨Z475,(R u120 Z2680 120),Z475,Z475⟩,⟨Z985,(R Z3915 u60 60),Z985,Z985⟩,⟨Z1584,(R (R Z4058 u27 27) u51 51),Z1584,Z1584⟩,(R (R Z2217 u105 105) u123 123)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 Z2304 101),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z562,(R (R u120 Z2909 120) u128 128),Z562,Z562⟩,⟨(R u85 Z1166 85),Z3979,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1799,(R Z4117 u51 51),Z1799,Z1799⟩⟩,⟨⟨(R u65 Z128 65),Z2372,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z694,(R u64 (R u63 Z3268 63) 64),Z694,Z694⟩,⟨(R (R Z1311 u25 25) u58 58),(R Z4011 u60 60),(R (R Z1311 u25 25) u58 58),(R (R Z1311 u25 25) u58 58)⟩,⟨(R u101 Z1932 101),(R Z4145 u60 60),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z288,(R (R Z2565 u49 49) u58 58),Z288,Z288⟩,⟨(R u85 (R u65 Z862 65) 85),Z3712,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1527,Z4041,Z1527,Z1527⟩,(R u120 Z2049 120)⟩,⟨⟨Z508,(R u120 Z2685 120),Z508,Z508⟩,⟨(R Z1037 u92 92),Z3921,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1596,Z4068,Z1596,Z1596⟩,(R (R Z2222 u105 105) u123 123)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2341,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z591 u44 44),(R u122 (R u121 Z2974 121) 122),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1213,(R Z3986 u27 27),Z1213,Z1213⟩,⟨Z1813,(R Z4124 u43 43),Z1813,Z1813⟩⟩,⟨⟨Z158,Z2413,Z158,Z158⟩,⟨(R Z775 u80 80),Z3339,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z4018 u27 27),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨(R u101 Z1939 101),(R Z4152 u51 51),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z335,Z2639,Z335,Z335⟩,⟨Z922,Z3763,Z922,Z922⟩,⟨Z1537,Z4048,Z1537,Z1537⟩,(R u120 Z2054 120)⟩,⟨⟨Z513,(R u120 Z2692 120),Z513,Z513⟩,⟨(R u85 Z1060 85),Z3929,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z4077,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,Z2254⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2358,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z616 u80 80) u92 92),(R u122 (R u121 Z2978 121) 122),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1219,Z3996,Z1219,Z1219⟩,⟨Z1853,(R (R Z4130 u43 43) u60 60),Z1853,Z1853⟩⟩,⟨⟨Z175,(R Z2457 u44 44),Z175,Z175⟩,⟨Z783,Z3509,Z783,Z783⟩,⟨Z1406,(R Z4031 u60 60),Z1406,Z1406⟩,⟨(R u101 Z1997 101),(R Z4165 u60 60),(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨(R Z405 u80 80),Z2663,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z969,Z3830,Z969,Z969⟩,⟨Z1547,(R Z4054 u27 27),Z1547,Z1547⟩,(R (R (R Z2141 u41 41) u44 44) u58 58)⟩,⟨⟨Z547,(R u120 Z2792 120),Z547,Z547⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z3937 u60 60),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4098 u60 60),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2258⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2665295 ok2665295)
