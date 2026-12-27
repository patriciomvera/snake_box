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
private def s2675390 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 8120770585) (lf 3482023)) (node (lf 25840603766799) (lf 66524279119897) (lf 130857454854310) (lf 10603749406)) (node (lf 118209782210711) (lf 1614019) (lf 2040037) (lf 125356405981236)) (node (lf 6641602578041397330052) (lf 15906611405) (lf 3375401) (lf 136353669906516))) (node (node (lf 4630683653) (lf 11879702697) (lf 123709890977949) (lf 3441023)) (node (lf 10403094675) (lf 68723570810925) (lf 136904835915977) (lf 12215148598)) (node (lf 50029859676187) (lf 56630687948871) (lf 7986798679) (lf 15772074038)) (node (lf 127004935774343) (lf 15101206735) (lf 3359031) (lf 136354743648356))) (node (node (lf 10134610055) (lf 11363464596172608782372) (lf 6376054815) (lf 98966247473176)) (node (lf 99516339626131) (lf 9298010295745849426076) (lf 68726792429645) (lf 15435874339)) (node (lf 990895282651824268) (lf 4899512329) (lf 909407) (lf 13423370312)) (node (lf 89464347826477860678582280) (lf 1744981) (lf 3490121) (lf 89464347826477860678582280))) (node (node (lf 110511187370117) (lf 104465886920854) (lf 15101296848) (lf 92369446043676)) (node (lf 47832446984211) (lf 864796144299262110) (lf 16040960209) (lf 117659019165736)) (node (lf 319523) (lf 1925325) (lf 3547567) (lf 16913031292)) (node (lf 1417261) (lf 5839167513) (lf 3318163) (lf 1417261)))) (node (node (node (lf 1597573) (lf 12819226791) (lf 14832853147) (lf 3506547)) (node (lf 927837191354310790) (lf 66524279021593) (lf 1908841) (lf 117658348077086)) (node (lf 1253401) (lf 55531042086981) (lf 2072789) (lf 136351522422836)) (node (lf 30239724216359) (lf 7449731143) (lf 3522857) (lf 126458199326806))) (node (node (lf 13221568645) (lf 11879686313) (lf 139103322218709) (lf 92368640737296)) (node (lf 29139004465171) (lf 106115557187765) (lf 15638241449) (lf 1335363)) (node (lf 981871590655615122) (lf 127008023060679) (lf 991337) (lf 13087801408)) (node (lf 8486285992611741450374) (lf 15101206733) (lf 3506487) (lf 138553901154406))) (node (node (lf 13356032135) (lf 11363464596172608667668) (lf 123710025162911) (lf 13087473688)) (node (lf 99516071190661) (lf 4228341815) (lf 15906676941) (lf 1925283)) (node (lf 86441664369572614550765582) (lf 114912455598217) (lf 1024097) (lf 14362894422)) (node (lf 792726454291169416) (lf 121510330671253) (lf 3375445) (lf 792726454291169416))) (node (node (lf 110512261177481) (lf 35737953558581) (lf 13134568226422340206628) (lf 13087506460)) (node (lf 87421443301523) (lf 106115691421873) (lf 1071986469257216176) (lf 11275165736)) (node (lf 1368227) (lf 1794243) (lf 3457297) (lf 125357748158536)) (node (lf 7315365933) (lf 8120885321) (lf 3424613) (lf 7315365933)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 68725718605853) (lf 3187075)) (node (lf 792713258540826760) (lf 94905178124558541550665754) (lf 66527500754985) (lf 15771877406)) (node (lf 84122707067016) (lf 125907840344261) (lf 1745077) (lf 13087719478)) (node (lf 56627600613383) (lf 14966972615) (lf 3309867) (lf 138552827412566))) (node (node (lf 13221798021) (lf 12953460905) (lf 139103322218653) (lf 116557896908816)) (node (lf 29138736029701) (lf 106115557138605) (lf 15638012073) (lf 14227767331)) (node (lf 1286173) (lf 118211393151111) (lf 1024123) (lf 123158187999296)) (node (lf 31339370061863) (lf 14027399313) (lf 3440961) (lf 16913358972))) (node (node (lf 40134926016521) (lf 1499191) (lf 1008928926708908190) (lf 123155503644696)) (node (lf 7822230220957683957892) (lf 4228243487) (lf 15906480301) (lf 16912769148)) (node (lf 35736342749213) (lf 8560226109437932765320) (lf 794689) (lf 15302418532)) (node (lf 1044931881915941000) (lf 122609976533143) (lf 3359063) (lf 1044931881915941000))) (node (node (lf 15944059559941) (lf 35737953558569) (lf 61029808365639) (lf 125354795368476)) (node (lf 100615985504407) (lf 106115624304816) (lf 974899) (lf 100067638165556)) (node (lf 55528894308389) (lf 7315497029) (lf 3440925) (lf 136352864600136)) (node (lf 15906250925) (lf 8120967253) (lf 3359079) (lf 15906250925)))) (node (node (node (lf 1409359877) (lf 26941055115281) (lf 68725718556701) (lf 3441021)) (node (lf 936845489248256136) (lf 104466222637210) (lf 15638257893) (lf 11275624488)) (node (lf 10268868744) (lf 8412634141899923931268) (lf 8121147447) (lf 123157516910646)) (node (lf 96218610196615) (lf 16040714383) (lf 3424565) (lf 136354475212896))) (node (node (lf 9597689991) (lf 3557187603) (lf 1826911) (lf 85772107743256)) (node (lf 46732801122309) (lf 139101174472877) (lf 909419) (lf 15033172003)) (node (lf 85837127663781805736230924) (lf 8486466157489704943750) (lf 2072701) (lf 15772155968)) (node (lf 57728186064937) (lf 5704933395) (lf 3293509) (lf 57728186064937))) (node (node (lf 110511187370119) (lf 93696104703966975552176150) (lf 123709958095056) (lf 15771828248)) (node (lf 30238650343447) (lf 106115691372703) (lf 7449927727) (lf 11274838056)) (node (lf 53328528793617) (lf 12175328519692063703106) (lf 3227907) (lf 1925315)) (node (lf 1532079) (lf 14430027926) (lf 3490135) (lf 1532079))) (node (node (lf 112711552868493) (lf 35737953542185) (lf 108203214782563847118569510) (lf 138548935098396)) (node (lf 118209782161559) (lf 565315) (lf 811059) (lf 109963242962996)) (node (lf 95119098552453) (lf 15906513101) (lf 3408159) (lf 125358553464916)) (node (lf 15906218125) (lf 8120868889) (lf 3506535) (lf 15906218125))))) (node (node (node (node (lf 1106053) (lf 7449600047) (lf 1794139) (lf 3359091)) (node (lf 43432789811215) (lf 35737953443865) (lf 1071984270166769830) (lf 13087522846)) (node (lf 118209782145159) (lf 1630403) (lf 2040021) (lf 126455917625396)) (node (lf 8412490009117514285188) (lf 14832738445) (lf 3408169) (lf 138552693194836))) (node (node (lf 9463472261) (lf 106114751783057) (lf 139103053766869) (lf 3539327)) (node (lf 10403111059) (lf 68723570810909) (lf 136904835915945) (lf 12885426211)) (node (lf 87421711769747) (lf 56630687883271) (lf 7986798647) (lf 136351656640566)) (node (lf 127005875364007) (lf 123709085573265) (lf 3408183) (lf 138553766936676))) (node (node (lf 11208351879) (lf 11363464596172608782356) (lf 123710025195735) (lf 100065759117336)) (node (lf 86321931657349) (lf 1564735) (lf 68726792429613) (lf 15436374118)) (node (lf 1302559) (lf 99135754491495030974873608) (lf 909375) (lf 14227767363)) (node (lf 89464347826477860678565896) (lf 5704933397) (lf 3162443) (lf 89464347826477860678565896))) (node (node (lf 110512261111941) (lf 12752183462) (lf 6913040483) (lf 98966515908636)) (node (lf 30238650327047) (lf 860289795624386718) (lf 15638077617) (lf 123156577386536)) (node (lf 417827) (lf 1695939) (lf 3383707) (lf 116561655005256)) (node (lf 4094042157) (lf 6510272585) (lf 3514795) (lf 4094042157)))) (node (node (node (lf 1204359) (lf 11745419407) (lf 14967070875) (lf 3539315)) (node (lf 44533509398541) (lf 1531963) (lf 66527500755045) (lf 123155906297886)) (node (lf 84626873552489231146975240) (lf 55531042021381) (lf 2072757) (lf 138550545711156)) (node (lf 56628003282983) (lf 14027448519) (lf 3162411) (lf 14362173526))) (node (node (lf 11074117765) (lf 106114751766673) (lf 123709890928797) (lf 98965710602256)) (node (lf 46731190509587) (lf 106115557187741) (lf 136904835899593) (lf 1597603)) (node (lf 981886983952629915) (lf 118210990497927) (lf 8121032761) (lf 109964048269376)) (node (lf 8486322024707295297670) (lf 123709085556881) (lf 3522871) (lf 16643981419))) (node (node (lf 1122313) (lf 103915996881045) (lf 123710025097375) (lf 109961363914776)) (node (lf 117108257235077) (lf 4228341791) (lf 15906676909) (lf 16643981347)) (node (lf 855771350710796430) (lf 128107132035209) (lf 1024065) (lf 15033172035)) (node (lf 1044931881915957412) (lf 120960574849172) (lf 3424597) (lf 1044931881915957412))) (node (node (lf 110512261243017) (lf 31339772813353) (lf 13134550210374361710628) (lf 109961632350236)) (node (lf 100615582834835) (lf 106115624304816) (lf 130857723101360) (lf 15771959336)) (node (lf 1351717) (lf 1925339) (lf 3424537) (lf 126457259802696)) (node (lf 7315234829) (lf 5839069209) (lf 3457381) (lf 7315234829)))) (node (node (node (lf 1597587) (lf 16040452239) (lf 68725987057749) (lf 3375485)) (node (lf 936828446616682632) (lf 12819341499) (lf 57731273269289) (lf 136350046027806)) (node (lf 10268885140) (lf 112713432342661) (lf 991351) (lf 109963377180726)) (node (lf 56628540203047) (lf 16040714439) (lf 3178801) (lf 125359358771296))) (node (node (lf 4764803079) (lf 12953460881) (lf 139103053717709) (lf 117657408552976)) (node (lf 46732801155093) (lf 106115557138589) (lf 136904835670185) (lf 14228414548)) (node (lf 51129237069837) (lf 127008023044231) (lf 8389615707) (lf 125357211287616)) (node (lf 31339370061861) (lf 15101206673) (lf 3547567) (lf 138555109113976))) (node (node (lf 40134926082057) (lf 93694038668630720082395158) (lf 1004422578034032798) (lf 125354526933016)) (node (lf 1237015) (lf 106115691405495) (lf 9298226494919463764140) (lf 98967321215016)) (node (lf 53328528793629) (lf 1044945627757707400) (lf 8389599329) (lf 15435874371)) (node (lf 10994736881380318609442) (lf 14899929286) (lf 3408215) (lf 10994736881380318609442))) (node (node (lf 24740957921293) (lf 35737953558553) (lf 108203214782563847118798918) (lf 126454307012636)) (node (lf 118208171548823) (lf 12953567408) (lf 1007715) (lf 105565196386356)) (node (lf 55528088969221) (lf 7315496973) (lf 3490077) (lf 138551887888456)) (node (lf 15906218149) (lf 6510256153) (lf 3408231) (lf 15906218149)))) (node (node (node (lf 4630585349) (lf 35737416572945) (lf 68725718491165) (lf 3539325)) (node (lf 936845489248239752) (lf 1548349) (lf 16712016103) (lf 12080021539)) (node (lf 1269787) (lf 8412670172895966150788) (lf 974951) (lf 125356540198966)) (node (lf 127005338443943) (lf 1712209) (lf 3473717) (lf 138553498501216))) (node (node (lf 10134560903) (lf 3959873587) (lf 53332690001951) (lf 10200834072)) (node (lf 86321931657363) (lf 139101174472861) (lf 1941739) (lf 15033720928)) (node (lf 121506572230805) (lf 1646665) (lf 8389500989) (lf 136352327729216)) (node (lf 89464347826477860678582308) (lf 6107619411) (lf 3375433) (lf 89464347826477860678582308))) (node (node (lf 110512261111943) (lf 93696104730989123407757334) (lf 123709958095056) (lf 136349643374616)) (node (lf 47830836387863) (lf 106115691307167) (lf 16040911055) (lf 13087604776)) (node (lf 18143888220177) (lf 1695949) (lf 3252619) (lf 16643981379)) (node (lf 1925295) (lf 6510272597) (lf 3359067) (lf 1925295))) (node (node (lf 112710479093893) (lf 66524816023605) (lf 131407277777063) (lf 10940039198)) (node (lf 118208171532435) (lf 581699) (lf 679987) (lf 116560312827956)) (node (lf 99517145063557) (lf 14027432077) (lf 3440927) (lf 126458065109076)) (node (lf 1433647) (lf 8120967241) (lf 3539303) (lf 1433647))))) (node (node (node (node (lf 1204357) (lf 11879702695) (lf 104576584825608357357961242) (lf 3391859)) (node (lf 927828394321764486) (lf 66524816023593) (lf 127558852591782) (lf 109961766567966)) (node (lf 6715326495144419672198) (lf 55530505183301) (lf 2039989) (lf 12080472116)) (node (lf 8412526040113556504708) (lf 15906480269) (lf 3424553) (lf 123159664394326))) (node (node (lf 10000343173) (lf 12953460911) (lf 139103053766813) (lf 83572547584016)) (node (lf 84672462880915) (lf 68723570745373) (lf 16712016101) (lf 12886237248)) (node (lf 102815008792731) (lf 118211393167559) (lf 7986667575) (lf 138550679928886)) (node (lf 127005875298439) (lf 123709085556937) (lf 3424567) (lf 15772467302))) (node (node (lf 11208417415) (lf 11363446580124630417428) (lf 123710025195679) (lf 105563317338136)) (node (lf 99516339658901) (lf 4362592311) (lf 13429788191944845393964) (lf 1925155)) (node (lf 17044242358287) (lf 114912455614601) (lf 14093861976347205419070) (lf 14228676692)) (node (lf 128104984289447) (lf 12544200348022960848916) (lf 3244363) (lf 128104984289447))) (node (node (lf 92919001391241) (lf 12752183446) (lf 59930162520133) (lf 100066027552796)) (node (lf 47832447049751) (lf 1581121) (lf 130857723298000) (lf 125355600674856)) (node (lf 811043) (lf 1794255) (lf 3375377) (lf 117661166649416)) (node (lf 7315267629) (lf 8120967255) (lf 3375461) (lf 7315267629)))) (node (node (node (lf 1335431) (lf 16040452263) (lf 122060556427418) (lf 3252619)) (node (lf 82209907429036952849072136) (lf 4228358203) (lf 57731273498697) (lf 125354929586206)) (node (lf 84122774184073) (lf 97926090784102505085681668) (lf 1876181) (lf 105565330604086)) (node (lf 30239321546759) (lf 14966989007) (lf 3244331) (lf 15772336214))) (node (node (lf 11074183301) (lf 12953460909) (lf 139103322218701) (lf 13087408144)) (node (lf 29139004497941) (lf 139101174472891) (lf 16712016073) (lf 13422362659)) (node (lf 981886983818403986) (lf 127007083520135) (lf 991289) (lf 116561118134336)) (node (lf 1384489) (lf 15101206729) (lf 3359035) (lf 16644923512))) (node (node (lf 22541129293829) (lf 12685058197) (lf 122610245099679) (lf 116558433779736)) (node (lf 117110136316053) (lf 4228309039) (lf 16980484301) (lf 16644333688)) (node (lf 18144022470681) (lf 1044949476249747652) (lf 991329) (lf 15033983072)) (node (lf 1044928033423917192) (lf 1761367) (lf 3473749) (lf 1044928033423917192))) (node (node (lf 7379382255801213173892) (lf 31339772813337) (lf 1062977070777794724) (lf 116558702215196)) (node (lf 118207768879251) (lf 106115624304816) (lf 130857454665904) (lf 136350717116456)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 3490073) (lf 13422649416)) (node (lf 11879686309) (lf 8120885273) (lf 3506533) (lf 11879686309)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 53332555767837) (lf 3391869)) (node (lf 7674638247921714299016) (lf 12685107355) (lf 66527500738601) (lf 138549069316126)) (node (lf 84122707067016) (lf 117111478853765) (lf 8121147495) (lf 116560447045686)) (node (lf 56628540137479) (lf 16040845519) (lf 3375413) (lf 126458870415456))) (node (node (lf 2617434119) (lf 3691421747) (lf 139103053652125) (lf 15771762704)) (node (lf 29139004465157) (lf 139101174472885) (lf 9150634525732254580904) (lf 14362001443)) (node (lf 85837127663781805736280084) (lf 7896134315035445444742) (lf 8389615675) (lf 126456722931776)) (node (lf 31338833158153) (lf 5839167571) (lf 3178821) (lf 31338833158153))) (node (node (lf 84122371432583) (lf 93696104730989123407855654) (lf 1843297) (lf 126454038577176)) (node (lf 17044108140563) (lf 106115691405471) (lf 1957999) (lf 100066832859176)) (node (lf 18144022437905) (lf 1044949476249747592) (lf 3162371) (lf 15436636262)) (node (lf 1433773) (lf 122060220711062) (lf 3424599) (lf 1433773))) (node (node (lf 42333143965709) (lf 31339772715033) (lf 108203214782563847118798886) (lf 15771861020)) (node (lf 100615582834823) (lf 12953551024) (lf 1007667) (lf 12080144436)) (node (lf 55528894341157) (lf 14027432133) (lf 3522845) (lf 117661971955796)) (node (lf 12684992653) (lf 8120868937) (lf 3424615) (lf 12684992653)))) (node (node (node (lf 4630618117) (lf 11215908654132681342992) (lf 123709890978005) (lf 3359103)) (node (lf 1543675923) (lf 35738221977629) (lf 15638257865) (lf 12080930868)) (node (lf 17044376608787) (lf 1630279) (lf 974935) (lf 126456051843126)) (node (lf 100616656707719) (lf 123709085573321) (lf 3506485) (lf 126459138850916))) (node (node (lf 11208302727) (lf 3691405331) (lf 6510338079) (lf 10939990040)) (node (lf 99516071190675) (lf 103915996946589) (lf 1958123) (lf 15301640227)) (node (lf 990878240020267148) (lf 4899528773) (lf 14020088513050138345532) (lf 138551351017536)) (node (lf 89464347790445215167578120) (lf 5839151123) (lf 3424585) (lf 89464347790445215167578120))) (node (node (lf 84122371432581) (lf 93696104730988573316399126) (lf 15101313244) (lf 138548666662936)) (node (lf 47832447000599) (lf 105015911309471) (lf 16040911023) (lf 109962437656616)) (node (lf 1335331) (lf 1679555) (lf 3293443) (lf 16644595832)) (node (lf 1925307) (lf 5839167561) (lf 3391835) (lf 1925307))) (node (node (lf 918828892453707908) (lf 31339638497305) (lf 128108608413863) (lf 92369580261406)) (node (lf 118209782145171) (lf 680003) (lf 13651140118577370775602) (lf 117659824472116)) (node (lf 125905424130181) (lf 14832738501) (lf 3490079) (lf 14227955796)) (node (lf 3288719399) (lf 6510157849) (lf 3178861) (lf 3288719399))))) (node (node (node (node (lf 1335429) (lf 12819243183) (lf 14967087323) (lf 3424627)) (node (lf 927837190414786694) (lf 66524816023577) (lf 130857387475110) (lf 116558836432926)) (node (lf 7896026205551422750854) (lf 55531042054213) (lf 2072805) (lf 15772057652)) (node (lf 1368103) (lf 1695823) (lf 3457321) (lf 125358687682646))) (node (node (lf 11074084997) (lf 106114751766697) (lf 123709890928845) (lf 10939924496)) (node (lf 1220629) (lf 95509714830349899919622172) (lf 15638241481) (lf 1597475)) (node (lf 102814874558611) (lf 127007486189767) (lf 2039929) (lf 12885450816)) (node (lf 6715398561535624495238) (lf 14027432137) (lf 3473719) (lf 136354877866086))) (node (node (lf 13355901063) (lf 11363464594523139899412) (lf 123710025162959) (lf 10201096216)) (node (lf 117108525703317) (lf 4362592287) (lf 16980484325) (lf 1335403)) (node (lf 86441664369572614550798358) (lf 128106595147913) (lf 1024121) (lf 14362001475)) (node (lf 128104984289417) (lf 14832804037) (lf 3293515) (lf 128104984289417))) (node (node (lf 110511187435657) (lf 12282282134) (lf 13134568226422340206660) (lf 10469531676)) (node (lf 47832446984199) (lf 96716463925156082222497824) (lf 130857723297968) (lf 126455112319016)) (node (lf 1351843) (lf 1925327) (lf 3440913) (lf 123158724870216)) (node (lf 3020201997) (lf 6510272537) (lf 3391845) (lf 3020201997)))) (node (node (node (lf 1597575) (lf 12819226767) (lf 1810525) (lf 3449251)) (node (lf 82209907429036952849055752) (lf 4094124083) (lf 57731273498665) (lf 126454441230366)) (node (lf 84122707067016) (lf 117111747322053) (lf 1876149) (lf 12214362166)) (node (lf 56628540153895) (lf 16040730831) (lf 3260715) (lf 136353804124246))) (node (node (lf 13221666949) (lf 106114751733905) (lf 123709890863261) (lf 109960827043856)) (node (lf 46731190542357) (lf 103916399665309) (lf 16712016041) (lf 13423108168)) (node (lf 981886983952621714) (lf 127008023109831) (lf 2040040) (lf 117660629778496)) (node (lf 31338833174565) (lf 123709085524113) (lf 3277117) (lf 16912449643))) (node (node (lf 22541666230281) (lf 103366241058964) (lf 122609976598687) (lf 117657945423896)) (node (lf 99516339626117) (lf 4228309023) (lf 16980484269) (lf 16912449571)) (node (lf 18144022470673) (lf 936859236700815496) (lf 991297) (lf 15301640259)) (node (lf 1044931881915957384) (lf 103367511432038389123694614) (lf 3490133) (lf 1044931881915957384))) (node (node (lf 7379454313395251101828) (lf 66524279136309) (lf 1892455) (lf 117658213859356)) (node (lf 87421443301511) (lf 12953567420) (lf 129757943038128) (lf 138549740404776)) (node (lf 55528357437477) (lf 1679437) (lf 3375389) (lf 15772221512)) (node (lf 12685025453) (lf 6510256201) (lf 3539301) (lf 12685025453)))) (node (node (node (lf 1089541) (lf 26941189333009) (lf 68725718556749) (lf 3416479)) (node (lf 936845489248256140) (lf 12819325083) (lf 57731139051561) (lf 11274616867)) (node (lf 10268885128) (lf 125907571875973) (lf 8121147479) (lf 117659958689846)) (node (lf 100617059377319) (lf 14966972559) (lf 3391797) (lf 15772418144))) (node (node (lf 4764917767) (lf 3959857203) (lf 9298154428528259072156) (lf 136349106503696)) (node (lf 46732801187861) (lf 106115557073053) (lf 893035) (lf 14362632278)) (node (lf 85837127663781805736280076) (lf 8486430125394151096454) (lf 8255135803) (lf 12885778496)) (node (lf 31339370061833) (lf 6107603027) (lf 3227973) (lf 31339370061833))) (node (node (lf 92919001325703) (lf 93696104730989123407855638) (lf 123710025212113) (lf 10201423896)) (node (lf 17044108140551) (lf 106115691372719) (lf 7449927759) (lf 105564391079976)) (node (lf 35736342749201) (lf 1044949476249731208) (lf 3187075) (lf 1925187)) (node (lf 1532077) (lf 14899929238) (lf 3473751) (lf 1532077))) (node (node (lf 86321394720901) (lf 66524279136297) (lf 108203214755541699262988326) (lf 136349911810076)) (node (lf 118207768879239) (lf 1597507) (lf 811091) (lf 13087703092)) (node (lf 99517413531813) (lf 14832771277) (lf 3359007) (lf 123159530176596)) (node (lf 15906349229) (lf 5704851481) (lf 3457383) (lf 15906349229)))) (node (node (node (lf 2483200005) (lf 106114751783081) (lf 139103322218715) (lf 3383707)) (node (lf 10134659219) (lf 68723839311925) (lf 15638257833) (lf 12214255651)) (node (lf 32437673631771) (lf 56630687899719) (lf 974903) (lf 12214689846)) (node (lf 127005875314855) (lf 14027448521) (lf 3522869) (lf 15772450916))) (node (node (lf 13355786375) (lf 1482805) (lf 52232909938719) (lf 92369177608216)) (node (lf 117108257235091) (lf 139100905971869) (lf 1941613) (lf 15302156388)) (node (lf 990895282651873428) (lf 40136939708425) (lf 139104060407996) (lf 13422362691)) (node (lf 89464347826474012186542088) (lf 6107586579) (lf 3457353) (lf 89464347826474012186542088))) (node (node (lf 92919001325701) (lf 105015642742935) (lf 15101313232) (lf 10940022812)) (node (lf 30238650327059) (lf 105015642808479) (lf 1076488969238724782) (lf 116559507521576)) (node (lf 303139) (lf 1794253) (lf 3514795) (lf 16912449603)) (node (lf 1053944579064430754) (lf 8120885333) (lf 3440987) (lf 1053944579064430754))) (node (node (lf 17043571204103) (lf 66524279119913) (lf 130857454854342) (lf 98966650126366)) (node (lf 118208171532423) (lf 811075) (lf 2072825) (lf 123157382692916)) (node (lf 99517413499013) (lf 15906480325) (lf 3522847) (lf 15772319828)) (node (lf 4228259887) (lf 8120967193) (lf 3285391) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd43dac3e50eed 0xfc41ef87848f6f 0xaf412747b78f6e 0x5215ec0cf02fe) (w 0x179a3dcc05900c2 0x187c2e847bb8c2e 0x1efe30f85a08f7b 0x4ba3e0c6170c29)) (q (w 0x4f609e8141052a 0x3943e1c23504ad 0x2f406480148f8b 0x187630f861c8f8f) (w 0x1f26223832507a9 0x1eca279c4f30a89 0x77a3e5c5050a16 0x11ca16ac2d505b6))) (q (q (w 0x13cc23942db88c6 0x1664307857089e7 0x158c30184fc8f9b 0x166630785988f9f) (w 0x1f462fb86010bad 0x9543e9c7bf0b29 0x1f5e259852e8fab 0x91a3ecc26f0489)) (q (w 0x16523e6c1390f9a 0xca41ec47db8ac6 0x172e30785ca8fbb 0x1e4a3efc44907ad) (w 0x166412447e18916 0x14ba3f1c2e70b62 0x89c0ef47e5895a 0x1f9e11882f4844f)))) (q (q (q (w 0x11823f4c5a104a9 0x8d43ec47eb875a 0x1b7c06686d28fb3 0x141427f870a8fdb) (w 0x1c2406687808fdf 0x157e2af85728fe3 0x15ce27f85090f01 0x1fce28585090df5)) (q (w 0x171e2c885e10b8d 0x1c223fac1d306b2 0x99a3fbc50b09fe 0x15243d947f9833a) (w 0x1ff628286f88ff7 0x1f543ec47ff8ee2 0x1f5611a851904de 0xd523ecc4f908d5))) (q (q (w 0x165a400c35306ea 0x1d7400a48038c2e 0x133429f48058d9a 0x178c2ce4435886a) (w 0x13ec1e244cd8b9e 0x178c2e74807848e 0x59c0b481cc8b9f 0x202625f853e839b)) (q (w 0x17c2405c44907a9 0x203e2f2880d8c3e 0x74a0a5c0a10295 0x102422e48118b22) (w 0x20561c984de9027 0xdb240bc19f04cd 0x11841c8840706fa 0x3b400a481988be))))) (q (q (q (q (w 0x31408c481b81ee 0x19ec3418014903b 0x5a413386a08cf7 0x3d407580148d07) (w 0x12c411881ce903f 0x208e15d82f49043 0x1862412c5990c31 0x140c3b148278c1e)) (q (w 0x20ae28187749053 0x14ba416c067022d 0x185c2c1482f88fa 0x20c60dd85978b2e) (w 0x16c2419c0c30231 0x16922d8c5850c1e 0xb440e945a58c1e 0x14431242cb8596))) (q (q (w 0x20d630685588c4b 0x171241bc0010b1a 0x20d61ac8001106a 0x95241cc2350481) (w 0x5c4235483b846a 0x20fe2f185d8907b 0x210627f85490cb9 0x210e0b8849708d5)) (q (w 0xbc2422c2d305dd 0x7c427248478536 0x14943e241f189da 0x13940f884d28f8b) (w 0x21262f185c083e3 0x1862425c0af0cc5 0x1564000484d8b96 0x1fa22adc55b109f)))) (q (q (q (w 0x81417645638ac6 0xde426947e98412 0x1c02428c4e709da 0x1622429c6f9060e) (w 0x15842d545898ac2 0x21560cd81de8b57 0x74a2b0c5610b3d 0x16340e9459f906e)) (q (w 0x215e2e28358906f 0x160a42cc2a903bd 0x2cc122485b8f76 0x16fe30085be90bb) (w 0x502425c0b31095 0x36412d407780ee 0x155400041418a3e 0xb3c0a045558aae))) (q (q (w 0x1fbc0b887a28aaf 0x1ef42ca485f8a02 0x161e300858690c3 0x21760af816310b9) (w 0x94a2b5c60f0ad5 0x1bba129c25b09e2 0x125c0df425b8a92 0x8ac04b44f182e2)) (q (w 0x1b8413c872e90c7 0x1cb413c86de90cb 0x24e02e809290cf 0x1684434c61f0b01) (w 0x21ae05381128b43 0x2162043c20b010d 0xf8437e48598562 0x90a436c6410df6)))))) (q (q (q (q (q (w 0x3c4132486f8fa6 0x82e105808890e3 0x1bc2439c1ed0305 0x1bea43ac27d0a0a) (w 0x14143ff887787ee 0x1f94144827d0a06 0x21ee11682f490f3 0xb4c16b887d83be)) (q (w 0x22061d684ea90ff 0x220e08f81210fe9 0xb2a442c3ad069d 0x1d403983590b8e) (w 0xf8428887808597 0xa2443c827d0e12 0x221e1fb87708b8f 0x940178781110a))) (q (q (w 0x77c0bf824f0a22 0xb4c16b880510b2 0x99c131810301fa 0x1c2439185c70f1e) (w 0x21e43d686cd0e76 0x5fe13a828904fa 0x171e28282630de1 0x17a243cc2d90de1)) (q (w 0x8141794827904e 0x97c24d81a91113 0x1bf41ec852f008a 0x5a40d685050de6) (w 0xf4a445c17f04fa 0xe941b6888d8886 0xf62447c34f073a 0x1141ec489181fa)))) (q (q (q (w 0x225607e88049127 0x221a44bc3d9008a 0xc40138887911e 0x223e3ae87ad049e) (w 0x4d40f384d71105 0x15d40de84750272 0x185c2d985830be6 0x12fc29e86150c36)) (q (w 0xc4c442804b09d6 0x14c428d83ad06de 0xf4c221844706da 0x1a4c0a683f70ffe) (w 0x1e9c0808463091e 0x68c057841904ca 0x7ec10682050412 0xa6c15988590cee))) (q (q (w 0x1eb43d58169030e 0x1f2c365875b0eba 0x14443c0850f0f42 0x13ba0f3c709112e) (w 0x221a23dc4eb08f6 0x79c4478025005e 0x1e3c2888781112e 0x1eb43ae873b0e12)) (q (w 0x5fc144827d1116 0x15d642c887c83cf 0x1eb40b4820905a6 0x1856144827d0e12) (w 0x5a4177888910b1 0x1854442c73b0f5a 0xa2413e873b0e12 0x13c317417f82fe))))) (q (q (q (q (w 0x1ec442c461580a6 0x140c4364887856a 0x77a436c3cd0212 0x21b2155c2ab056e) (w 0xbca15bc27d0a0a 0x21f2436c2050412 0x1414379487d85a6 0x79c15b817e9117)) (q (w 0xa2443a872282ff 0x5fe0bf81e784ea 0xade203839108a5 0x21d6023804904cd) (w 0x1444447c3f70f01 0x51a44bc2890a0a 0x11cc0008541023a 0x18342bc85f30ab2))) (q (q (w 0x74c2f3858d0c2e 0x6bc0c5819108d2 0x6be24784630a36 0x136626b84d90fe9) (w 0x98c16982d70ae9 0x79c28286cd0f5a 0x12fc44045418512 0x1fa22bac5310a7a)) (q (w 0x83410285750536 0x19dc15982ea8b1b 0x14443c0858d0832 0x11dc2f8861f0c26) (w 0x118c24782d7040a 0x6b43d381a90a36 0x61c14485050d9a 0x216443e88848b1b)))) (q (q (q (w 0x179e0d186cd0f5a 0x179c2c6850f0f41 0x225c3b88875063a 0x150414481e70a0a) (w 0x5fe14487cb02fe 0xa24384850310ed 0x1c243f2827d0df2 0x5fe144827d02fe)) (q (w 0x1cea0f3c49b0a5d 0x9f4144817f1116 0x150610481a882ff 0x15022c6c03d022d) (w 0xf64133826510ea 0x16340d4454181f2 0x179e13382650412 0x21de1ee84ad0e55))) (q (q (w 0x9ac38685410e5e 0x140c282872d0de6 0x5fc32286a5035a 0x151427a825c90fb) (w 0x183c30086210b4e 0x14ba27ac5f50bee 0x12b4325487d90fa 0x2206244846b060e)) (q (w 0x2dc1518419100d 0xbd416b82aa900f 0xaac422488b85e6 0x222c116822503be) (w 0xc1c4038639108b 0x196431e84ad0c96 0x17ac30085cd0b36 0x9ac0b886431102))))))) (q (q (q (q (q (q (w 0x194c326864108c6 0x140428185050cba 0x1182440c52f09fe 0x22662168897874a) (w 0x101227ac4f508e9 0x213429e44058242 0x213618484c1078a 0x11a244dc60f0bd1)) (q (w 0x130c0b7853d104e 0x2276256876e904f 0xf1426083b709b1 0x14c430985c90a7a) (w 0x227e09081348b93 0x4d42ed861f0add 0x15be1dd8121080a 0xbbc17a822d05a9))) (q (q (w 0x17de30085f69143 0x117a451c3a108bd 0xe6c37e88a58892 0x11ac0da834307ba) (w 0x17c430f85bb0bca 0x118c19d885308ee 0x11241e948a78e02 0x22a618e831f0dfa)) (q (w 0x61c0c788790b8d 0x140445488a70a0a 0xf0c20245c78a0a 0x77c14585c909b2) (w 0x13542758225045a 0x10bc2a2853b0cc6 0x1bc41b68531059e 0x10e42218447081e)))) (q (q (q (w 0x1bf422f84610a82 0x13041a183dd0736 0x119c0da816f097e 0x17942ef862108d6) (w 0x17d430f860f0b76 0x1bdc34e81ad0be2 0x1c1437a869b0e0e 0x1c04231833b10a6)) (q (w 0xf742a086fc82df 0x5bc23b818f0de2 0x1c04231869d035a 0x6d6152882682df) (w 0x51c2ee86170af1 0x13641db8121080a 0x18ac145814f036a 0x894116823303be))) (q (q (w 0x10bc1c084eb0cc6 0x13d423084d5081e 0x14c4167836f0752 0x111c069818f06da) (w 0xf6437884390886 0xc7c37e854107a6 0x171c33f816f063a 0x1bd438284630a36)) (q (w 0x1a7437b87070d36 0x14040d687ef0e02 0x1504337416f8a0a 0x1a0a1e1c6650cbe) (w 0x15e62a084f581f2 0xe842ddc44708bd 0x1c44390836d0b8f 0x211438b45c98af2))))) (q (q (q (q (w 0x11822eec6b70f1a 0x209e1d48683885e 0x214e221842108b9 0xf0c2ee88270b92) (w 0x17342cd880707ba 0x5c442185eb0c02 0xf0e13581ad060e 0x1c6c2a083dd0f0d)) (q (w 0x6b41e185c98d7e 0xf743c843c384d6 0x6b439286d10a82 0xb4c13145dd84d6) (w 0x89411681a903be 0xf0c23185c890f3 0x12240b7826b0bba 0x5be0d6850109fe))) (q (q (w 0x15ec0478133028d 0x175430f860f0aca 0x1592047c14f0ba2 0x51c04685770c3e) (w 0x74c1ac811f0106 0x178430685910b8a 0x644000855d0ab2 0x17c2099c14f0316)) (q (w 0x4cc23b81bd10d2 0x14404783cf077a 0x11841cd83b30c62 0x1df4207841b0822) (w 0xc7c29086b10e86 0x4cc26081ae811f 0x17c40a38477023e 0x6be0a784630aee)))) (q (q (q (w 0x14f40de84c10265 0x6bc30f86130b02 0x218412341338a62 0xef411c80a9079e) (w 0x130411b84d88153 0x14f420284f309fa 0x177c31085f90c12 0x187c30785e30c26)) (q (w 0xf3c2e885d50bb2 0x1104298852108c6 0x13ac1ca84de835f 0x14409943bd88be) (w 0xef41cd83b30c62 0x23c05481af0776 0x19b40ef81e103ee 0xb0c16982d70536))) (q (q (w 0x110417982f51116 0xc7c343801710f2 0x3c440f80f50a42 0x15042f3877501a6) (w 0x9ac23181710e2a 0x1ac437d87830ef2 0x1d143bf877d0e86 0x12240d6816f0d66)) (q (w 0x140c28084ff0a5e 0x5fc43e88810a0a 0x4ce2568762811f 0x13f412387db0c05) (w 0x18342ac80010472 0xdb420183590b8a 0xc8419183a10752 0x7dc42681af077a)))))) (q (q (q (q (q (w 0x77c20c80b703c2 0xb4c16b829b0cd6 0xbcc17a888b0586 0x1a1400b88790a62) (w 0x207c07a8521076a 0x179c3b280d301e2 0x118c0b887130a82 0x1ab43b6876904d6)) (q (w 0x1abc3b9873f0e82 0x149c0d684ad0ffe 0x227428084ff0912 0x6a20d7c5030266) (w 0x9940b4820501ea 0x184419432184c6 0x1fbc13587248647 0x9ac38043c389fe))) (q (q (w 0x20444144118e36 0x1fc040859e8837 0x51c0a4811f023a 0x23c0d744f3829e) (w 0x21f40bf852f1102 0x15e41ee8788811f 0x1414381826b0e3a 0x1dec256876b035a)) (q (w 0x19542a0c52f0a06 0x201a047c17f011e 0xf122acc5cd0b36 0x11f413344cd899a) (w 0x159607c847d87b2 0x99c01e802500dd 0x17aa2c8c1170226 0x9408945c98c02)))) (q (q (q (w 0x79c04745cd822e 0x174643f82ee811f 0x175644582250555 0x77a2ecc5470cb9) (w 0x49414c45dd85a6 0xa6628585d8824b 0x177e32d827f0c82 0x17ae0128027049d)) (q (w 0x5fe047817f0bbd 0x69a2efc5470f59 0x97e104825f008a 0x1e0a2f8c5470f21) (w 0x151c3b945f98a8e 0x18262a387a88c07 0x1c92310c4990f41 0x9dc39047db8a8e))) (q (q (w 0xfc24248618f5a 0x21f615a87da90d3 0x10da440c3dd0ee1 0x11841a7840706fa) (w 0x2204453c3ad08be 0x206c023878f0a72 0x32406687f10f8e 0x8fc08b881d0232)) (q (w 0x894179481b8eba 0x21cc127481d85aa 0xb94047881a90e7 0x1834055884e9037) (w 0xd6444185c5026a 0x130c260808300fe 0x159c2b8853d011a 0x100c2de860f0c32))))) (q (q (q (q (w 0xe6c1d484370686 0xc741e8845f08ba 0x10641e0814f0a72 0x14c425a8487060e) (w 0xbcc12f821110a2 0x1d6c3d58539044a 0x7ec33b87a10d96 0x1a4c28887810ee2)) (q (w 0xacc14d804b01e6 0x41a03fc8590562 0x1dc424b807f103a 0x5c02e80610c6e) (w 0x1e8401d81ad000a 0x134a03fc8590562 0x2ae27584610702 0x2ac1d983ad00dd))) (q (q (w 0x100e11282f30422 0x6b4158885900fe 0x21ca03fc03b0a72 0x6b403f82f50bd6) (w 0xde4230407f821a 0xe161c2807c86f3 0x4d409c80731105 0x143c03f4567829e)) (q (w 0x206c172808f10c2 0x16f622183d480ff 0xdb42de83dd0f1d 0x17163ae83a10752) (w 0x894179821109d5 0x22841ec8452903b 0xd6c1c0881d10b2 0x117c2308407086e)))) (q (q (q (w 0x17163b885390b8a 0x20444182a50acd 0x15ec0a481470106 0x1712040c14f0ae2) (w 0x1fc43e387b9007e 0x44c06280bd019a 0x1d74430823f00fe 0x151c40d82e5011e)) (q (w 0x1f2c13b872480ff 0x98a03fc07f0a16 0x1742152c2d71112 0x1eb42b3c2a510b2) (w 0x151c03f82e5011e 0x6960d282668af7 0xa943d888870ba1 0x1fe03f857b0a16))) (q (q (w 0xb5c0ef85050f59 0xbd417982a90562 0xb5c42c457b842a 0x1fa2e2c2f505e6) (w 0x151c3d8457b8af6 0xbd42e282b50f8f 0x15ee2bd807f042a 0x16a42f687d904b9)) (q (w 0xc741a185c10bc6 0xe6c3b88487060e 0x2ac030851f096a 0x2164108840310a2) (w 0x1eb439187a10f02 0xad4282850f0a22 0x34c16182f50562 0x46401d82f304be)))))))) (q (q (q (q (q (q (q (w 0x6e40d981b7035a 0x1fc10a857b0362 0x1fc10a82f5049a 0x2ac12681128157) (w 0x2ae03f821505ea 0x9dc10a887d05e9 0x1fe03f857b0156 0x1fc055c54b0e75)) (q (w 0x151c39e41b78f96 0x11d212fc50b049b 0x1fc12f440388c6 0x41a03fc1b7050a) (w 0x1fa083c0050006 0x814130407f8a0a 0x97e2318476836f 0xa622bdc521063e))) (q (q (w 0x1cea14cc07f0512 0x196a2e0c2990a0a 0x17a423445c58a0a 0x1864275860f097e) (w 0x214425a8575075a 0x1e843c084630832 0x8343d3850f0a22 0x216416b82630346)) (q (w 0x14143d687b30cee 0xad414d81b90366 0xa642e082b10566 0x6b403f817f042a) (w 0x21fc442826282ff 0x12741aa41b98f5a 0x14140dc4575875a 0x5fe2e0829902fe)))) (q (q (q (w 0x1c8a0dcc3eb0ee1 0xbca2e0c65b04ea 0x14142e045e985aa 0x5fe03f829902fe) (w 0x171214cc60f0be9 0x1fc0bf82850506 0x5fe12884f480ff 0x142c141c5470da1)) (q (w 0x170628286cc89eb 0x77a03fc07f09ea 0x13d615c82ad054a 0x9fc38382850de6) (w 0x151c38545c580fe 0x171613f807f0b8a 0x77a2fac03d0029 0x1bca156c2b9055a))) (q (q (w 0x9fc38382850ba2 0x17d2142c5c500fe 0x218a2e2c1170b9a 0xca403780790756) (w 0x22440d4836d0416 0xf4221844703be 0xb6416982d70b8a 0x1734132826707ae)) (q (w 0x1eca105c0f9022e 0x9e439d87ad09ea 0x1716142807f0e12 0x17d60ea81d90581) (w 0x118422f82b7114d 0xf743b883ad0f72 0xf343ae87ad0baa 0x14e407883c101d6))))) (q (q (q (q (w 0x1c2413c873b0b8a 0x1eb42e8828500fe 0x1fc38482790e76 0x7dc0ef42b7850a) (w 0x171617984eb05a6 0x12fc0b8862109c9 0x184c2c0853d037a 0xb2c1dd84048bab)) (q (w 0x13cc1688883026e 0x15c429e84c30982 0x6f42c2860f0c32 0x187c0b885770bb6) (w 0x122424c85d50f42 0x21e4131818708fe 0xe542e2821505d2 0x6b41d0845f0722))) (q (q (w 0x1b2c3ad87ad0f56 0x1c2415182790e76 0x11041c38677029e 0x1fc2fa87b30a62) (w 0x9e439d87ad0ba2 0x10741b6807f0e12 0x103c214842b084e 0x17401486370796)) (q (w 0x1e0406581190096 0x207c3498017056e 0x1eb406980f101ea 0xbca09bc2850eba) (w 0x16420dbc2d7036e 0x7dc23d83b3075a 0x179c16982e903be 0x1eb40db826504ce)))) (q (q (q (w 0x9e439d8137035a 0x4de142807f0e12 0x17420dbc5070f41 0x9e439d87ad026e) (w 0x4de142807f0e12 0x1cec09b820b0f1d 0x1eb43ae870904f2 0x4de142807f035a)) (q (w 0x1fba0dec3dd0df1 0x12b40de420b8a96 0x1bec297807f037b 0xa1603f81370a06) (w 0xa14433827910ed 0x4dc281852f035a 0x15040b781ae850b 0x4dc29781af83ce))) (q (q (w 0x16cc2bf42b7850a 0x18c42fd801709e6 0xecc2bd80d3103e 0xef409985e70ef6) (w 0x1d14297848903ce 0x1ac43a1877d0efe 0x140c22085010ef2 0x77c33681e103ee)) (q (w 0xadc3bf86871116 0xbd416182d905a6 0x23c10a81b105e6 0x140c14282e5054a) (w 0x15e2099c137035a 0x6c6128852f0aca 0x4dc03f81ad0dfa 0x6c443242858266)))))) (q (q (q (q (q (w 0x4cc09b81ad050a 0x140c0d78774850b 0x4cc142852f0362 0x1bc2099c1ad026e) (w 0x1c8a09bc70904ee 0x4dc0d8c27f04d6 0x9de28186fa826f 0x12b4381816f0df1)) (q (w 0x1fc379852f03ce 0x1bc413885030df6 0x9c603f8133026e 0x1c4c0b785030e29) (w 0x14bc0f384ad0e3a 0x4dc13c826b0e1a 0x4ce138813300fe 0x4de32082890e11))) (q (q (w 0x5be13f827d0cb5 0xfdc37c4137826e 0x1bec138c52f095a 0x4cc09b86410a06) (w 0x1724421428580fe 0x195418384630ab2 0x18e43f281e70c96 0x140432e86531116)) (q (w 0x6cc281864d09fe 0x23c32c8643042a 0x9e413e826b0c8a 0x1fc0998137050a) (w 0x140c0d786b2811f 0x1b34352863d0a5e 0x1a7413f827904fa 0x15d203fc07f011e)))) (q (q (q (w 0xac443d408f865a 0x1dcc18387a28267 0x10e0218086826f 0xce2043c4bd09bd) (w 0xc0c19b41af8606 0x9e618183348367 0xc62142c3010635 0x5a40d342898602)) (q (w 0x6ae0b481aa834f 0x134a0d4c1690351 0x59c0c142a58976 0x6060b381808307) (w 0x20520c2c1670309 0x13fc42f42b7897a 0xb4625b84c48597 0x15ea186c2f90619))) (q (q (w 0xc0440c4319891a 0xcd620b884c8637 0x136219bc43f0add 0x9442bc43398972) (w 0x62ae8000870f 0x74a1ddc58b03a5 0x16b414841d38b1e 0xd662e183588523)) (q (w 0x13f2202c60509f9 0x182c27e44178c0e 0x11ee30f8576887f 0x1012148c61f0521) (w 0x18042b444058c2e 0x105e3078416898b 0x15f2269c5e30ad9 0x18441dd44d98bc6))))) (q (q (q (q (w 0xd6630883588777 0x74a26fc60d0b6d 0x17842dc41d38bfe 0x62f0800089fb) (w 0x522a0c7590029 0xc0400a436386c6 0x157635380148603 0x5217bc2f70029)) (q (w 0xd7400a43038606 0xda61b4801486bb 0x522b4c6db0029 0x1d0400a456d8ea2) (w 0x15c63a280148adf 0x522bac7290029 0x1d2400a45778ec2 0x15ee38880148af3))) (q (q (w 0x522bec7550029 0x1d3400a457f8c92 0x162e37b80148b0b 0x522c7c62d0029) (w 0x4c1b640158cd2 0x1646355836c8027 0xdb2004c00906d9 0x1b242c8400f801e)) (q (w 0x1506364854086db 0xbda0aec15d0ab9 0x1a642b442f78d52 0x15a635f856c8abb) (w 0x15c22b6c6af0add 0x1a942ba456f8d66 0x15d636885768ae3 0x15ea2bbc6b70af1)))) (q (q (q (w 0x1b0c2be45798d42 0x15f631e857e8af7 0x162a2bfc6bb0b09 0x189c2c745858d3a) (w 0x5632f80148b17 0x163e0b887d90481 0x163a047c059011d 0x20122c7c8030f76)) (q (w 0x1eb4004800f0026 0xeb418b83568b23 0x3ac40245ad894e 0x32c2ae45b381ea) (w 0x12c41aa45b7817e 0xfa43b145b9875a 0xdc43fa45c387be 0x11a423584b703ca))) (q (q (w 0x17561d084588b8b 0x20c0a3841b0291 0x21bc3e240838292 0x3ac2ae4149846a) (w 0x3ac2c2441b81ea 0x8ac2ee45db81ea 0x177617a82ef0446 0x2422f0c3f30f01)) (q (w 0xc32048c207041e 0xedc41a45b58b6a 0x6442cf45e38772 0x88c0ef41918316) (w 0x63c201422b8456 0x17fe1be82848bcf 0x18060b0815f0375 0x30409180fb0149))))))) (q (q (q (q (q (q (w 0x60e0f681828247 0x15c2302c18f08ed 0x181e004800f0026 0xf52305c18d04b1) (w 0x40c44a444f889e 0xd642fe82d08c1b 0xeec2c94359896e 0xca41e9421d843a)) (q (w 0xb460f282d08b27 0x100a01bc03708ed 0xda0fec20103fa 0xca423f4035806a) (w 0x80628a825e806f 0x6fa018c0310601 0x3c2b4401f803e 0x221a12fc0090026))) (q (q (w 0xc2201c2b50da2 0x1ce4303403182ce 0x181e009830282cf 0x4c004800f0aed) (w 0xb5c176460f8f1a 0xcac08183d88c23 0x15342a8873a8c27 0x187e29185e68c2f)) (q (w 0x63c235885b037d 0xe2423b462188c6 0x148c231848f0bce 0xca41aa4389831e) (w 0xe7c1d385908bcf 0x18b62d585fa8c4f 0xb9a2b1c5630b01 0x15ac08542e78b62)))) (q (q (q (w 0x8b411281de8b63 0xc9419586068c93 0x197e29186048c0f 0xd4a334c31306ad) (w 0xd32350c801050a 0x1cf2353c3550052 0xa141a646ab8a92 0xc1426084668d7f)) (q (w 0x1b6e1ba8590860b 0x11c1c883d104f1 0x264011807c8def 0xd2c2304023812e) (w 0x117a1a5c1170a5e 0x1c762258711873a 0x1742394c391035d 0x9bc36a82d7055a))) (q (q (w 0x1a64375850b0da6 0x15723a0c7e50dda 0x44c08b80bd00b2 0x9ec28586d28e8b) (w 0x1d243a086d68e93 0x4623a0c7e50dda 0x1d3603087498192 0xf7c37047458e8a)) (q (w 0x1fb405e855d01ee 0x1d16369874d0e8a 0x1d043a8c5470ddd 0x1d423a0c7e50dda) (w 0x9bc36987558a16 0x464030841b0daa 0x1d663f286ed0226 0x1d643f287450dd9))))) (q (q (q (q (w 0x1b841ef86de8e8b 0x99420d80f90196 0x1bb43a2826f0daa 0x1d063ac87410fca) (w 0x45c068800b00dd 0x17423a2c5cd0226 0x9ec36b84f589ea 0x142c36984ff0dda)) (q (w 0x1bb213dc6990dd6 0x142c369826f09fe 0xe1a13dc27b0daa 0x152c377475988fa) (w 0x1bb23b0c27b0ebb 0x173c1e247b98a8e 0x1fd607c81128fb3 0x1224297852b0dd9))) (q (q (w 0x20061ee86e08a57 0x205614982e301e6 0x30c2ae80f71001 0x1d0436e88150bea) (w 0x1b5c17a82f304f6 0x46408b809f0ec2 0x205407c8800902b 0x140c08b86df0a0a)) (q (w 0x1d4240ac7410dba 0x2054376475184f6 0x6542cf47518ea2 0x9741dc81750326) (w 0x16642d28417100e 0xdbc04081938b96 0x2416782350cc2 0x19f436980170186)))) (q (q (q (w 0x111c36a85050aba 0x1b8407c80f701e6 0x10e4207840707ba 0x118428d8463060e) (w 0x138c37386e508be 0x1a5c29781e7094a 0x18a429886e90db2 0x1bac324828b0466)) (q (w 0x27c05386d70d32 0x1d0436e87b901a6 0x1d443b0827b0dde 0xce20cac1170232) (w 0x11cc123830502ea 0x118c14c85991136 0x204260853c82eb 0x103c19b81750c32))) (q (q (w 0x1b9c3728461063e 0x14bc0f384a509c6 0x8d416784410dda 0xa8c0a7826f0a3e) (w 0x198436a867d0dc2 0x31c20d80ef01ee 0x1b7c3f680cb0b6e 0x45c05380d3032a)) (q (w 0x1ba436c86970232 0x14c429587410dba 0x8cc314827b0dde 0x1bac3a886490516) (w 0x5d63b086d70d32 0x6563a083dd0db9 0x111c12ec03f0365 0x64a19bc3d707b2)))))) (q (q (q (q (q (w 0x2dc32480810516 0xe04330881d077a 0xea4230840f085e 0x1b6434b86eb06de) (w 0x8d429886990dd2 0x64e16786e708c6 0xef60d9888d0011 0x3cc1de81930cf9)) (q (w 0x5c02e86290b8e 0x34c01d80ed0aba 0x1b9418386eb066e 0x3cc3ef41938dba) (w 0xe1c0c986d4877b 0x9ec377874103ce 0x1414369850102ea 0x65437087610dae))) (q (q (w 0xe2c0f381b282eb 0xf4c22f83d7008e 0x5d428d86e68327 0x1d040c9843903ce) (w 0x1bbc3dc81950dc2 0x24037417584f6 0x64e1d983a9001e 0x1bba0cac03d10d1)) (q (w 0x1b7c281827b0f72 0x1534376417582ea 0x105e07c83d684f7 0x106e0ba854d0dc5) (w 0x1bb412dc4ff04b5 0x5d60ba86e30836 0x1b8a20dc0f907b1 0x3bc08b447384b6)))) (q (q (q (w 0x44c01d81188a57 0x96e12d827a8b4b 0x11da13dc0450351 0x1d5437645b78fa2) (w 0xeb427745cb8a0a 0x18a61fb86de8c33 0x1b4c14086ed0a06 0x1ba60ba863f0b96)) (q (w 0x1bb437487e50db9 0x18fc2e586d30502 0xe7422c417582ea 0x117a2e5c4470503) (w 0x58c12a46e9875a 0x8d4121474182c2 0x1d5616282568ea3 0x1d2a3b0c5030e85))) (q (q (w 0x141437a47b988ba 0x1d7c2a487b88fa3 0x1fb6204840b09fe 0x128e25984a30365) (w 0x1d0a259c0a105ed 0x12ca403c50307b6 0x15343dc44b38196 0x1fb43ad84090816)) (q (w 0x1fb62a3875e8f73 0x1d2a40ac3ad08b1 0x153c39348198a9a 0x206e1d6873e8e4f) (w 0x2403dc07b0279 0x4f63ab82f70252 0x1f2422d83a50011 0x4f222dc0f30892))))) (q (q (q (q (w 0xbdc22d81290186 0xbda09ec5cb0eae 0xe8422dc0130012 0x13362668242903f) (w 0x4b414a829705dd 0x286050813b025b 0x1cfc09dc4470e21 0x241ef83f50e8e)) (q (w 0x1d5c17b812d085e 0xa5e05b8242825b 0x4b4051c0a30225 0x28640c87430142) (w 0x4b63a585530ebd 0x4641f480610e7d 0x28425980a305ee 0x4b22a9c7b90e4e))) (q (q (w 0x3cc09485090856 0xbdc2a987470b9a 0x1c9c05084b30146 0x10a43f640a18f72) (w 0x4b615d853e8147 0x154e17f82fb0c09 0x4f42e588970025 0xfc41fa874b0e7e)) (q (w 0x4f605087b90eae 0x1d0a1f8c5090fd9 0x4a09ec3f1027a 0xc5423082f7073a) (w 0x1d2c25983cb061e 0xfa41f287430e7e 0x207a259c75707be 0xf7c3a146058752)))) (q (q (q (w 0x4f425987468e23 0x1d0a050c0a10f72 0x1a9c35f413d8a22 0xfc41fc87428967) (w 0x20f2050c0a10c8e 0x117a35fc2ff05f2 0x15842f747b98746 0x28427f875a903f)) (q (w 0xf5c1c883d8906b 0x1f3c2ca8242909b 0x36413682568f9f 0x2dc266484f846a) (w 0x154a266c2f905fa 0x181242dc5230926 0x17cc2a946058eae 0x12bc20287530db2))) (q (q (w 0x141437a823503ce 0x14bc244851f0a62 0x1d6c38782ff05fa 0x28641a875f0142) (w 0x1a041f584490e8d 0x63c2fd85ab0aae 0x1cfc36c807f0aa6 0x155e28f84ad095e)) (q (w 0x14ba202c2350809 0x79c3a945578aae 0xb3c42745578aae 0x20d6244852e8bf7) (w 0x11e1e9804707ad 0x1c3c05084890aae 0x1d2c1f987608aaf 0x12bc36c45578aae))))))))) (q (q (q (q (q (q (q (q (w 0x1640c984608ec3 0x3c217811700ae 0x1d5c22484470252 0x213e20580f70016) (w 0x1d2c1f784ad0e7d 0x140c0238743109e 0x155e05085570c8e 0x3c07f833107a9)) (q (w 0x2c218842d0252 0xcc626c85a881ff 0x3dc08b803f07b1 0x155e2ab852e87ab) (w 0x140c28081950d41 0x65600184a1065a 0x1cfc28183dd0e85 0x155c3a380a1032a))) (q (q (w 0xe341d4800e832b 0x1a8622e84610816 0x3c094844b1145 0xf743a184270856) (w 0x1d2c00587570812 0x10243ab86a08813 0x1cfa204c7470e96 0x2842ab84090fca)) (q (w 0x191c02c852a8813 0x155c3a380a107ce 0x20d42a943e78812 0x10ec1e785d70bee) (w 0x149407282fb05fa 0x10ec3eb86d88877 0x155c3a383e70d02 0x10240ca87530e1e)))) (q (q (q (w 0x6541f1873e832b 0x65620485570e8e 0x1d6a1f1c2a30485 0x1c421f3c1950a9a) (w 0x10260ca875b0a12 0x4a620584490251 0x51e0a3833104ad 0x10c414a83790a7d)) (q (w 0x111c094812f001e 0x2c3ab840b0892 0x1d5c07f845c8253 0x10243a381291026) (w 0x1fb41f3874b0142 0x1812050c1950eb6 0xfd409e40ff801e 0x4a43f5873e8253))) (q (q (w 0x4f6007845a825f 0xddc1d0875701fd 0x1a0407283ce81ff 0xbec2e3844b0e8e) (w 0x4f20cac43905fa 0x65422f413d8eae 0x206a0cac0ff027a 0x101c3a1845f07ea)) (q (w 0x12742724295883a 0xfa425f87530e7e 0x17dc3a384670aa6 0x175c2e383950f76) (w 0xbe40ca813d0ba6 0x117c24a851905fe 0x1fb20cac29501fe 0x1c3c0978195085a))))) (q (q (q (q (w 0x17fa0cac74f0db2 0x191c03583570e9a 0x12c4051874307f2 0x4a439f4295875a) (w 0x4a60978195052a 0x4a2097c0610b59 0x111c09e41298a1e 0xa8c26641958886)) (q (w 0x10bc3af8667052b 0x4f217dc40f085a 0xbec3f6841f0b76 0x28c3a183df0e8e) (w 0x1cfa051c26f046a 0x1d0c09e83f5073a 0xbee1bb8429083e 0x199c1ce84210279))) (q (q (w 0x103c1fa82950e7e 0xa5617d875f06ee 0xa543a1841d01fd 0x28e13782350146) (w 0x1bd405180a10819 0x4f2050c70f0252 0x1bd405180a10502 0xfd439f870f0252)) (q (w 0x1d1c0ca83f10e86 0x2861f8874307be 0x4a437a80a308c1 0x1cfc05083a50e1e) (w 0x2861f8874307ea 0x17cc3dd88430fa1 0x1cfc3a786d910b6 0x14bc3f284a5095e)))) (q (q (q (w 0xbfc17c81e70ea6 0x2843ad80a38e1e 0x3fe257852e8143 0x28c3ad80a11031) (w 0x28e0d684b48143 0xd5a094c1b307a5 0x13d43f6413d875a 0x1c9c05087570d52)) (q (w 0xa0602c8116832b 0x14043ad429581ea 0x201c3ad42fb832a 0x101c22842ff8a9a) (w 0x28407c82648663 0x6cc3eb81a886f3 0xf641c88875105e 0x82405080f907ae))) (q (q (w 0x1d1c2a6875b06f2 0x28407c826705fe 0x1d6217fc2ff0e8e 0x111c43a852f0946) (w 0xbfc3a583d707b2 0x1cfa1bcc0a101f2 0xf1420783dd0696 0x1d821a5c2f905fa)) (q (w 0xf9e244874f0d7e 0x1cfa1a5c86b0695 0xf12191c32307ba 0xbe417e80b70832) (w 0xbe4191866685f3 0xd2c07a80eb05ee 0x1d7c1f385ed0b9e 0x28417f874b09fe)))))) (q (q (q (q (q (w 0x1bd41bc874705f6 0x14bc28187430a0a 0xbdc0ca875a85ef 0xbde01f841a832b) (w 0x14ba17cc35f08a1 0x1ac08b42fb8942 0x1e441ee878285fb 0xdfc14242ff8ee6)) (q (w 0x15ba191c34d0d4e 0x1dfc00780090026 0x89e10f82268697 0xd5c1c9803f035d) (w 0xf24142403f869a 0x4c2be4357805e 0xde632c8009001e 0xe4e1ce83a5001d))) (q (q (w 0x98402080f10109 0x940e440418086 0x152c3674043805a 0xf262b28386810b) (w 0x1b2a1f3c1030ff1 0x102628283f18a8e 0x5940af830708d5 0x10362a686ca82cb)) (q (w 0x1026204850b0d9d 0x57221dc2f7022d 0x576004800f0026 0xfc2228c5030d61) (w 0x74222dc6b10a06 0x203c0b2417982f2 0x1ab435e86c10632 0x58425684a50936)))) (q (q (q (w 0x14bc36541618912 0x1b2c22d81610a8e 0xa6c40441618a8e 0x119e1ef86ca88b7) (w 0x9041618215108d 0x16242b087410c02 0x9ac0af81630b56 0x119a0afc4090d36)) (q (w 0x58e0b086cf09fe 0x1b3c0b185090d61 0xe34230416182c2 0x125c0b2416388ba) (w 0x21627f808482cb 0x21720afc52302bd 0x1026204869b04fa 0x1a7c20483870c75))) (q (q (w 0x5942f7856102be 0x126c35e86ad0d82 0x14bc24484a5095a 0x21435181610d6a) (w 0x21622880ff0d2e 0x1faa0afc05f0231 0x1b140ae41658862 0x1026042840c82bb)) (q (w 0x21a206c0ed0fb9 0xe3e27384ef071e 0x117a228c4090d71 0x107c0ae44678766) (w 0x114422e85c7085a 0x10d2228c1610d6a 0xea423044958576 0x574266c42d096b))))) (q (q (q (q (w 0x102435c84470886 0x58435a86cf08a2 0x57404283f082bb 0x57614d82f4810b) (w 0xd5a0b0c1950c8d 0x122c100419586fa 0x64e1d081928403 0x187a1abc48f0c41)) (q (w 0xeb40c943f1891e 0x1026231883c8327 0x114630a86250c95 0xa3404e80350b3d) (w 0x6ec122824103fe 0x16242b0883b04b2 0x63c29182350b56 0x78c120452b810a))) (q (q (w 0x16242b0852b0376 0x6ea295c18f046a 0x123c0fe82030ac6 0x7f61f8818f0a46) (w 0x8401a809d0001 0x1efc122846b04b2 0x160c2c088030f76 0x118c12880a1046a)) (q (w 0x63c24781710a46 0x641224021810a 0x28411a85610a56 0xee421f403584a2) (w 0xb44000830d0a66 0x171400d833f06e2 0xd42f7846b08d2 0x840df81bb0066)))) (q (q (q (w 0x20441dd84fd0bfa 0x11dc1c482510142 0x118c291818f091e 0x12e40b8823503fa) (w 0x10fa010c08507e2 0x10fa04ec537077e 0x137c29a830d0bc6 0x2141b8885706b2)) (q (w 0x15541db85b483fb 0x7f429b809d087e 0xcfc1b881e50042 0xd42f7846b08d2) (w 0x12e41c482510142 0x6fc01981bb07e2 0x148c0c7848f08ee 0x11aa019c08508c6))) (q (q (w 0x95204ec245103e 0x97a0fec28d051e 0x10ac23042038f3e 0xc068425f875a) (w 0x8f412c428d8016 0x2f408940e181c2 0x146438b425981da 0x14943c7428f8a2e)) (q (w 0x1e62147c28f0e46 0x151c3cd42d18a8e 0x24009858a861b 0x223219fc635001e) (w 0x39412943598652 0xe8c0044371859e 0x21427943898756 0xeee04288828773))))))) (q (q (q (q (q (q (w 0xce2040c0850101 0x2140c84339810a 0xefe042855a8323 0x2042000c0850001) (w 0x214041443f810a 0x12e604288368107 0x8720e9c08503a5 0x30c4024085810a)) (q (w 0x5c4370421d8176 0x21c27444df8f0e 0x7cc0f684e889e7 0xaae15582f489d3) (w 0x72a27ec1710489 0x223a013c1cf004e 0x2b433645178802 0x5a442a452b8166))) (q (q (w 0x14d614e82968a67 0x170c3b283f50ee9 0x154e1fa876e8a6f 0xc541e58025069d) (w 0x9b406e82568aab 0x1e7a06ec2350a4a 0x140c3bf45578a02 0x158e11986348ab7)) (q (w 0x1eb22b2c2310dd5 0xda2c5c1e707ea 0x16b6307859f893a 0x12f42c5876f07be) (w 0x1eb41b5836706c2 0xeb427245b583ce 0x177a2ddc4bb097a 0x1dfc28487b103ce)))) (q (q (q (w 0x5c40e145b58b6a 0x171628487c68b87 0x1dfa2e9c5eb0e91 0x177e28885d787be) (w 0x3dc08b80590aa5 0x177c30782590a82 0x14443bf85050f5a 0xdac1b383610ba6)) (q (w 0x31c2eb45d385d2 0xa8c07b86750f1a 0x141c02587b1022e 0x161c3cf82430382) (w 0x168c2d381711006 0x8d40c782550faa 0x9fc2d280a70a2a 0xfa43c645d78922))) (q (q (w 0x3d43b7811705ee 0xb0c2eb8721052a 0x16d43d282150aca 0x99a17bc5d30e0e) (w 0x27c08c45d781d6 0x704025809f822e 0x63c41d85a70b0e 0x9fc24885d70e42)) (q (w 0x150411886eb0352 0x76c10a851505ee 0x1c1c2da87a50586 0x16840e0427f8ba6) (w 0x9ac0c7883b05ef 0x85402581c70dd6 0x95a28ac5230912 0x8d4135818f05ee))))) (q (q (q (q (w 0x1f4c12242f78a46 0x3bc17145a184ae 0x145408b809f0a82 0xb0c0ee81db04a2) (w 0x174c38385b50f4a 0x77613f87ad0a5e 0x175e07580f50a81 0x99c01e81c70351)) (q (w 0x77439085d7022e 0x76c13f87ad0a5e 0xf7444e41c78b6a 0x1dfa0eec5030efe) (w 0x9fe3d683df0b8a 0x14bc13f41dd83ba 0x173407c878d03ba 0x13fc3d841dd838e))) (q (q (w 0x141c1f187b084ff 0x29c061879f0cea 0x14540dd811902e2 0x200c0c782150912) (w 0x95c2d385870b46 0x34c291823504d6 0xbc23643e38b9a 0x5ac0b881190f3e)) (q (w 0x124417b81bb0096 0x161c1f1852f0f5a 0x9ac0c782570b4e 0x8d429182310dd6) (w 0x173406981dd0e42 0xb0c25d8215038e 0x174c38385b50f4a 0x63c4188244838f)))) (q (q (q (w 0x1f1a0eec23504d6 0x63c41d42f78a0e 0x5060c7814087c7 0xde428483f90efd) (w 0xd9c1b581c70a2b 0x11a22e2c7c706c2 0x200c3dd82490a76 0x5c405981c30b06)) (q (w 0x140c383877f04fa 0xcfc375804f0a0a 0xde410a82330462 0xd841b3836b038e) (w 0x1ec42da87a508c6 0x71e2e287ad09fe 0x1e940e3848f0ac9 0x17143d685570b6a))) (q (q (w 0x63c1318720838f 0xbdc3d6433f830e 0x3dc2a042f78a02 0x1e7a29dc09f022e) (w 0x32c29d42f785ee 0xb3c12945418232 0x1a443908861031e 0x155e06980f301f2)) (q (w 0x706247833f0381 0x158e375804f0ac5 0x1c84383817103b9 0x14ec07c80a70192) (w 0x158c32c81170232 0x1bac24782150096 0x5c412441dd85ee 0xa6c20180a70e0e)))))) (q (q (q (q (q (w 0x76c2ab82ef0226 0x151c3d8851500fe 0x160c2c088030f7e 0x1e5c03f81dd0382) (w 0x1bac0e382150a9a 0xd841b3836b0c1e 0x820e0c2f70a4e 0xf8c12082c903d2)) (q (w 0x1efc401851b046a 0x1eec2348581101a 0x123c23181710b06 0x98c13d82648043) (w 0x76c010872103bb 0xbdc375846f038e 0x7a419f81ba83d3 0x123c0e3821502e2))) (q (q (w 0x141438386eb05ee 0x6a20f4c1c10f5a 0x3e413083d90092 0x9f413586590e42) (w 0x1c1a13dc6eb03b6 0x1eb40f4827b0a0a 0xd9c1b0860f0382 0x70623781c706d6)) (q (w 0x7720f4c5490f61 0x71e23781c703b6 0x14143d685df0381 0x9ee06581188383) (w 0x9ac0ddc0210375 0x5c40e38721031e 0x123c10a81c10e0e 0x70611886eb05ee)))) (q (q (q (w 0x10041f685ad0edd 0xdac1b38361097a 0x70417d87a4838f 0x1dbc1fb855a85ef) (w 0x1e940e387ad05ee 0x126c3d241c78382 0xde217bc52f0382 0xd841b3836b038e)) (q (w 0xcfe2a687ac838f 0x5d21b0c49d0edd 0x32c3bf436b80fe 0x27c3d6830307be) (w 0x1b241a384a10232 0x16ec1b382790f1a 0xd9c13c81c10f4a 0x140c3d64403838e))) (q (q (w 0x100c3cb83e50943 0xbec3d643e58f1a 0x1e941f2877f07be 0xd9c13c878d0382) (w 0xd9e21b845c84f3 0x117c0d384e30901 0xfec181879700be 0x1eb437b80f901da)) (q (w 0x12f428181190226 0x1dbc0e381db0d92 0x7043d282790652 0x9405f830287cb) (w 0x71c36483e50a82 0x162c3bf43e584f2 0x9e4194876f07ca 0x1e3213cc1c10f4a))))) (q (q (q (q (w 0xcb43b7833307ba 0xf960e087a504f2 0x1dfc201c3e90941 0xcb43c6876f07ca) (w 0x7043d282790666 0x1dbc24e847e84f3 0x7043d284bd0806 0x1140d3432d84f2)) (q (w 0x11fc1ec81c501f2 0x12f4196878d090e 0x7043d281c703b6 0x1142c641c584f2) (w 0x1eb41fa8360808b 0x7143bf847f05ee 0x12f40e087a504f2 0x7042a787388383))) (q (q (w 0x1eb42a5827e838b 0x7060e08739038a 0x123c0c781710375 0x8dc11c81908377) (w 0x71e0238128838b 0x224a0edc3070811 0x70427340498092 0x7a211bc4bb097a)) (q (w 0x126c11b41e989fe 0x196420d878c8473 0xfdc18e831f0e42 0x144424834306ae) (w 0x10240b886350bda 0xc1c375839b0766 0x12f444e84af09d6 0x8dc24481c10976)))) (q (q (q (w 0x141438382390f4a 0x7a43cb85030efe 0x7a4252879e83d3 0x15243cb41e9846e) (w 0x8dc0f484af06d6 0x3cc1eb41e984fe 0x8e60b88240846f 0x11aa13cc1e9067d)) (q (w 0xefa0b9c1730616 0x45a0c6c4b9031a 0xa41e5427f866e 0x13ac1d685528053) (w 0x1eb40e084bb097a 0x1f1c284877f03d2 0x7060f487ad0f2e 0x7020f4c3b309d5))) (q (q (w 0xd40df41c184f2 0x16ba01ac17108c6 0xd320e9c2a703a6 0x15d213cc49d075a) (w 0x5a40ef42a780b2 0x99413382d305ae 0x6400f42f78382 0x9362a7824c803f)) (q (w 0xd3210bc2170971 0x85a196c3ad094e 0x141c3c942178432 0xcfe0c884748433) (w 0x21c21b0c18f08f1 0x3d42ba43e585b2 0x77e0e081de8807 0xb5218dc1c10635)))))))) (q (q (q (q (q (q (q (w 0x70442842d58382 0x11ae0e088588837 0x22820f8c1c103e1 0x7042b344758382) (w 0x121e0e085d088f3 0xab2250c1c10bd1 0x70400442ad8382 0x12ee0e085dc8013)) (q (w 0x3a115c1c10455 0x704009400f8382 0x64e0e081928027 0x13d225ec1c10c91) (w 0x70442244e38382 0x14560e0860689eb 0xe4a113c1c1044d 0x7041c443938382))) (q (q (w 0xaae0e082aa8713 0x16120e0c1c10a65 0x3c408945338012 0x2400985788a77) (w 0x154e00985748a83 0xe941ce83930012 0x4c007857a8727 0x12c409e45578012)) (q (w 0x3c299455b80d6 0x15722b1c0130a67 0x11a22b2c0090026 0x3c2a9456788c6) (w 0x1ac2dc45538012 0x18e405b86408b17 0xb740ef458d9096 0x3c00a42dd85be)))) (q (q (q (w 0x1c9216fc0090026 0x3c2b244038806 0x150600785408acb 0x16b616b82d303bd) (w 0x7240e784a90309 0x111422585628953 0x16d616e82648b5f 0x21a2dcc54d0ca1)) (q (w 0x138c3d745bb873e 0x153c39b86c70a8e 0x2bc32d45c58e3e 0x152c3d940af8cee) (w 0xe94189834e8ba3 0x3a407788048ba7 0x3be26e848081d3 0x11822ebc4210b21))) (q (q (w 0x112c2c845dd8766 0x108421780128bbf 0x162c1d6831a8bc7 0x10bc2eb458b8ab6) (w 0x1324188846c8baf 0x10842f1853288db 0x107c21685628843 0x14ce1d285908993)) (q (w 0x13ba2f1c5490f31 0x200c29a45e9874e 0x152c2a487308a6b 0x14d629a85a28bdb) (w 0x17ce20f842d0b21 0x117438e841f0b21 0x1d522fec7711132 0x1dc22ffc23504d2))))) (q (q (q (q (w 0x1642300c7991132 0x1e62302c71d088a 0x180430245fd8bfa 0x17f63cc87710bfa) (w 0x8c426785ad05d9 0x181e40680328c0b 0x91404e85950616 0x8d40b884630042)) (q (w 0x12943ce461584d6 0x129438d461f8936 0x17942c486068c43 0x118c0b884690bde) (w 0x12ac2974469846a 0x181e13e81748957 0x189613187e903b9 0x1be2241c4db0905))) (q (q (w 0x136c27646358fca 0xbc409284bc8c77 0x105433b412585aa 0x16602c880485ab) (w 0x73a178c5ad04c5 0xca0e6c1cd044e 0x1eec2c385f702e6 0x5c423185a30b4e)) (q (w 0xb4c0e64173846a 0xb6434941cd84c6 0x24007856c844f 0xc9c24146478026) (w 0x192613787508907 0x1dc231dc39f0c75 0x16232cc49b093a 0x5cc1f1405980c2)))) (q (q (q (w 0x159e24785668ccf 0x90230ac48f0c29 0x30c03b416d82da 0x906253846c80ef) (w 0x1022236c49d0905 0x14940704409891e 0x120e28f85fe81c3 0x5020edc49703b5)) (q (w 0x148c1f1414184ea 0x6ee13581ba84eb 0x821b0c52306c1 0x9ac0b9402184d6) (w 0xf8e247846882e7 0x20a019c1710065 0x9ac13a4083829e 0x5ce247817284eb))) (q (q (w 0x161c019c26b0065 0xb3c3e24469901a 0x22642ab871d0d1e 0x185412285950f7e) (w 0x177a122c23502e2 0x15443cc45df888a 0xe941ce80088bff 0x101c1cb8590873b)) (q (w 0x119c2ee80990c02 0x85410d863700ce 0xb1c3d081710fc6 0x1a4c14e81510a0e) (w 0xeb40b285fd0cee 0xdac37687710cb6 0xf6c1f087090f32 0x54628584ff07ba)))))) (q (q (q (q (q (w 0x11b431d8205034d 0x6da1d2c08f093a 0x138c39183a5048a 0x1b343f5841f0be6) (w 0x196c1b586ed0ee2 0xf6c3cc81510e76 0x54627f83dd07c2 0x65608c8195069d)) (q (w 0x1e620a8c1510fed 0x196c3b881510b16 0x13fc1ee83e107b6 0xf6c1ee876682a3) (w 0x13fc1ed8798848b 0x19ac05b86f888cf 0xf740b287708bfb 0x54438480b70cee))) (q (q (w 0x54628584ff08ce 0x118422e83a90bbd 0x18061ef815088cf 0x19d620f844508b9) (w 0x15ba340c7e10f29 0x8ac04b468f8a06 0x107c216834a8457 0x1a5e1c680988d23)) (q (w 0x72c01381f30309 0x108c2198590804f 0x81e10381de8847 0x10ce118860509dd) (w 0x20ea0dcc3ed0371 0x15fa166c2cd0312 0x182a302c0bf0196 0x165c12440e781ce)))) (q (q (q (w 0x12c05381c30b2f 0x8e2305c1170226 0x824156469b846a 0xca34fc2f305ea) (w 0x161c2fb84fd016a 0x8d42d185a71006 0x131c01346a184d6 0x9e24f81c109ce)) (q (w 0x7060ea81d705c5 0x13f2263c26b02e9 0x17bc2c48561003e 0x123c0b883e30ace) (w 0xefa1f1c18f046a 0xb2425c8085009a 0x38407382cd03ca 0x1a841f1883b037e))) (q (q (w 0x63c01081bb091e 0x94405082350a4a 0x207c124404d82e2 0x39e1ca84ea81c3) (w 0x192a18cc18f0631 0x37225cc3ed07d2 0x21c27540dd90de 0x1ddc2a685728a4b)) (q (w 0x1cb2351c5090c02 0x14dc3c046a98a9e 0x13fc3008509079a 0x16240c780348d5b) (w 0x1a441d2877a806b 0x59433687eb009a 0x1ab43be83ed0c9a 0x94417286a306d6))))) (q (q (q (q (w 0x142430086df0ef2 0x18042b986010fe6 0x1c5435984e2809b 0x1362848601009a) (w 0x1321d2c2250559 0x180428486a90a0e 0x1932026c6010ae6 0x1804284858b07da)) (q (w 0x15cc02686a30d5a 0x127431d404d8c02 0xe7c1d380088b13 0x1a8e07c87dc8c77) (w 0xf6402483910945 0x3e429783c907ae 0x1eaa024c0f904ce 0x12638f80490b8a))) (q (q (w 0xfe43d785090ef9 0x1f943b644a38a8e 0x1eac281877d07ee 0x11fa251c6570946) (w 0x12425144db89b6 0x15243bb40498f16 0x13a22e2c7830947 0x7541ad83a7010e)) (q (w 0x6260c4818c874f 0x106412188250a79 0x17ea0c6c2a3016e 0xaa425e44e98a3e) (w 0x4ce09984750942 0x192a23ac54f0e5d 0x1e3a250c3f907ea 0x14d424145fb89fe)))) (q (q (q (w 0x9a6391823504d2 0x14fa241c41f08b9 0x120a29ac4cf0572 0x5442b944838886) (w 0x1adc27141518f1e 0x1aca32bc04d0906 0x111c2ea46a98a12 0x1ab635484e28bab)) (q (w 0x1dc2358c0fd05ed 0xf041fc86b58a2e 0x18041fc85fa8d73 0x17ee35686010c9e) (w 0x13fc35c813b0be5 0x164235ec6ad0bf6 0x195c35e85cb1132 0x17ec27f86ad0d72))) (q (q (w 0x1ab22e5c4ff0cb6 0x1ab235ec5cb0942 0x9e22e5c5cb07f2 0x242ab83010a2a) (w 0x1af2356c00f0026 0x4ec1bc46bf9132 0x17ec35e85cb0d7e 0x5fc35b43798cae)) (q (w 0xde61bc84e3009a 0x172e068806f0231 0x3b42e585c70011 0x10c4216874501ee) (w 0x2dc30a45cb883e 0x161400a857b0ad2 0x3b407b855d0af2 0x11841d4834a8af7))))))) (q (q (q (q (q (q (w 0xd2e22e844302c6 0x17ee1fa83a90c8d 0x17ea32bc3f50c8d 0xea42c845fb82c6) (w 0x58c23084ff0bf6 0xd2c2fdc45d0886 0xc0c1e945cb8b96 0xe24007801306da)) (q (w 0x107c21683a308ae 0x111c32b85f28713 0x107c21684ff08be 0xf041c485ca8747) (w 0xe262fd83a30bf6 0x1a4422387b90b95 0xd2a1d1c3890852 0xd2e1c483a30a12))) (q (q (w 0xd2a1c4c4470f71 0x16f4009434b8a16 0xa34068810d0366 0x142c28484a9004e) (w 0x208c43681d903aa 0xd2c10f82f30422 0x200c3244027899a 0x95c2b785a3016e)) (q (w 0x147c1378509046a 0x15e440280150b0a 0x44c2d280d301da 0x142c27f8379004e) (w 0xb0c17a829b1046 0x561a5821f05e6 0x21b400a804302bd 0x1f9a00ac34b043e)))) (q (q (q (w 0x54266836d055a 0x562e3834b0906 0x158c35082cf1075 0x142c101818f0cf6) (w 0xb7c1b585650892 0x162c374832d0d5a 0x145428c830102ca 0x4c2c8800f0a82)) (q (w 0x226409d836d0012 0xde427f8483002a 0xf642248104802b 0x145400a837907a6) (w 0x4ec00740278906 0xdb2013c483004e 0x226424180270276 0x120c0098009004f))) (q (q (w 0x1343fd40438276 0x40c07e830081a3 0x4361ff85e0820b 0x15c20b6c2a102d9) (w 0x153c2b842a18a96 0xc0627f878285bf 0xcb627f854b0f05 0x86c02882e70385)) (q (w 0x135c1dd82908387 0xb6c182818b0322 0x166c40685c908ee 0xa8c29882390b2a) (w 0x16dc1e7418b88c6 0x7840c584fb038a 0x77405482c30b5a 0x1de42fa846302e2))))) (q (q (q (q (w 0x129436f84870546 0x3fc1b5866d0912 0x1df43a184f50a5e 0x5c29080d30d66) (w 0x1cb407580f50ade 0xcb43f28763063e 0x1bec29c81e70ef6 0x3e43ba84410a0a)) (q (w 0xc0425180f10d0e 0x82402281a88153 0x11607f826504ce 0x13ca054c1e70152) (w 0x3720c5c35b06ea 0x5a424240dd846a 0x1bf20c8c6b70652 0x9c36841c5809a))) (q (q (w 0x153c2a386bb0d4a 0x9e00380110a9a 0x3400380110541 0x86c27f86d08437) (w 0xa4631683188437 0x1b32173c7e50d5d 0x1c16f421b8436 0xa0a180c011001a)) (q (w 0xc0410d4305809a 0xc062a686ba8437 0x9d2013c0270d5d 0xfec0134319859e) (w 0x1342bb80150d76 0x18f400680070022 0x6ca013c2830436 0x29c08c431f8716)))) (q (q (q (w 0x5c40258341013a 0x63c231802109e2 0x12942ae84c70ad2 0x12243f2856d095e) (w 0x3400380110a5e 0x9c366863d046a 0x441ee868e804f 0x5fc35b800d000e)) (q (w 0x1c2bc82e70c7a 0x2012173c011001a 0x5fc35b82e7060a 0x1c00880270af2) (w 0x1a72013c63d001a 0xa0c2e042e78a16 0x9e013869d05ce 0x166a173c26f0f85))) (q (q (w 0xc1611a859508d2 0x1172196c42b0795 0x107422e434186ee 0xdb21d1c4430697) (w 0x202a1ddc427083a 0x151c2ba43fb81e6 0x11de221804688d3 0x128e3c086010ba1)) (q (w 0x15da254c04d0f65 0x15da26bc0bd0192 0x15da278c0eb01ea 0x136a02ac05d00aa) (w 0x7cc1c7405d865e 0xf5a0f6c1d503da 0x118c04e432f889a 0x13ce21384b4871f)))))) (q (w 0x148605682a30491 0xe3a2aec4a50a5d 0x110c1eb438f82e2 0x15be19482788ad3) (w 0x17a2196c0c70659 0x3b41ec457789a2 0x145419280088af3 0xa2b))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1139534415212847257),(15,89464347826474012186419205),(16,10957829906074121445417),(17,62871669684270893469147278),(19,10939588632),(20,990909025943101573),(24,108312969494662),(25,7261835529744121302002566739337220),(26,71951726636971403119225102427339792425),(27,1071984270166909129),(31,72241878047169870420320452),(32,7600914342913118437519),(33,9335065929424383320257),(34,1121522763334623382),(35,14899929223),(36,7181353014),(38,2072663),(42,7895895594564756512854),(44,9150490368207477612664),(46,127558852731087),(59,8117414155484079988869),(61,544759511306613043529272934533),(63,15099961385),(64,38365811920806453636391324482660539411576364630033),(65,389300641935232441916208542080267184160785),(66,32038895664264827462058000),(67,131407076245678),(71,1040455222470844551),(72,860283745827127432),(73,7674534665130284777605),(78,2109620692288900960889202582781972),(79,10268860552),(80,1491011),(81,9150634525732254580777),(84,1121512867729973332),(85,136352327770232),(87,9150287705672744869909),(104,136347495702615),(110,215420307399721715249061240852),(112,13171245515396144726036),(115,1062972121566273712),(116,9150301217023463555192),(119,127558852403366),(127,2039977),(130,7932987261437885997188),(131,963870386419851397),(134,136353669718041),(145,968373436358566035),(146,7121289983750705504413),(148,8486502191234996043910),(150,1139540462862344349),(151,1031448023216103557),(153,106115020112031),(155,9298185943824139460677),(157,123709488226505),(158,1044958822098567304),(160,93695551328666361425813529),(163,19608019637851744244579809760379093014),(164,215420307399721715249061290004),(165,7010478902823754031246),(168,139104865665144),(174,12953452605),(175,92919001415813),(176,548888),(177,15101296847),(178,139103322054813),(179,981897982156210240),(182,93091900048575593386975273),(183,1116976274297233449),(185,93997782959226897801060393),(186,11274756136),(188,8560081978854747472005),(191,118209782243481),(192,810742502202318980),(193,1026918033095172228),(194,1026919682631049348),(196,2150098843603716459575852614696964),(197,71335183682453949998563502),(198,309521886043722871594081992733),(200,1044962120633180246),(201,1013429776952918153),(202,68916926115773679280529544),(210,127005875159175),(211,819750800968704134),(212,1035923583082487942),(213,1035927981531652230),(215,1035945575865442438),(216,1116992766971650089),(217,1035941177416278150),(218,2535603289261842429467073706270749),(219,139104864895076),(220,136352864329753),(221,3800484172986658979881),(222,9187527986382419697716),(224,105015575683230),(225,17281444722055918590855415388765945873),(226,139102583685172),(227,1035949974515990728),(230,8560158545545971155080),(233,307041168638452088749129302044),(237,107598198429891477224464425),(238,1035932380182200488),(239,102266259734690),(243,2040039),(244,1071986468787191953),(246,127558785278117),(248,9298230997419579539660),(254,93696104726487173115076646),(256,13208413748962578186278),(257,1026940575633997924),(259,860289795288826018),(261,16710639668),(267,14610298719827592028177),(268,139103254118496),(269,1573027),(270,9150292209824074612856),(275,9150454360303662465054),(277,62871263900931769836355724),(283,122060220391577),(284,93091014622876103306788905),(288,125907840344228),(290,123158724796501),(294,16913006713),(297,11437260579666835849238),(300,118209647943827),(301,11275083816),(302,1035941177416278153),(303,123709353959581),(308,614073270037942501373718536214),(312,1121495268966432793),(314,11437445230550093045801),(315,136901277941812),(316,1040455222471213252),(317,117108257128581),(319,8486515702033475117206),(320,110511187476615),(321,16912769145),(322,1026937276964839556),(324,1026932878649892996),(326,954862087519248519),(327,136353804632183),(328,93997782959227998520664105),(330,110513200767111),(331,93090424327065744601137181),(332,3449191),(336,864771401797632125),(338,1135037413527748780),(339,76169742915970285777748092),(341,869291496784019613),(342,1139516821281816738),(347,131407076188334),(350,99517413433477),(357,136897519493157),(358,93696104703966975753576489),(360,136354475253856),(362,9150287688079015387221),(365,108203214782563847118823494),(366,860288145685758111),(367,864771401797632121),(371,93696215663658443332821014),(376,869295344940531874),(379,106115154411670),(380,1008928925903593630),(381,16711999689),(382,110512261243030),(383,1135024768070254716),(384,15033720953),(385,896305396087570564),(386,93393320049403090404974596),(390,138553498476640),(396,11437445226701668032543),(397,123709018398917),(399,1035942826683719814),(400,8486358058452787724441),(401,71637415128354257066598598),(406,1013427027301343385),(407,120410952949910),(408,1008928926910234782),(410,309521885785468468857410125844),(411,8486515702033475092617),(412,33551491928950896100589612),(415,32702415028987521927355516847590045967915260461060),(416,123709958004941),(421,123709958086869),(427,255046175978743031858834210824),(428,1040455223679312073),(430,923326993851793540),(432,108202919607636518030991401),(433,932334193106534532),(435,76170628670473785577144476),(436,986377388634980484),(437,15100870713),(438,119860593524899),(440,11437373169657520111647),(444,139103321989303),(450,1067447680156934276),(451,1035946124077498521),(452,123709488226449),(455,2109625644955752467121274060349460),(457,9298172442926567202940),(462,1013429776953188485),(465,123709756727509),(466,1139516821281841314),(467,8560325190828959309989),(476,389300641935207681905832873525591345864708),(477,1013431426489106595),(478,123709487833241),(479,1787965337157812228),(481,1121496371095347241),(484,1049456922959610009),(490,14429659271),(497,32644797613768524266119209),(498,106115154305177),(499,118209782292615),(504,13208364209366676987945),(509,1013428126947205273),(513,76167972019532010070442038),(514,126035018231857714196570165),(516,13134545706772720951337),(518,1040449724912705683),(520,8412535051706494820393),(523,122060220588185),(525,9298230997419579277484),(528,68010231742057156204273716),(529,9335169515514951745656),(537,626467785250654900348721111202),(538,139101979771037),(541,968374535467483271),(543,1819512527466643500),(551,968387732626989206),(552,900803498021822473),(557,139102985756733),(563,1117016417411260536),(564,1134987379439861881),(565,869298644079460514),(566,127007486189734),(569,136904231419944),(570,117660630065238),(571,123709756727431),(572,106115154485410),(573,3383583),(574,1049465721200238742),(577,139103322202327),(579,106115490046114),(586,139101979811997),(592,109961364316245),(593,1117009263874203713),(596,136347764326487),(597,16711983305),(601,70126110207823587592184006),(602,15101296845),(604,109961364316247),(605,869298094457766033),(606,106115355779234),(610,3481873),(611,92362802389045),(612,9335065932723052249140),(614,16980385997),(617,3514649),(619,7896021699202881994838),(620,3514655),(621,127558852665542),(623,8412679160296561352741),(625,139101174423714),(628,1396146124611641369),(632,7896030706402270937174),(633,15101239501),(634,106115154329757),(638,93091014604860055328464916),(650,8043748802220925706402),(651,136353669521433),(656,93091900048575592447320089),(658,8707899145068238733486),(661,954848886466486293),(665,74961702832839809687953528),(666,139102986444973),(667,117661972889721),(669,100615985504404),(672,981897982156128310),(681,1135026966690889852),(682,8117526773515532419205),(683,1035947774888738918),(684,128150748948012475185659933),(685,1013420430231675033),(686,2040037),(687,3514653),(688,3547445),(689,981897982156111924),(690,981897982156013608),(691,13134568225872583925796),(692,123709756727446),(693,3449113),(694,900800198816596040),(695,1040455223410761924),(696,864771401797632064),(697,16979525716),(698,1134987379439861884),(699,1044947826982125741),(700,118210788794515),(701,313097664926311985855952108219910967033941),(702,684627416702812184),(703,1008886589873487968),(706,810728206269186100),(707,3481897),(708,127007486189744),(709,123708548391065),(710,810733705034899477),(711,1032473428561865710277509947433),(712,1117012568181407864),(713,127008492937417),(715,10957636226550998532116),(716,3449141),(719,130857387614409),(720,2393477854722759352351050097147924),(725,3547447),(726,869299743725289634),(727,8302039248048468779060),(728,127241508693904909555367944),(729,9150409303414520447096),(730,824253300681728150),(732,123155503849496),(733,1076486768806142126),(735,3481929),(737,732891939054749636707565772808),(738,138553499222100),(739,15101255887),(740,3481957),(742,10268885125),(743,3514709),(744,138555109081153),(745,8301958181607116439685),(746,123709823836367),(747,9150598491985956544632),(748,138548666638360),(749,6752319063033396625460),(750,15101296785),(751,9150598493085333971064),(753,136354475253880),(755,8560329699926614810760),(757,103366240837765),(758,15033958525),(760,138552827387990),(761,9335169517714511872120),(762,1135011022027219100),(763,3481959),(764,138552693170260),(766,7379508363184359145493),(767,136354475212865),(768,16979255381),(769,138551887863880),(770,8265100695865148883040),(771,92362802372633),(772,138553901129830),(773,3103580082804776360446322285027364),(774,9150553435095270719608),(775,981902380337037398),(776,869298094457880751),(777,118210990366855),(778,31133566480215799031472148),(779,16644571233),(780,1062977070509400240),(782,3383679),(783,136904834859108),(784,1121524412534521910),(786,8486371573100698853544),(787,1117012568382709880),(788,954855484878553113),(790,2941239),(794,136901277843508),(797,119860794826885),(803,981897982156275784),(812,128108607766600),(815,108202698242201285109932073),(819,19608222563472465505014597166687494185),(820,8560226111637156855941),(826,139103322202271),(832,8486529217774857560160),(833,123709018448029),(839,1121476580557750356),(843,8228180198764080906376),(845,93091014622876103441031209),(847,1139516820409344162),(848,93997782959210404992327709),(849,1040449724912951449),(851,1044949476249747589),(852,16979877972),(853,138551350796352),(854,557138912068617926376649146470),(856,968380035039068307),(858,1117009269243183129),(860,136352864313369),(877,9150566960191495512184),(884,15101313225),(910,123708951306399),(916,1035950524204638342),(934,110513066549381),(942,138549739921448),(986,1008922872884420692),(987,123159665344633),(990,3383639),(991,3383607),(992,3416445),(994,93694961032856553415680031),(996,1013428127551529110),(997,12147720312),(998,1866130252360779871084523250941964),(999,2474746155116483258299711521964052),(1002,36572293687334791633207316),(1004,15827720793143261036564),(1005,138550679904310),(1006,127008023060630),(1007,123709487833238),(1010,2040009),(1011,12953551017),(1013,15101296841),(1015,16711122996),(1016,9150274193224595308596),(1018,118209782161556),(1021,138555109081185),(1022,136902620020788),(1023,109959216431156),(1024,963862684938870824),(1025,3416373),(1026,1116972980930379896),(1030,3383655),(1034,123709958095049),(1035,127005875314838),(1038,129756332302511),(1040,905329639316308104),(1041,139101174366365),(1043,15101173917),(1044,136902620119112),(1045,136903559659604),(1046,110511187476625),(1049,86321931550853),(1052,11363464596172743024676),(1055,3514711),(1056,136899399000088),(1057,107598124629397786098835497),(1062,14430101654),(1065,123709756727453),(1088,1117002666804437077),(1094,123709756727494),(1096,118210789040275),(1100,139103322087625),(1103,703177750965524787600768081940),(1106,123709488234655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675390,get4 s2675390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101c1c683770ac5 0xe8420e8562871b 0x13cc2d7845f08ba 0xef41ee86fc8b4b) (w 0xeb437c85a50df6 0x1bf41ee86348b5f 0x169437d85af114a 0xd7c217807a8b4b)) (q (w 0x84e109808880f7 0x14061807b0841 0x24c1dc862a80f7 0x20742d4808909b2) (w 0xe0c1c08253036a 0x158c0c782cf0cc6 0xe1c22386f100f6 0x5c00187050dea))) (q (q (w 0x1734069852f0912 0x1b4c37985a50cfe 0x1c0c23180ff06d6 0x14c4280870103ce) (w 0x10e43f7840f0416 0x9da03dc407071a 0x4a2049c6fd07ba 0x79c04985c700f6)) (q (w 0xb8a03dc6f90006 0x12b403d40c38526 0x110c049407b8a5e 0x82e25a85628253) (w 0x4a41ee86fd088e 0x9dc03d87e50df2 0x1bea03dc07b08ba 0xa4431a4129837a)))) (q (q (q (w 0x6f603f818f06e2 0x4a629785030251 0x126c256857b04fd 0x1bec03d825101fe) (w 0x10bc280852f084e 0x1bf420384470ac6 0xbf413f42778252 0x1bc407c83c908fa)) (q (w 0x4a437e852f04ee 0x79c0de87028253 0xea42b184430dfa 0x1404380846102c6) (w 0x169433f80ff0da6 0x79c02241298252 0x4a437885db037b 0x3b42c2412980f6))) (q (q (w 0x4a403d83d7008e 0x82a023c6350126 0x1ee24185c70992 0x1bec02382710c81) (w 0x89404340478a06 0x15243f7409389ca 0x62611d81888253 0xd82049c09309dd)) (q (w 0x4041eb420b863a 0x4a609487088477 0x4a437f80470e11 0x4a61cc8212808f) (w 0xd24109c50d0511 0xd4a138c3cb06ea 0xd6c17c42778062 0x1fbc2a6870884ff))))) (q (q (q (q (w 0x1ec37f42898a72 0x17203dc289038a 0xccc1ec405d8932 0xa2607e8266838b) (w 0x11a0f4c23303d1 0x11e03d870b0a8e 0x26a014c0cb0051 0x31c088407b8466)) (q (w 0x103419482768523 0xb8e079811684ef 0x7be14981ef040d 0x972103c5170c99) (w 0x97642683d9068e 0x35606a80d7077d 0x1e3c25c84010ec9 0x18043c740d78372))) (q (q (w 0x32c1b142f98f02 0x6cc1ec42fd817e 0x16421a3c3e7102e 0x5421a4c41d084e) (w 0x3e4278436189fe 0x8de226823686e3 0xf8a06bc10901ad 0x126426d437584d6)) (q (w 0x5a60b4869e871b 0x10ea166c26b0599 0x8d4019439981ea 0x37613680dc8067) (w 0x62a1dfc36d0d59 0x123c1c7418b86fe 0xf8e2918666871f 0x1faa01ac48f0069)))) (q (q (q (w 0x10da1f3c6e9080e 0xc441df442186b6 0x11bc2b7805d06b2 0xea41d0820280bb) (w 0x3b407b857e877f 0x6c00c809c8877 0x8441c81bf060a 0x5c42318235031e)) (q (w 0x4241f0864a8033 0x11241a088a4889b 0xd2e222834a8683 0x117a23ec5030f05) (w 0x45a1bbc45d06ee 0x3fc37744ad84ba 0x12e61fb8772896b 0x170a264c50305fd))) (q (q (w 0xf7423e44db892e 0x22941c5855289cb 0x8de1fd82370682 0x1e441c984e50ee5) (w 0xf743b9438b846e 0xd2c3c182370f22 0x6f21c5c3ad0716 0x18543d4439381e2)) (q (w 0x12d425582fb0f46 0x8dc38580b705fe 0x10bc33c84270f06 0x117c222844b0aa6) (w 0xe4c392838b08c2 0x1ea211bc5270f96 0x108422942fb8936 0xbfe22f8461080e)))))) (q (q (q (q (q (w 0x1f621c5c7e50991 0x103c2ce839389ee 0x8d423084fd013a 0x1c943d181370756) (w 0xf2428082cb0aa6 0x1c2c1c583890ad2 0x1bc08980a7017a 0x1fc0d680050016)) (q (w 0x12242818783096a 0x15d2005c7e50a5e 0x9741ec83330b9a 0x2e1c5800b0a5e) (w 0x1e8c09b835705f5 0x3e428082cb0e4a 0x1fc025800b0716 0x14bc2818783096a))) (q (q (w 0x29c2d0400b8fca 0x8d408b811901a6 0xf24392851f059e 0x1fc0d687ef0596) (w 0x14bc11b8695096a 0x12ca005c38b0016 0xca04ec34d06fa 0x2c401942378bee)) (q (w 0x161c2d1880309fa 0x1972058c5a70bee 0x2e23e800b0972 0x2a12ec31b0279) (w 0x18c0bc400b8fca 0x2c1ef87b282f3 0x32405e85748597 0x5f60be81d085f7)))) (q (q (q (w 0xa9a185c30b0609 0xf6c3cd42a780c2 0x3ac20142cb8596 0xcce24e81ae8637) (w 0x1eca18dc31b0e49 0xfd43b943898a0a 0xf2628887830717 0x1e441e480f70501)) (q (w 0xa0628887830596 0x46412c82a70715 0x14443c182cb0f22 0xa061c4828105f6) (w 0x7320cac4a70329 0x18c33441cd833e 0xbee02585b0854f 0x4bc1d3855b0301))) (q (q (w 0x4be25382410622 0xe120bec06302f9 0xf40d541f983f2 0x44607981108623) (w 0x24404c837b00f9 0x183a03ec1d50446 0x1c742f888990cea 0x58c1d4860e8447)) (q (w 0x10a42f8437b88c2 0x14243c8437b86f6 0xe2629b83858a8e 0x1e221bdc3e706f5) (w 0x1e1c25983e3093a 0x1c5c02382cf0a0e 0xe443c883790a16 0x1b84229854706b6))))) (q (q (q (q (w 0x1ba42c583e7075a 0x1a243ba852d0a52 0xe241c287b70446 0xdec06b422388ea) (w 0x1dd41ff87850a4e 0x88e111864f07f2 0x11a190c32105e5 0x142c023437b88d6)) (q (w 0xad615a8046870b 0x7121c4c3f70ee9 0x8f40c441c581ee 0x8f63f286848313) (w 0xb0c1d980810c5d 0xc8417f80d30b32 0x1d9c03f80450492 0xed422083350a92))) (q (q (w 0xf943b28171047a 0x1ffc29884190546 0x19ac2fe8773070e 0x2a427a84ff0a0a) (w 0x4240b085270a06 0x1b740f3876d0d5e 0x14bc2528769095e 0x8540ae8018808b)) (q (w 0x1fc3fe815d8376 0x1dcc2a4876682c3 0x79c3b5816109fe 0x1da425786dd0912) (w 0x114389852f094a 0x141402340458fca 0x1e44165878282c3 0x13f4185838e847b)))) (q (q (q (w 0x13c04242ff846a 0x12dc0f282cd03fa 0x840588019037e 0x5c424783750376) (w 0x2160c782350a36 0x2c611a80b104e9 0x20a20f2c5010ef1 0x11442083f30fca)) (q (w 0xb363f2864a83fb 0x20a20aac1550215 0x11416687e507c2 0x42c0ad866a8617) (w 0x34c317845110a6 0xd043ef83b30c8e 0x134c2748685114a 0x13f42ca859d0f7e))) (q (q (w 0x2cc28085c70ed2 0x1b7418588290eca 0xb34136823501fe 0x1f943b3804502c2) (w 0x10e42a2415b83fa 0x47c09081c70672 0x159c09a85c706e6 0x17242af87650272)) (q (w 0x1674226814d0c3a 0x78434285950b36 0x16b416c851b0a42 0x7743b581710586) (w 0x3fc0f386dd0c0e 0xa6c28087690e7e 0x14c411f84870bea 0x13d43358419015a))))))) (q (q (q (q (q (q (w 0x1d8c1bc87730d5e 0x1d9c0ad87130a06 0x5840fe82cd0fca 0x8240d5415b808a) (w 0x37616780dc83c3 0x139a0fec5490f09 0xa92104c4ef0b76 0x18640be82a702f2)) (q (w 0xeb41bc82310962 0x5f61c082a482f3 0x9b624e83290d4d 0x21c15b844707a5) (w 0xb0e0038486854f 0xba40fb82a709d5 0xa9e1d685ad05ae 0xa9c179822503b9))) (q (q (w 0xeb413680070c4a 0xa9c161417982f2 0xeb4136800702f2 0x776116857682f3) (w 0x5e4116c5470479 0xccc2e942a786f2 0xd6c0018061027a 0xde411642c38626)) (q (w 0xba621387ea859b 0x127409e42a7854e 0x15541e581af004a 0xc1d68009083a) (w 0xc9c13c41af862a 0xeb4394845e84f3 0xc540d782790006 0x88c1f685d8835f)))) (q (q (q (w 0x6bc1a7806106f2 0x11820d7c3ad062a 0xb3213cc45f080e 0x5e60bc82a7035e) (w 0x6be35983df0d6d 0xde4153c5470aa5 0xc4e23c80468617 0xee01e803b04c1)) (q (w 0xc6c14a82fd0225 0x9442a3865d0da2 0xb3418583ed06f2 0x5e411183ad04f2) (w 0x414181834c807b 0x15f2082c10301fa 0x340bf86b307f2 0x15a428a417f8022))) (q (q (w 0x3a130c0fd1122 0xa5608184770f92 0xa541bc826108d1 0xa56221881484c3) (w 0x5fc09d836d0776 0xf60bc803d04c2 0xa0a0bfc49d0321 0x1344292419186f2)) (q (w 0xb4c2d682d7097a 0xd7407e826506b6 0x6441d6846f0c26 0x1f741bc860884c3) (w 0x40c07e835c8507 0x6460c882610506 0xb3204cc2330131 0x5e401e819105d2))))) (q (q (q (q (w 0xf41bc8602807b 0xf42a68766807b 0x646288823c82f3 0xc3211ec2810cb9) (w 0xfe432842618a9a 0xa0c35183868507 0xa0e02687770f0a 0xa0a166c04d0445)) (q (w 0x14240bc803d0a9a 0x67c1a284848507 0x12c42198209039a 0x16b425e84cf0506) (w 0xab416b82d302f2 0x5e601e82d70602 0xb320e6c04d0f09 0x1dda104c26501f2))) (q (q (w 0xa0e1ff83f90a12 0xf414182090b71 0x2a4326417982f2 0xa0e005879a8413) (w 0x1caa169c4310a7d 0x1e6a16bc72d07ee 0xcf41e742fd89fe 0xc0e2a582828603)) (q (w 0xb5c322430b89fe 0x70e16381c285af 0x17242ce83931085 0xa8c05b85590492) (w 0x972163c41902e2 0x4143ee425d875a 0xc360fb82a4820b 0x28412b818904a5)))) (q (q (q (w 0x1444023418984a2 0xc6e27f86aa84a7 0x1a9a190c0f3089d 0xfdc0ad4327873a) (w 0x151426a847e8667 0x3ee07d83d6866b 0x56a159c2b3008d 0x151219ec5030c52)) (q (w 0x1654145861d0672 0x90c26184bd076e 0xa8c0c684eb0f9e 0x20743308087016e) (w 0xea42308381085e 0xb3c11a856506de 0x14c436a84390886 0x11c3778387038e))) (q (q (w 0x1b8428284ff0b8e 0x1b6419e863f07ba 0x146c19d869902ea 0x1b940f386e708c6) (w 0x140c36f84730aba 0x171c0e3417582b6 0x20040e3c1e70892 0x56c19d81750cfa)) (q (w 0x5d628186df08e6 0xc82121c0f30225 0xe94177428b864a 0xd6419342ef85e6) (w 0x171c26685648643 0x1b5c27f875c864b 0x120c192417582ea 0x5d437685470dde)))))) (q (q (q (q (q (w 0x151c377804d0dc2 0x1b8a0bac1750dda 0x11a0bac17504b6 0x5dc02340c5818a) (w 0x96e15e804682ef 0x11a154c2a9008d 0x33402342b18562 0x93e1278046819b)) (q (w 0x11a067c0cf008d 0x2f402340c18182 0x3260648046817b 0x11a15ec50f008d) (w 0x8fc160417b82f6 0xabe15780468583 0x6120c0c23f0301 0x92c0234185847e))) (q (q (w 0xafe15f80468497 0x1042192c7cb008d 0x17ac023433d847e 0xd3611f85f4868b) (w 0x11a091c123008d 0x8fc146425984b2 0xd3e3a68046851b 0x11a1b6c23f0b19)) (q (w 0x8fc09741338266 0x8fe1408046825f 0x11a11ec23d008d 0x644023428189ae) (w 0x646111878e808f 0xdce3c081e70ef5 0xa5a1c5c8810f1d 0x6541aa4297846a)))) (q (q (q (w 0x19ba0cac3ad0fd6 0x56c27a8307058e 0x1e1c25786e106d6 0x140c0b082090a02) (w 0x424111878f0a5e 0x1e141bc87910d6e 0x2dc15181488413 0x214c299846086ab)) (q (w 0xd221bcc13b0bae 0x109c281813b054e 0xa9e3f58429083a 0x5721c7c3ad1149) (w 0x12340d68161098e 0x7940f3877b02b6 0x1e6a0f2c0ff0dbe 0x180416542198432))) (q (q (w 0xe4e15e87a08597 0x1bc1d580790455 0x2241a3859103ae 0x213419b81a305ee) (w 0x17342b488050512 0x196c07c81170732 0xf041f785170f32 0x1e3c0a186cd0676)) (q (w 0x58a03cc3dd0e46 0x2261ad8365086e 0x68e2e385f308c1 0x1e1c17f80ff0dc1) (w 0x1c5c0f387890a02 0x131a0ebc4550412 0xa043ba81d701fe 0x1c5c08c80a70196))))) (q (q (q (q (w 0xc22a872f0412 0x8ae07f836a83af 0x1e42140c307058d 0xa7414f866f05a6) (w 0x152c0eb429d8536 0x70a0ebc4ff0f22 0x1a2426f829f02ae 0x14ec0b0872f0f22)) (q (w 0xdac012820909fe 0x140400280550c66 0x1843b2849308aa 0x1e240eb805f0dc2) (w 0xc1c1ab402583ce 0x140c0b0877509be 0x79c3c480250e2e 0x17c1b586e10096))) (q (q (w 0x14043c380610eca 0x6c204402583ae 0xc142c385c9037e 0x12fc14e869b0b36) (w 0x6e247818f06ea 0x6c38b83710379 0x79c3c486e109be 0x1e3c07f8787004a)) (q (w 0x1e3c115878f02c2 0x1b841b5815c8037 0x79c3c4816101fe 0x122410487170f0e) (w 0x115400d872f0a5e 0x6e3c785010f1e 0x7f2012c18b0509 0x6e1b087910036)))) (q (q (q (w 0x6a02ac4ff0f21 0x1fec3cc4157809a 0x1e3a0c5c26102bb 0x73413040d181a2) (w 0x2560fc8094837b 0xd9444684770365 0x13fc32d41b383ce 0x73614c82da8387)) (q (w 0xb34021c8990085 0x75c27f82f883af 0x1932021c5090086 0x1424021864b07ea) (w 0x75c00a82cc83af 0x55a0e1c1c303af 0x55e0eb81c3002a 0x55c28480430d69))) (q (q (w 0x55c20081c389fe 0x1d8c1fc81c283af 0x55c284804303ae 0x16440f385568087) (w 0x149c1fa820682af 0x70c25087628387 0x14ac1b6864c8387 0x7e618387a083af)) (q (w 0x196a0fec803052d 0x14fa103c4a10d72 0x88c00d4209855a 0xa660b082d08457) (w 0xa6614c8385047d 0xe4a0e8c1d102e9 0x95c0c484f9036a 0xe4a00bc7ab002e)))))))) (q (q (q (q (q (q (q (w 0x12640fc4189892e 0x139c18e831f0686 0xe6c0c98211111a 0x12fc25e881d05e6) (w 0x169c3e085bf0a7a 0x147c0c480170b46 0x1c8c29882cf0832 0x5842a386930cee)) (q (w 0xa6c025817506d6 0xd141bd82a90566 0x151c3b84017800e 0x1e0200bc161002e) (w 0x34c00b81898a8e 0x44c08c823f0486 0x57c1c2834f0fea 0x8ac064829902c2))) (q (q (w 0x151c11f401784a6 0x584402801502bf 0x8ac00b829904b2 0x64e15a815e802f) (w 0x5a0dac22505e9 0x1b0a00bc22b07aa 0x153400b41f9804e 0x5c2a48324844b)) (q (w 0x18b432f4017844a 0x3b407b8804844b 0x8ae026801681ef 0xf342a3838b0f01) (w 0x7041754259802e 0x58412982588533 0x60a12cc385047e 0x1f9c12c82bd069e)))) (q (q (q (w 0x114a0c1c24f05ea 0xf3412982598112 0x1ba415982b5002e 0x94c0d7429d87ce) (w 0x1f9414e813301d2 0x44c1a78017079a 0x62411f41af8306 0xf7c1c54189856a)) (q (w 0xf341298189053b 0x5840d78183002e 0x6be1e6829c8313 0x60a14ec549047d) (w 0xad411f85e30326 0x60e0b081890306 0x62637483e704b1 0x6ba0c9c04302bd))) (q (q (w 0xbe43f881330312 0x31400b83cd02c2 0x4240138183019a 0x1142f140278326) (w 0x5c16580270676 0x5c3da87f0818b 0x60c0228027019a 0x151c06241898676)) (q (w 0x31600b81890596 0x9c3bb822b0539 0x3141228183019a 0x5d2013c017004e) (w 0x6bc00b405780ae 0xb2c04785e2818b 0x32440280270f4e 0xf7c0628183017a))))) (q (q (q (q (w 0x1340af40bd802e 0x33405e8373002e 0x5e0b080270306 0xca013c3dd0089) (w 0x842f280b9101a 0x55a019c1db0c2a 0x19cc0d985c7104e 0x131c16380330f2a)) (q (w 0x5d419d801703ce 0x149c013801b01fe 0x199205cc045060e 0x171c1638541104e) (w 0x2e438c836b0366 0x11419d8017060e 0x79c07f838702ea 0x2e629380270036))) (q (q (w 0x19c42d182a303f9 0x1184167842f04ea 0x171c10183bf0d1a 0x188419e81b3038e) (w 0x5c05c861f0f26 0x14bc28080450676 0x79c07f838702ea 0x152429380270036)) (q (w 0x17944068034804f 0x10241e187250bde 0x4dc0ba83870f46 0x11419d80ff0a02) (w 0x6c27f87a90f5e 0x79c00b80270596 0x79438a40278a4e 0x136a013c0270152)))) (q (q (q (w 0x9a01ac1710b2e 0x132c27540278a06 0x2a64108174808b 0x15d205cc0d307b1) (w 0xfd42b640bd8d52 0x9c0fc880502fe 0xccc36640c58212 0xb2c062857d0a9a)) (q (w 0x86c021857f017a 0x10c16f40bd8aea 0x3262588174818b 0x15d42a680c50afd) (w 0x31427f8590818b 0xd8c1ae857506d2 0x146417340bd817a 0x2661d98098818b))) (q (q (w 0xf8a066c26b0d35 0x83c03e40ff84d6 0x4de1aa82ca80fb 0x21200cc48f0031) (w 0x151c05e408584d6 0x57e257817482af 0x5d20bfc22902e9 0x87c0ba417782ee)) (q (w 0x62611781748307 0x5d20c9c23102e9 0x8840ba41c7893e 0x196032817483b7) (w 0x5d2034c06902e9 0x17c0ba406b80d6 0x16e02d817480bf 0x5d20bdc17b02e9)))))) (q (q (q (q (q (w 0x6640ba4197832e 0x66e0cd81748333 0x5d20d0c1a102e9 0x18c0ba419f833e) (w 0x6760ce817480c7 0x5d20e5c1cb02e9 0x73c0ba41c98392 0x69e0d681a682eb)) (q (w 0x6020d4c1ad0351 0x6b40374181835a 0x6b60ab880480df 0x312061c34d0185) (w 0x152c05e40c5859e 0x55c40280270ae2 0xfdc0ad82a0839f 0x15f405e8157100a))) (q (q (w 0x2f60d6868f039e 0x64a0abc19305e5 0x179a0d6c21509b6 0x2bc44f41e5875a) (w 0x9c39a41f98cee 0x77a0fec1e70caa 0x185a0edc17f03b6 0xe404b41df85ca)) (q (w 0x2fc08940398136 0x80e02f827a8137 0x27c08b80f50179 0x26e075809a813f) (w 0xee04f803b0179 0x3ae04f80570179 0x17341cc80bb0179 0x1c6207ac0f90fea)))) (q (q (q (w 0x31606980f9018a 0x127419485130669 0x13742708208841f 0x1aec2a787310b3e) (w 0x188c10785310f36 0x16ac21c8331059e 0x3e406283d30e32 0x50c136839f07b2)) (q (w 0x10ec3ee40c58652 0x10ec1ec40c5818a 0x82628382608287 0x982107c5470431) (w 0x2c210cc7770a12 0x292042c085058a 0x6a413140b1824e 0x1e641998730824f))) (q (q (w 0x8140d341a987f2 0x816284879a834f 0x8120bcc17904c1 0xcec0ad87990a8e) (w 0x8160d487770e62 0x1d9c20085030f31 0x6a60d48777040a 0x45a102c057022d)) (q (w 0xcec0bc421b80d6 0x194439880270f32 0xa410941798352 0x90c13f83310796) (w 0x21341cc8605022a 0x1d9c1fa8777082e 0x9c3cc80f902f2 0x5e639881a90ca2))))) (q (q (q (q (w 0x9c3cc83f50431 0x1d9c39881a90ca2 0xcac00181428433 0x50e0d486510432) (w 0x1cc401382090f31 0x18ea104c1a90ca2 0x2f435380f3065e 0x1034194849d0d16)) (q (w 0x9c3cc8017018a 0x86439881a90ca2 0x44434540c58286 0x3fc0c981d08223) (w 0x1e4c3408111059e 0xc5c01780310eee 0x140308353062a 0x19440138799002e))) (q (q (w 0x5e438c87310352 0x3143ca81430432 0x142bc857e800b 0x160a181a90ca2) (w 0x29c30286150eed 0x169c00f8236805f 0x44416782750faa 0x840df804b005e)) (q (w 0x129c0c7879302e2 0x1c6413784890192 0x9c3cc801702f2 0x86439881a90ca2) (w 0x7e06287950286 0x802030c22504e9 0x5d40c382550c5a 0x122c23180610326)))) (q (q (q (w 0x83c00b823504de 0x1e640bc87190a26 0x1cc40d48651004e 0x1418e80c50f2a) (w 0x118c10740a7803e 0x29c035849100c2 0x1e6400b81790e32 0x1cc40d48651004e)) (q (w 0xc7406287950432 0x442002c01f000a 0x8401781bf0096 0x63c104879302e2) (w 0x1a2c079821b0922 0x3143ca8005059e 0x1c6413782190286 0x9c3cc801702f2))) (q (q (w 0x6f439881a90ca2 0x6a432880270f32 0x7e2a780058e62 0x1e62010c27b013d) (w 0x14ba00fc01f05fa 0x17b400f402f82be 0x72a002c00505ca 0x208a00fc26303de)) (q (w 0x65c17840618326 0xbd204fc2b106f6 0x66c07740a78572 0x153400240c5838e) (w 0x3c00980bc800b 0x10b420f80098012 0x11841d48166801f 0x88c00a84830b8e))))))) (q (q (q (q (q (q (w 0x70c002854f009a 0x88c2e3800e8027 0x4e0098005009a 0x3a077c0050fd6) (w 0x1400980ef0276 0x3e284804d0446 0xfdc32e4013849a 0x3405e40ef8f06)) (q (w 0x8b2003c011000e 0x3c2fc400d801e 0x44600786028023 0x1ea439283190d29) (w 0x57e15182968287 0x59e08883f50021 0x220bcc00f0bb1 0x111c221818f89e6))) (q (q (w 0xe8420e80088337 0x6a622f84f308ba 0x1f6a0dec5c70011 0x6a400241bf801e) (w 0xfa408841c382ce 0x4440cd82228223 0x4460e18167000a 0xec0c98003024d)) (q (w 0x3aa093c09b05e6 0x63a075c09b0406 0x220b3c5c70746 0x220c7c34b0896) (w 0x66e2e38853104e 0x64c17a80c506f5 0x11841c08008818b 0x220e1c13b04f2)))) (q (q (q (w 0xba43748279072a 0x13b430c81c3001a 0xeb400980c90326 0x1e8a0e3c111000a) (w 0x151c0a187a902e6 0xdf42b78093094e 0x70c13c84610012 0x34008838f0276)) (q (w 0x3c01e81bf075a 0x4c088833b000a 0x1a843d1400d838e 0x151c33c81430f52) (w 0x241ca81f1093a 0x97c2868279031e 0x71c00682e90dd2 0x141d6803d037e))) (q (q (w 0x44419d8013001e 0x5e41fc8010801b 0x46009800d002e 0x441538547008d) (w 0x140078111001a 0x15c02f80bc800b 0x6740818266801b 0x62403481d0801f)) (q (w 0x1ac12e81948023 0xea400440138192 0xee2e6803a807b 0x73a023c23502d9) (w 0x1c2da40578196 0x5c4070840880bf 0xf414a81b28197 0xc2a01ec5d508c2))))) (q (q (q (q (w 0xea40d140e18aa2 0x40e24185d50b22 0x3842a88799081e 0x1742088c0e10ba2) (w 0x3e413441438206 0x140c2e2416d81a6 0x104c39e417389fe 0xfdc32841798e62)) (q (w 0x5e40ad80ef0826 0x44427f81730782 0x5ce0bc872c81df 0x620bcc00709e9) (w 0x18420c4c37508b6 0xaec09241838306 0x196a092c0070a6a 0x4363cc8509021a))) (q (q (w 0x3bc3cc87fb01de 0x63e1cb869681df 0x65620c81670f01 0x196c0cec1670a2d) (w 0x103c3f541a381de 0x6cc0d187708367 0x103c077803d01de 0x18416a857281df)) (q (w 0xf5c205859080c3 0x56431b41a3909a 0x34c07b814700ee 0x87409f811b0346) (w 0xdd428f87a7038a 0x6c4167843d046a 0x13d425f86930e46 0xaec24a812d024a)))) (q (q (q (w 0x1e842b984150cee 0x103c3d980610a0e 0x1e64088873b01de 0x1863cc8549000e) (w 0x3bc00a81950f65 0x1de03081110e76 0x18403b819b0ced 0x140c27f817280c3)) (q (w 0x4440778061004e 0xf62078061007a 0x572030c00709c5 0x85c0464077821a) (w 0x1c408580d5028a 0x8ea046c11f009e 0x1c18940d58892 0x436003848681df))) (q (q (w 0x12ea088c0070559 0x1c155411b800e 0x4fe00385ac824b 0x7ba0a2c00705b9) (w 0x1c0824147800e 0x56600382ee820b 0x312099c0070265 0x1c0ed40c5800e)) (q (w 0x27e003809e82bb 0x552003c007003d 0x6743b8401f809e 0x7a2027c65b00ee) (w 0x7dc01c80970252 0xbcc16c813f03ea 0x186201cc3b30236 0xeb40c980c90386)))))) (q (q (q (q (q (w 0x25e03b873b009e 0x18c0e880310279 0x232018c0c9017a 0x157c09a81390116) (w 0x166c2ce84c509a6 0x14c0b880350a42 0x24a031c2a3015a 0x17409d83ad0386)) (q (w 0x13c25380770e76 0xce400e833e80bb 0x102424784630a36 0x196404e8460803b) (w 0x130400e87a70652 0xf4298853d0986 0xa9c19d875b0f56 0x1ecc33b82a3075a))) (q (q (w 0x47c08e87a10086 0x186c09a813903f2 0x158440685c90abe 0x14842ca859b0b3a) (w 0x53402e87a102e2 0x1ecc01e86770546 0x1a4c04b816f0086 0x1e04059873b071e)) (q (w 0x196c03b804f054e 0x13e03b804f06f2 0x15cc02ec7b30a96 0xca4190408b840e) (w 0x4ec2f98142811b 0x17402780770116 0x8d413584fc809f 0x1de10583fa80bb)))) (q (q (q (w 0x724088802d00f9 0x5a40ac82f5021e 0x242016c19300ca 0x3dc0e481110056) (w 0xb40b4815905ea 0x15ca015c19300ca 0x1e643fd879907de 0x30c17a402d8ee2)) (q (w 0x540c982f3077a 0x150c03b869280cb 0x1efc4068275059e 0x1fc24982970b2a) (w 0xa8c3b8872300ca 0x1e9c0b387810cee 0x13c01680150f66 0x1e434940778e76))) (q (q (w 0x22e12880d500fb 0x3cc1a0832f06cd 0xdda048c0150892 0x135400485450872) (w 0x61c06984810ad2 0x1a4c167825504ae 0x1264298851f0122 0x16543d087bf0c3a)) (q (w 0x19403f82970502 0x22c3918077046a 0x171c0b382a30f02 0x1cec01680150f66) (w 0x263b88677009e 0x171c2f940658aa2 0x1e6400485d10206 0x17cc081400980ca))))) (q (q (q (q (w 0x10fc0fd81aa80cb 0x47c08a8001051a 0x4d406980e301be 0x1c423d855f0106) (w 0x16542ce807300ea 0x611a82470f9a 0xbb40c2800303c1 0x18dc000829b0a0e)) (q (w 0xac05383c1016e 0xb3c2a487b30ae6 0x1eac3ad803d0e46 0x64c0e8816b02ea) (w 0x10f433b81530192 0x2403582e30d26 0x7b417b4001809e 0x64c0e8800101f2))) (q (q (w 0x13c004806b0192 0xa2c34940018e76 0x62413a8423059e 0x13c28687a10d42) (w 0x6c439180090cee 0x2dc30a81b68057 0x1e9c33b802b0f02 0x1fec3cc80010e46)) (q (w 0x47400e40018f32 0x4e40f58121023e 0x17242af8567026a 0x166c2ce8309101a) (w 0x2dc12480cb0b2a 0x184000401d82e2 0x77c3cc87fb0e76 0x68413b40018f32)))) (q (q (q (w 0x64c03581d102ea 0x3cc3ee402b893a 0x1efc05c825680c3 0x2dc3d0805d0b2a) (w 0x1ecc28487810a0e 0x8d428f82cf0a92 0x1a4c33b87230362 0xac3cc832900c2)) (q (w 0x13c00480010e76 0x43cc86a30aa2 0x18da000c04f0012 0x1c8c0a780f9105a) (w 0xa8c3d08615003a 0x4c3d9812f00fe 0x542e386930b22 0x1d6c01e838f07ce))) (q (q (w 0x1e0405b804f0f56 0x19dc0048001054e 0x1f2403240158f4e 0x1e0433b804f02da) (w 0x17440048001054e 0x201200ac0150e76 0x54206808f04da 0x13c0048001075a)) (q (w 0x2603e87808003 0x45c08980bb0019 0x3dc0068832802b 0x13c000801501da) (w 0x78c16481d2801b 0x123c07f801903fe 0x1e0428387a10376 0x4c43d587b30a12))))))))) (q (q (q (q (q (q (q (w 0x407a81b10e46 0x1e642a4800d009e 0x40cd85ff0f4e 0x40cd802c801b) (w 0x4b42708036802b 0x141c2598627084a 0x12741948509092a 0x42a487b30c2e)) (q (w 0x63cc8015001a 0xd6404783271009 0x1034194849d0002 0x6027800d002a) (w 0x13fc3b983fd0cb9 0x2006c0010a92 0xc440e84015805e 0xfdc3bd40198396))) (q (q (w 0x21200ec1e703fa 0xfdc3bc402b84d6 0xae0ad801d0056 0xe2016c3f70eed) (w 0x18c01a8631042a 0x75c336814d0546 0x1c5406a81790d0e 0x14c13e87430ef2)) (q (w 0xfdc1e6804902b6 0xac01684ff0016 0xae252850302b6 0xa0432181790c71) (w 0x13fc03f800b0066 0xac32886530c9a 0x56c2528503003a 0x401e800d0a5e)))) (q (q (q (w 0x140c16b400b802a 0x2005c0010016 0x43f2800b01c2 0x1544013831a8017) (w 0x3e4256852e801b 0x140439980330e1a 0x79c39587350e5a 0x34281830b004e)) (q (w 0x400587e5005e 0x1e3a005c0d10003 0x542006c0010952 0x8cc01c40158002) (w 0x196c00080d6803b 0x1fac38e83488057 0x41f0878e805b 0x1e6401687810cb6))) (q (q (w 0x2052015c02b0016 0x7540438395078e 0x10c01f830f054a 0x18641f087810a1a) (w 0x1e641d6819309da 0x6e4064873b0016 0xb632d80010f1e 0x374391819f0395)) (q (w 0x114c1af82a503e6 0xb42c48349102a 0x1a4c06481930c32 0xa8c056850d0056) (w 0xf843c0825f0cee 0x196c000878f0372 0x2c3cc80430f66 0xe5c1a4402d8e76))))) (q (q (q (q (w 0x2642ee86e9005f 0x42c00f804b0c6e 0x5c4290859d09a6 0x2b40a6802d02de) (w 0x143412f87a10cee 0x1ecc1f081b90f02 0x36c00587990086 0x1e3c39d802b0d26)) (q (w 0x32015c65b0002 0xae015800d8a96 0xb604d80590041 0x81408980bf00ad) (w 0x1182019c20301d2 0x31c08c803584e2 0xde3cc842b0406 0xcc01ec3dd0f01))) (q (q (w 0x1dc4000878f0382 0xbcc14982c10026 0xac0c982f50086 0xce39d800b0f32) (w 0xdc01fc1af0f01 0x43c780130066 0xce00587990056 0xd2c23081630db5)) (q (w 0x360068032806f 0x89a019c5090ba1 0x3ac3c0815700f2 0x2ac00682510056) (w 0x363b880150f66 0x2c3cc80130055 0xbc011400d801a 0x8cc1d985dd008a)))) (q (q (q (w 0x15143d0863709aa 0x188c06680470772 0x16ac05a880309b2 0x1f140a485a30b52) (w 0x177c34980e5059e 0x6a429882a30872 0x1d6c02184f30f66 0x1fc000878f0f56)) (q (w 0x19dc0058799001a 0x8e019873a8027 0xa3c391802f8026 0xa401a40338002) (w 0xcc148842b018e 0xce015800b0f32 0x13cc01b81070425 0xcc017832d0856))) (q (q (w 0x1e643918001051e 0x1e3c01f802b0016 0x1e405540338002 0xb2c01982510ee2) (w 0x28a01ac0010f1e 0x51c0fb84e70a1a 0x1e43c08127027e 0x119c0b18693010e)) (q (w 0x34128800b0f32 0x1dc4019802b021a 0x1e3c093803c806f 0xac01987710002) (w 0xd2422b80e6807b 0x7dc03c87810352 0xb6409f81470d26 0x4341a68037007a)))))) (q (q (q (q (q (w 0x1343d9854b0e76 0x2c3cc80010f1e 0xde3b8803304a2 0xa42d981a500dd) (w 0x3423380090042 0xac01982510ee2 0xc02004c00b0f32 0x163c3de823909f6)) (q (w 0x160c2c080d31006 0x13ac10a81ad0c16 0x1e841868171092e 0x115c1ca8391071a) (w 0x6a427983490872 0x3403f80010f1e 0xac019810d0ee2 0x1a4a010c00b0f32))) (q (q (w 0x843c0803507ca 0xcc28e802b0012 0x1e3c02687b30546 0x3431b80510002) (w 0x1343d980ab0ee2 0x2aa004c0010f1e 0x1ecc004801d803a 0x43c78037009a)) (q (w 0x19dc019800b0f32 0x240bc80228013 0x43c784a30066 0xcc00481790e76) (w 0x1040a5803a8013 0x8607882d90226 0x129c12081dd0301 0x173c1e284650f42)))) (q (q (q (w 0x57c0c687cf0b3a 0xb0c20783b5016e 0x4c2ef87eb0f02 0x8d42a5873b0dd2) (w 0x1474004800d00fe 0x14c433b82a30f1e 0x2c3cc81510f66 0x2aa011c0010056)) (q (w 0x1c8c374844b0042 0x40a887b30046 0x2c3cc802b0012 0xb400987228043) (w 0x1cec1f384530112 0x1ba400a87b30a96 0x1e6401580090042 0x43c7851d0016))) (q (q (w 0x2c37487988027 0x1a0c2ef40158012 0x1e6400983ad002a 0x162200ac0090016) (w 0x1e9c047846d034e 0x188c1e7854508e2 0x16a42d58405107e 0xb3c3e283b50b46)) (q (w 0x114c391878101ca 0x1cec1f3817904be 0x1a4c22086e90a96 0x5943d98531002a) (w 0x3403f802b0026 0x1474004800b0f32 0x177a009c0010f1e 0x1ba42ee807b0706))))) (q (q (q (q (w 0x240558067075e 0x1e6400981510f66 0x56000802b0016 0xb3c01781370f01) (w 0x1fc39180150d26 0x14740058799001a 0x7433b80010f1e 0x1e6400981510f66)) (q (w 0x175a006c0010016 0x1ba43f58233031e 0x24033854b0e76 0x1e6400981510f66) (w 0x4006802b0016 0x1cf2005c4ff0013 0x1cb2006c65d004e 0x193a009c64d004e))) (q (q (w 0x9c39540158036 0x140c004401b8c96 0x24000882a803b 0x1cbc1c4815a8043) (w 0x841e080010012 0x2400080550a96 0x2e00583028043 0x22011c0e10011)) (q (w 0x56c396400b8016 0x8400483eb07c2 0x3200ec023003a 0x74004854909fe) (w 0x140c009400d8aa2 0x6a009c01d0012 0x5400983dd0fca 0x2c0048001003a)))) (q (q (q (w 0x13b2000c005001a 0x65c17040098326 0x2e14480b104ca 0xe12006c00102c1) (w 0x415e40138002 0x6e002873a802b 0xac200ec00104b5 0x412740218002)) (q (w 0x9e00082528047 0x92a014c001055d 0x415f402b8002 0xbe0008324805b) (w 0x3ba019c0010689 0x409140358002 0xee000823c806f 0xaca01ec0010181))) (q (q (w 0x4067403f8002 0x11600081328083 0x5ea00bc001002d 0x40bb40478002) (w 0x13600080c48093 0x2f2000c001013d 0x8340e540418082 0x660c980090032)) (q (w 0x1e02027c2830f65 0x3432d4051801a 0x15600687a680a7 0x99405e801d0289) (w 0x760078101006e 0xde02d81990151 0x12402386b10179 0x6840544049801e))))))) (q (q (q (q (q (q (w 0xf4020405780b6 0xdc0128350807b 0xc02d832b00ae 0xe00a80c90326) (w 0x13bc02381290129 0xec400884ed0006 0x460c980c900d2 0x9600680130315)) (q (w 0x1e8201bc54b0075 0x10600a8005001a 0xb421a84830379 0x142a5802e805b) (w 0xeb4064800880af 0x8601082988013 0x5e00b800d0e75 0x14e02b800500a6))) (q (q (w 0x57402380290045 0xa601e8031017a 0xf401480fd0015 0x127404681048053) (w 0x3c0144057875a 0x6d40924029804a 0xba01fc193007e 0x7340404059800a)) (q (w 0xc7419484390f4e 0xa94191881506de 0x186426a863702fa 0x32400480110042) (w 0x28428f85390326 0x10641d687ab04a2 0xa9c3c083790cee 0x941c78693059e)))) (q (q (q (w 0x70c0f4405b802a 0xfc400f84d50c6e 0x169c2d485f709a6 0xde405783ad0282) (w 0x36408482a70f02 0x20200fc38f0d26 0x42c21c86370ad6 0x164c02ec36f0bba)) (q (w 0x794259809d0096 0x7c02a86590652 0x53406c82cf00b6 0x19dc05786930832) (w 0x152c39d8379071e 0xcec15383ad0f02 0x9440508109004a 0x145a00fc0150f56))) (q (q (w 0x16400f8771004e 0x34002804100a6 0x183400580bc803f 0x21a005c00f007a) (w 0x4ec00080090306 0x1cea004c02500ae 0x1c8c02bc54b006a 0x3400f8059000a)) (q (w 0xde424b8770803f 0x940558061807e 0x1400f804100b2 0x4f417d808080c7) (w 0x11641b7837f0872 0xa9405784190c6e 0x18643c0801102fa 0x14e408482a7075a))))) (q (q (q (q (w 0x1a4c0a6875b0f56 0x540c980250cee 0x123402680548023 0x84008804d8ee2) (w 0xb3c06c84890326 0x1a4c391854b0e76 0x2bc20c805c8023 0xa1404e804b0b26)) (q (w 0xca40f2856f0f02 0x15415383ad011a 0x4424b848f0ee2 0x9439180d9059e) (w 0x1d6c3d584890212 0x5433b8693029a 0x114055401180ae 0x1402980630022))) (q (q (w 0x3400f804100b2 0x14006878e8023 0xb401d40118022 0xa1c009804e803f) (w 0xb4009873c805b 0x1fc01f8455003e 0xfc00d80250a96 0xda00dc02500fe)) (q (w 0x5c32d401f8026 0x7e00f8005002f 0x144057805b040d 0x1cec02187b3004e) (w 0x1fc391827301b2 0x1a4c00d8109004a 0xb6055802e8037 0x7c002801b006a)))) (q (q (q (w 0xb200dc0110082 0x64400d8045000a 0xdc00b401b801a 0x67c00340138026) (w 0x11c24680230f4e 0xa4005803d0ee2 0x9cc391801d001e 0x9403f80610e76)) (q (w 0xac05240078912 0x764108812b05da 0xca415b83d10032 0xa94191881506be) (w 0xc018861902fa 0x8420d82a7075a 0x54012807f0326 0x9cc39d8043009a))) (q (q (w 0x1224012807f0e46 0xcc0364003800e 0x4004803903a2 0x3c01681930092) (w 0x1224012807f0006 0x3ec01840018212 0x1e9c0bf848d0ee2 0x404133819f00be)) (q (w 0x1cec1398723001e 0x4c0008449008a 0x4403f8041000a 0x6006801b004a) (w 0x1f943c4848d0ec9 0x6c000819103ce 0x9c3c040018082 0x400f800507c2)))))) (w 0x1a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h63 h64 h80 h92 h120 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675390 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1133 21),(R u44 Z2243 44),Z3830⟩,⟨Z308,Z1410,(R (R Z2642 u113 113) u123 123),Z3967⟩,⟨Z557,(R u101 (R u65 Z1692 65) 101),(R u122 (R u121 Z2974 121) 122),Z4042⟩,⟨Z930,(R u101 Z1939 101),Z3508,Z4121⟩⟩,⟨⟨(R u1 Z44 1),(R u120 Z1215 120),Z2359,Z3883⟩,⟨(R u65 Z437 65),Z1518,Z2681,Z3986⟩,⟨Z622,Z1782,(R u57 Z3013 57),Z4060⟩,⟨Z972,(R u120 Z2045 120),Z3572,Z4145⟩⟩,⟨⟨(R u65 Z125 65),(R Z1310 u58 58),(R u63 Z2401 63),Z3923⟩,⟨Z491,Z1551,Z2770,Z4003⟩,⟨(R Z723 u80 80),(R u44 Z1833 44),(R u64 (R u63 Z3219 63) 64),Z4080⟩,⟨Z1014,Z2117,Z3658,Z1014⟩⟩,⟨⟨Z182,(R (R Z1388 u89 89) u92 92),(R (R (R Z2487 u80 80) u108 108) u128 128),Z3943⟩,⟨Z528,(R Z1603 u127 127),(R u120 Z2888 120),Z4024⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1892 101),Z3339,Z4100⟩,⟨Z1076,(R u44 Z2227 44),Z3756,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1166 85),(R u101 Z2311 101),Z3840⟩,⟨(R Z352 u69 69),Z1414,Z2647,Z3971⟩,⟨Z565,Z1729,(R u122 (R u121 Z2978 121) 122),Z4047⟩,⟨Z941,(R u37 Z1970 37),Z3515,Z4126⟩⟩,⟨⟨(R u65 Z65 65),(R u120 Z1221 120),Z2367,Z3900⟩,⟨Z465,Z1527,(R u120 Z2686 120),Z3991⟩,⟨(R Z666 u69 69),Z1799,(R u64 (R u44 Z3069 44) 64),Z4066⟩,⟨Z985,(R u120 Z2051 120),Z3578,Z4152⟩⟩,⟨⟨(R u65 Z130 65),(R Z1314 u58 58),Z2415,Z3927⟩,⟨Z499,(R u63 Z1566 63),(R u120 Z2791 120),Z4008⟩,⟨Z749,Z1857,(R u64 (R u63 Z3267 63) 64),Z4084⟩,⟨(R Z1036 u92 92),Z2161,Z3707,(R Z1036 u92 92)⟩⟩,⟨⟨Z186,Z1395,(R Z2563 u58 58),Z3948⟩,⟨Z539,Z1634,(R u120 Z2908 120),Z4028⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1898 101),Z3395,Z4106⟩,⟨(R u21 Z1085 21),(R u44 Z2231 44),Z3778,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1170 85),Z2339,Z3866⟩,⟨(R Z400 u80 80),Z1470,Z2656,Z3976⟩,⟨(R (R Z613 u80 80) u108 108),Z1750,(R u122 (R u121 Z2982 121) 122),Z4052⟩,⟨Z946,(R u101 Z1995 101),Z3524,Z4131⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1226 120),Z2371,Z3907⟩,⟨Z473,Z1537,(R u120 Z2692 120),Z3995⟩,⟨Z671,Z1809,(R u63 (R u57 Z3106 57) 63),Z4070⟩,⟨Z994,(R u120 Z2056 120),Z3616,Z4159⟩⟩,⟨⟨Z160,Z1341,(R Z2432 u127 127),Z3931⟩,⟨Z510,(R u63 Z1573 63),(R u120 Z2795 120),Z4014⟩,⟨Z780,Z1867,(R u64 (R u63 Z3274 63) 64),Z4088⟩,⟨(R Z1041 u92 92),Z2214,Z3716,(R Z1041 u92 92)⟩⟩,⟨⟨Z258,Z1399,Z2606,Z3953⟩,⟨Z544,(R (R Z1656 u80 80) u128 128),(R u57 Z2922 57),Z4034⟩,⟨Z898,(R u37 Z1911 37),Z3454,Z4111⟩,⟨(R u85 Z1106 85),(R u44 Z2235 44),Z3784,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1194,Z2348,Z3876⟩,⟨(R Z404 u80 80),(R (R Z1496 u89 89) u125 125),(R u120 Z2674 120),Z3982⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z1761,(R u57 Z3003 57),Z4056⟩,⟨Z968,(R u101 Z2000 101),Z3566,Z4138⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1245 57),Z2382,Z3918⟩,⟨Z479,Z1541,(R u37 (R u21 Z2716 21) 37),Z3999⟩,⟨Z697,Z1817,Z3158,Z4074⟩,⟨Z1007,(R u57 Z2074 57),Z3639,Z1007⟩⟩,⟨⟨Z176,Z1365,(R (R Z2482 u108 108) u128 128),Z3935⟩,⟨Z518,Z1585,(R u63 Z2824 63),Z4020⟩,⟨Z786,(R u37 (R Z1888 u5 5) 37),Z3321,Z4094⟩,⟨(R u85 Z1066 85),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3722,(R u85 Z1066 85)⟩⟩,⟨⟨Z289,Z1405,Z2619,Z3959⟩,⟨Z548,(R u37 (R u1 Z1666 1) 37),(R u57 Z2927 57),Z4038⟩,⟨Z921,(R u101 Z1934 101),Z3462,Z4116⟩,⟨(R u85 Z1112 85),(R u44 Z2239 44),Z3791,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1144 21),Z2276,Z3833⟩,⟨Z309,Z1411,(R Z2643 u113 113),Z3968⟩,⟨Z558,(R u101 (R u65 Z1698 65) 101),(R u122 (R u121 Z2975 121) 122),Z4043⟩,⟨Z932,(R u101 Z1940 101),Z3509,Z4122⟩⟩,⟨⟨(R u65 Z62 65),Z1216,Z2361,Z3886⟩,⟨(R u65 Z443 65),Z1519,Z2682,Z3987⟩,⟨Z645,Z1785,(R u57 Z3014 57),Z4062⟩,⟨Z980,Z2046,Z3574,Z4146⟩⟩,⟨⟨(R u65 Z126 65),(R Z1311 u58 58),Z2409,Z3924⟩,⟨Z496,Z1553,Z2771,Z4004⟩,⟨Z724,Z1841,(R u64 (R u63 Z3220 63) 64),Z4081⟩,⟨Z1015,(R u44 Z2121 44),Z3661,Z1015⟩⟩,⟨⟨Z183,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u57 Z2490 57),Z3944⟩,⟨Z529,(R Z1605 u127 127),(R u120 Z2904 120),Z4025⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),Z3341,Z4103⟩,⟨(R u21 Z1078 21),(R u44 Z2228 44),Z3763,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1167 85),(R u101 Z2317 101),Z3841⟩,⟨Z369,Z1447,Z2649,Z3972⟩,⟨Z586,Z1732,(R u122 (R u121 Z2979 121) 122),Z4048⟩,⟨Z943,(R u101 Z1985 101),Z3517,Z4127⟩⟩,⟨⟨(R u65 Z67 65),Z1222,Z2368,Z3901⟩,⟨Z466,Z1529,Z2687,Z3992⟩,⟨(R Z668 u69 69),Z1800,(R u64 Z3070 64),Z4067⟩,⟨Z988,Z2052,Z3579,Z4156⟩⟩,⟨⟨Z141,Z1331,Z2417,Z3928⟩,⟨Z500,(R u63 Z1569 63),(R u120 Z2792 120),Z4011⟩,⟨(R Z771 u80 80),Z1863,(R u64 (R u63 Z3268 63) 64),Z4085⟩,⟨(R Z1037 u92 92),(R (R Z2165 u105 105) u108 108),Z3710,(R Z1037 u92 92)⟩⟩,⟨⟨Z187,Z1396,(R Z2565 u58 58),Z3949⟩,⟨Z541,(R (R Z1653 u80 80) u92 92),(R (R u120 Z2909 120) u128 128),Z4029⟩,⟨Z883,(R u101 Z1901 101),Z3434,Z4107⟩,⟨(R u21 Z1086 21),(R u44 Z2232 44),Z3780,(R u21 Z1086 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1171 85),Z2341,Z3873⟩,⟨(R Z401 u80 80),(R u85 Z1475 85),Z2657,Z3978⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z1751,(R u63 (R u57 Z3000 57) 63),Z4053⟩,⟨Z954,(R u101 Z1996 101),Z3545,Z4133⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1228 120),Z2372,Z3908⟩,⟨Z475,Z1538,Z2693,Z3996⟩,⟨Z680,Z1811,(R u57 Z3111 57),Z4071⟩,⟨Z1000,(R u120 Z2057 120),Z3620,Z4165⟩⟩,⟨⟨Z161,Z1362,(R Z2434 u127 127),Z3932⟩,⟨Z512,Z1580,Z2804,Z4017⟩,⟨Z781,(R Z1868 u108 108),(R u64 Z3276 64),Z4089⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3718,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z261,Z1400,Z2615,Z3954⟩,⟨Z545,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u57 Z2923 57),Z4035⟩,⟨Z899,(R u37 Z1915 37),Z3456,Z4112⟩,⟨(R u85 Z1109 85),(R u44 Z2236 44),Z3786,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1199,Z2349,Z3879⟩,⟨(R Z405 u80 80),Z1500,(R u120 Z2678 120),Z3983⟩,⟨Z618,Z1763,(R u63 (R u57 Z3010 57) 63),Z4057⟩,⟨Z969,Z2011,Z3568,Z4139⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1248 57),Z2389,Z3920⟩,⟨Z486,Z1542,(R u101 (R u85 Z2736 85) 101),Z4000⟩,⟨Z704,Z1818,(R u64 Z3173 64),Z4076⟩,⟨Z1011,(R u57 Z2076 57),Z3652,Z1011⟩⟩,⟨⟨Z177,Z1366,(R (R Z2483 u80 80) u108 108),Z3937⟩,⟨Z519,Z1587,(R u120 Z2838 120),Z4021⟩,⟨Z788,(R u101 Z1889 101),Z3322,Z4097⟩,⟨(R u85 Z1068 85),(R u44 Z2224 44),Z3733,(R u85 Z1068 85)⟩⟩,⟨⟨Z291,Z1407,Z2627,Z3962⟩,⟨Z551,(R u37 (R u1 Z1672 1) 37),(R u57 Z2928 57),Z4039⟩,⟨Z923,(R u101 Z1935 101),Z3463,Z4117⟩,⟨Z1129,(R u44 Z2240 44),Z3792,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),Z2299,Z3835⟩,⟨(R Z348 u69 69),Z1412,(R (R Z2644 u113 113) u123 123),Z3969⟩,⟨Z559,Z1724,(R u122 (R u121 Z2976 121) 122),Z4044⟩,⟨Z934,(R u101 Z1941 101),Z3510,Z4124⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1217 120),Z2365,Z3895⟩,⟨(R (R Z455 u89 89) u105 105),Z1520,(R u120 Z2684 120),Z3988⟩,⟨Z647,Z1796,(R u57 Z3015 57),Z4063⟩,⟨Z982,Z2048,Z3575,Z4149⟩⟩,⟨⟨(R u65 Z128 65),(R Z1312 u58 58),Z2412,Z3925⟩,⟨Z497,(R u63 Z1560 63),(R Z2777 u56 56),Z4006⟩,⟨Z735,Z1851,(R u63 Z3237 63),Z4082⟩,⟨Z1022,(R Z2142 u58 58),Z3665,Z1022⟩⟩,⟨⟨Z184,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2547,Z3945⟩,⟨Z531,Z1606,(R (R u120 Z2906 120) u128 128),Z4026⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1895 101),Z3392,Z4104⟩,⟨(R u21 Z1080 21),(R u44 Z2229 44),Z3775,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1168 85),(R (R Z2325 u105 105) u125 125),Z3854⟩,⟨Z378,(R u21 Z1449 21),Z2650,Z3973⟩,⟨Z593,Z1734,(R u122 (R u121 Z2980 121) 122),Z4050⟩,⟨Z944,(R u101 Z1986 101),Z3521,Z4128⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1223 120),Z2369,Z3905⟩,⟨Z471,Z1530,(R u120 Z2690 120),Z3993⟩,⟨(R Z669 u69 69),Z1801,(R u64 (R u44 Z3071 44) 64),Z4068⟩,⟨Z989,(R u120 Z2054 120),Z3589,Z4157⟩⟩,⟨⟨Z153,(R u122 Z1333 122),Z2421,Z3929⟩,⟨Z501,(R u63 Z1571 63),(R u120 Z2793 120),Z4012⟩,⟨Z778,(R Z1865 u108 108),(R u64 (R u63 Z3270 63) 64),Z4086⟩,⟨(R Z1039 u92 92),Z2170,Z3712,(R Z1039 u92 92)⟩⟩,⟨⟨Z189,Z1397,(R Z2590 u113 113),Z3950⟩,⟨Z542,(R (R Z1654 u92 92) u128 128),(R (R u120 Z2910 120) u128 128),Z4031⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),Z3437,Z4108⟩,⟨(R u85 Z1103 85),(R u44 Z2233 44),Z3782,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1182,Z2342,Z3874⟩,⟨Z402,(R u85 Z1481 85),Z2662,Z3979⟩,⟨(R (R Z615 u92 92) u108 108),Z1753,(R u57 Z3001 57),Z4054⟩,⟨Z956,(R u101 Z1998 101),Z3563,Z4134⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1239 57),Z2375,Z3913⟩,⟨Z476,Z1539,Z2697,Z3997⟩,⟨Z694,Z1813,(R u57 Z3112 57),Z4072⟩,⟨Z1003,(R u57 Z2067 57),Z3632,Z1003⟩⟩,⟨⟨Z172,Z1363,Z2435,Z3933⟩,⟨Z513,Z1582,Z2806,Z4018⟩,⟨Z782,(R Z1869 u108 108),Z3317,Z4090⟩,⟨(R u85 Z1060 85),(R (R Z2218 u105 105) u108 108),Z3719,(R u85 Z1060 85)⟩⟩,⟨⟨Z262,Z1402,Z2616,Z3956⟩,⟨Z546,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u57 Z2925 57),Z4036⟩,⟨Z901,(R u101 Z1932 101),Z3458,Z4114⟩,⟨(R u85 Z1110 85),(R u44 Z2237 44),Z3787,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1206 u56 56),Z2356,Z3880⟩,⟨(R u1 Z408 1),Z1512,(R u120 Z2679 120),Z3984⟩,⟨Z619,Z1765,(R u63 (R u57 Z3011 57) 63),Z4058⟩,⟨Z970,Z2042,Z3569,Z4141⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1251 57),(R u63 Z2392 63),Z3921⟩,⟨Z488,Z1543,(R u101 (R u85 Z2742 85) 101),Z4001⟩,⟨(R Z719 u80 80),(R u44 Z1820 44),(R Z3183 u58 58),Z4077⟩,⟨Z1012,(R u57 Z2080 57),Z3654,Z1012⟩⟩,⟨⟨Z178,Z1367,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3938⟩,⟨Z522,Z1591,(R u120 Z2839 120),Z4022⟩,⟨Z830,(R u101 Z1890 101),Z3325,Z4098⟩,⟨(R u85 Z1073 85),(R u44 Z2225 44),Z3735,(R u85 Z1073 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1408,Z2630,Z3963⟩,⟨Z554,(R u37 (R u1 Z1677 1) 37),(R (R u57 Z2929 57) u58 58),Z4040⟩,⟨Z925,(R u101 Z1936 101),Z3465,Z4118⟩,⟨(R u21 Z1130 21),(R u44 Z2241 44),Z3810,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1157 85),(R u101 Z2304 101),Z3837⟩,⟨(R Z349 u69 69),Z1413,(R (R Z2646 u113 113) u123 123),Z3970⟩,⟨Z564,Z1726,(R u122 (R u121 Z2977 121) 122),Z4045⟩,⟨Z936,Z1958,Z3512,Z4125⟩⟩,⟨⟨(R u65 Z64 65),Z1219,Z2366,Z3899⟩,⟨Z459,Z1524,(R u120 Z2685 120),Z3990⟩,⟨Z650,Z1797,Z3052,Z4065⟩,⟨Z983,(R u120 Z2049 120),Z3577,Z4151⟩⟩,⟨⟨(R u65 Z129 65),(R Z1313 u58 58),Z2413,Z3926⟩,⟨Z498,(R u63 Z1563 63),(R u120 Z2790 120),Z4007⟩,⟨Z747,Z1854,(R u64 (R u63 Z3265 63) 64),Z4083⟩,⟨Z1034,(R u122 Z2160 122),Z3668,Z1034⟩⟩,⟨⟨Z185,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2562 u58 58),Z3947⟩,⟨Z532,Z1627,(R (R u120 Z2907 120) u128 128),Z4027⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1896 101),Z3394,Z4105⟩,⟨(R u21 Z1082 21),(R u44 Z2230 44),Z3776,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1169 85),Z2329,Z3861⟩,⟨Z379,(R u21 Z1452 21),Z2651,Z3974⟩,⟨(R (R Z612 u80 80) u92 92),Z1749,(R u122 (R u121 Z2981 121) 122),Z4051⟩,⟨Z945,(R u101 Z1987 101),Z3522,Z4130⟩⟩,⟨⟨(R u65 Z70 65),Z1225,Z2370,Z3906⟩,⟨Z472,Z1532,(R u120 Z2691 120),Z3994⟩,⟨(R Z670 u69 69),Z1808,(R (R (R (R Z3103 u92 92) u108 108) u123 123) u128 128),Z4069⟩,⟨Z991,Z2055,Z3602,Z4158⟩⟩,⟨⟨Z158,(R (R Z1335 u89 89) u92 92),Z2426,Z3930⟩,⟨Z502,(R u63 Z1572 63),(R u120 Z2794 120),Z4013⟩,⟨Z779,(R Z1866 u108 108),(R u64 (R u63 Z3271 63) 64),Z4087⟩,⟨(R Z1040 u92 92),Z2196,Z3713,(R Z1040 u92 92)⟩⟩,⟨⟨Z190,Z1398,Z2594,Z3951⟩,⟨Z543,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R u120 Z2911 120) u128 128),Z4032⟩,⟨Z896,Z1905,Z3451,Z4109⟩,⟨(R u85 Z1104 85),(R u44 Z2234 44),Z3783,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨Z35,Z1188,Z2346,Z3875⟩,⟨(R Z403 u80 80),(R u85 Z1487 85),Z2663,Z3981⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1754,(R u57 Z3002 57),Z4055⟩,⟨Z967,(R u101 Z1999 101),Z3564,Z4136⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),Z2380,Z3915⟩,⟨Z478,Z1540,(R u37 (R u21 Z2710 21) 37),Z3998⟩,⟨Z695,Z1814,(R u57 Z3124 57),Z4073⟩,⟨Z1006,(R u57 Z2070 57),Z3635,Z1006⟩⟩,⟨⟨Z175,Z1364,Z2463,Z3934⟩,⟨Z517,Z1584,(R u63 Z2823 63),Z4019⟩,⟨Z785,(R Z1870 u108 108),Z3318,Z4092⟩,⟨(R u85 Z1062 85),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3721,(R u85 Z1062 85)⟩⟩,⟨⟨Z284,Z1403,Z2618,Z3958⟩,⟨Z547,Z1659,(R u57 Z2926 57),Z4037⟩,⟨Z920,(R u101 Z1933 101),Z3460,Z4115⟩,⟨(R u85 Z1111 85),(R u44 Z2238 44),Z3789,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1213,Z2358,Z3881⟩,⟨(R u65 Z434 65),Z1513,(R u120 Z2680 120),Z3985⟩,⟨Z621,Z1773,(R u63 (R u57 Z3012 57) 63),Z4059⟩,⟨Z971,(R u120 Z2043 120),Z3570,Z4143⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2395,Z3922⟩,⟨Z489,Z1545,Z2753,Z4002⟩,⟨(R Z720 u80 80),Z1822,(R (R Z3208 u125 125) u128 128),Z4079⟩,⟨Z1013,(R u57 Z2083 57),Z3656,Z1013⟩⟩,⟨⟨Z181,Z1384,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3942⟩,⟨Z524,Z1596,(R Z2858 u127 127),Z4023⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),Z3337,Z4099⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u44 Z2226 44),Z3737,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z305,Z1409,(R (R Z2641 u113 113) u123 123),Z3964⟩,⟨Z556,(R u37 (R u1 Z1678 1) 37),(R u122 (R u121 Z2973 121) 122),Z4041⟩,⟨Z926,(R u101 Z1937 101),Z3467,Z4119⟩,⟨(R u21 Z1131 21),(R u44 Z2242 44),Z3823,(R u21 Z1131 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
