import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2614022 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539297) (lf 155655) (lf 155655)) (lf 1450033) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 7674566190327676371080) (lf 138548935098396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 68723570860085) (lf 136904298930391) (lf 8389566549)) (node (lf 8117288054694580748428) (lf 141300197744801) (lf 52232909938719) (lf 115457101795695841518534718)) (node (lf 127005338443943) (lf 7969930299079227113608) (lf 131407277777063) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (lf 106114751766697) (lf 14430134419) (lf 62129856716849)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 106115557138605) (lf 14967070931) (lf 8523800679)) (node (lf 14966579355) (lf 14295834821) (lf 140202699612319) (lf 141304358772929)) (node (lf 1044931881915957412) (lf 5167947789) (lf 66528037642313) (lf 3178813))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 12148170899) (lf 8117540287063797563540) (lf 8892402629997261095088)) (node (node (lf 954862087519248516) (lf 123158724870216) (lf 954862087519248516) (lf 954862087519248516)) (lf 69823350956091) (lf 68725718556701) (lf 17114833147)) (node (lf 88521357631633) (lf 56630687883271) (lf 123710025113761) (lf 3187075)) (node (lf 4094009381) (lf 7449731143) (lf 16175145129) (lf 3424585))) (node (node (node (lf 9887797121270329483268) (lf 1572928) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12752142502) (lf 999917878962176198) (lf 111830139851395718072385586)) (node (node (lf 120409073901723) (lf 131956831289446) (lf 120409073901723) (lf 120409073901723)) (lf 140200551866527) (lf 121510330736797) (lf 141304224768237)) (node (lf 95119098552453) (lf 44535120453701) (lf 15906709669) (lf 3522835)) (node (lf 3288719399) (lf 53331750395977) (lf 139104396091597) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (lf 62126769446957) (lf 132505178546321) (lf 140203907735727)) (node (node (lf 7674638256168252833928) (lf 117658348077086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723839311917) (lf 136903762026697) (lf 2040053)) (node (lf 8117414157133615890572) (lf 1153027620231151792) (lf 69825364418591) (lf 1153061709118423230)) (node (lf 11745419399) (lf 8560262142083443753096) (lf 1071984270166999238) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132504104607917) (lf 51132995625029) (lf 13577312605488242360368)) (node (node (lf 46732801122309) (lf 138550545711156) (lf 46732801122309) (lf 46732801122309)) (lf 139101174472877) (lf 1810525) (lf 13872496543863466164312)) (node (lf 1318945) (lf 117111747289221) (lf 9371954918371161194702) (lf 141304224686305)) (node (lf 1044931881915941000) (lf 15906513101) (lf 16175145191) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (lf 33538661834773) (lf 9003002018649834291348) (lf 974965)) (node (node (lf 1302663) (lf 139651399532616) (lf 1302663) (lf 1302663)) (lf 69823216607263) (lf 139103322218715) (lf 17114816699)) (node (lf 123705863954577) (lf 127007486189767) (lf 141302345441441) (lf 3252619)) (node (lf 7315365933) (lf 14966989007) (lf 136905372803273) (lf 3244363))) (node (node (node (lf 112710479126669) (lf 1835104) (lf 112710479126669) (lf 112710479126669)) (lf 8120705065) (lf 66526426882133) (lf 2007219)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (lf 140200551768223) (lf 9298167940976811278492) (lf 9445872513900345131228)) (node (lf 11342749829) (lf 99135754527523827993837576) (lf 1099008067021586596) (lf 3195163)) (node (lf 7449468967) (lf 62127843385361) (lf 15906480301) (lf 3359067)))) (node (node (node (node (lf 2483134469) (lf 3178861) (lf 2483134469) (lf 2483134469)) (lf 91880723694654925561987088) (lf 5839167571) (lf 131407143362735)) (node (node (lf 10109185075051814354963) (lf 109962437656616) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 68723570745373) (lf 1117012018962530504) (lf 16980549845)) (node (lf 52231030431771) (lf 1153027620096835744) (lf 123710025195679) (lf 141304359002353)) (node (lf 1384489) (lf 1794255) (lf 1071983720075411622) (lf 3391789))) (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (lf 8855301943827497320616) (lf 102762974726248130400632852) (lf 141303419363505)) (node (node (lf 117110136283283) (lf 117660629778496) (lf 117110136283283) (lf 117110136283283)) (lf 139100905971869) (lf 68725718605909) (lf 136905574121688)) (node (lf 53328528793617) (lf 1630279) (lf 53332690051153) (lf 141303956250817)) (node (lf 1433773) (lf 15906611405) (lf 136905372803303) (lf 3522881))) (node (node (node (lf 110512261111943) (lf 3539327) (lf 110512261111943) (lf 110512261111943)) (lf 846776247694688404) (lf 12617996333166656897094) (lf 974931)) (node (node (lf 117658348568710) (lf 138552693194836) (lf 117658348568710) (lf 117658348568710)) (lf 12953575599) (lf 139103053766813) (lf 68727329366077)) (node (lf 123708011454621) (lf 127007083520135) (lf 9445746397715736690848) (lf 3449251)) (node (lf 15906250925) (lf 16040714439) (lf 1941613) (lf 3178833))) (node (node (node (lf 774704907479523460) (lf 2064508) (lf 774704907479523460) (lf 774704907479523460)) (lf 12685107379) (lf 53332287332425) (lf 1859795)) (node (node (lf 85837127663781805736280084) (lf 139654889193596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4362592305) (lf 53332690034719) (lf 9335178535360133824700)) (node (lf 12148056197) (lf 110514274869385) (lf 1099008067021340836) (lf 3522845)) (node (lf 12819243183) (lf 132505178595529) (lf 69826572574823) (lf 3277149)))) (node (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 132503030849705) (lf 14430150867) (lf 1144045712428351662)) (node (node (lf 14161191059) (lf 105565196386356) (lf 14161191059) (lf 14161191059)) (lf 139101174472891) (lf 104576584825608357357961242) (lf 16443416757)) (node (lf 10805829787) (lf 1459208065542299652) (lf 123710025097375) (lf 141304358969569)) (node (lf 97318121824421) (lf 6241787981) (lf 62129454243881) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (lf 3959857203) (lf 117112149942421) (lf 132507057660081)) (node (node (lf 117110136283269) (lf 136352327729216) (lf 117110136283269) (lf 117110136283269)) (lf 9298023808194401632412) (lf 68725987057741) (lf 8389615707)) (node (lf 53330676293661) (lf 47833655336967) (lf 12986944728738332016672) (lf 9482770506747171569856)) (node (lf 1417261) (lf 1695823) (lf 136904835915945) (lf 3211591))) (node (node (node (lf 110512261177481) (lf 1277980) (lf 110512261177481) (lf 110512261177481)) (lf 9002857884217955877012) (lf 122610110881991) (lf 1007667)) (node (node (lf 10404369013426366930962) (lf 139652339056726) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 140200686117039) (lf 139103322218701) (lf 14020088513050675216444)) (node (lf 1351717) (lf 1035941177416278150) (lf 1892579) (lf 3211529)) (node (lf 15906349229) (lf 1712209) (lf 1639378441399271468) (lf 3490133))) (node (node (node (lf 113810124972175) (lf 117658213859356) (lf 113810124972175) (lf 113810124972175)) (lf 9224227824150620029082) (lf 123709622509781) (lf 2007157)) (node (lf 88521223348365) (lf 106115691421873) (lf 69825498701903) (lf 14093884496544902529086)) (node (lf 1324083581899038726) (lf 128106595147913) (lf 108203214782563847118798886) (lf 3326241)) (node (lf 16040452263) (lf 132505178595473) (lf 69826572574767) (lf 3440993))))) (node (node (node (node (node (lf 141838207991812) (lf 3228003) (lf 141838207991812) (lf 141838207991812)) (lf 62125695688745) (lf 123709085556881) (lf 132507192058063)) (node (node (lf 7674638247921714299016) (lf 139648446742556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570860061) (lf 136903762043081) (lf 8389566517)) (node (lf 8117414157133615939732) (lf 106115557105825) (lf 69825364451359) (lf 141304358887615)) (node (lf 11342766215) (lf 8560226109437932765320) (lf 128108608413863) (lf 3375401))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (lf 97318390276241) (lf 14698569875) (lf 62129722499121)) (node (node (lf 46731190509587) (lf 126455917625396) (lf 46731190509587) (lf 46731190509587)) (lf 106115557138589) (lf 14967070875) (lf 8523800663)) (node (lf 12819095695) (lf 117111478853765) (lf 140202699579599) (lf 141304224751857)) (node (lf 8560081976655523119240) (lf 7315628109) (lf 66528037642281) (lf 3195197))) (node (node (node (lf 22541129293831) (lf 3539325) (lf 22541129293831) (lf 22541129293831)) (lf 1532083) (lf 9003002018649834406036) (lf 9445818464107209818288)) (node (node (lf 1302675) (lf 126457259802696) (lf 1302675) (lf 1302675)) (lf 69823350956079) (lf 105181121531399715726917660) (lf 16980599003)) (node (lf 106113677910173) (lf 12027736546106405347334) (lf 141302345490593) (lf 3195139)) (node (lf 3020201997) (lf 7449862223) (lf 16712016073) (lf 3490121))) (node (node (node (lf 86321394720901) (lf 1638472) (lf 86321394720901) (lf 86321394720901)) (lf 4362510377) (lf 1777753) (lf 2056437)) (node (node (lf 837756402579759250) (lf 136354877866086) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819226783) (lf 139103053717661) (lf 139105067180221)) (node (lf 11611218085) (lf 40136939708425) (lf 15637979301) (lf 3227925)) (node (lf 4228259887) (lf 62128917192781) (lf 139104396091565) (lf 3473751)))) (node (node (node (node (lf 9798992004) (lf 3424615) (lf 9798992004) (lf 9798992004)) (lf 62126769446953) (lf 132506252353681) (lf 132507191861423)) (node (node (lf 1204243) (lf 138549069316126) (lf 1204243) (lf 1204243)) (lf 68723839311901) (lf 136904298930377) (lf 16712114389)) (node (lf 1302559) (lf 1153027620231151776) (lf 69825364353055) (lf 1153061708313116862)) (node (lf 15503581351) (lf 181425459019852) (lf 1071984270166999206) (lf 3244331))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (lf 106114751733905) (lf 51132995510293) (lf 13577312604388730732592)) (node (node (lf 10182836931262867980292) (lf 139650057355316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 139101174472861) (lf 53332555817045) (lf 1153058410180968664)) (node (lf 35736342749213) (lf 13758931077) (lf 8265145767599913156766) (lf 141304224686273)) (node (lf 385069) (lf 14027432077) (lf 16712016103) (lf 3375425))) (node (node (node (lf 9740061023700435124228) (lf 3441023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4094074901) (lf 1761367) (lf 1007733)) (node (node (lf 14429708423) (lf 126458065109076) (lf 14429708423) (lf 14429708423)) (lf 12953575611) (lf 123709890977949) (lf 16846119099)) (node (lf 123708011454623) (lf 113812943986823) (lf 9445746397716005191888) (lf 3326211)) (node (lf 90673421238059478307602444) (lf 16040730831) (lf 136905372803241) (lf 3260747))) (node (node (node (lf 95118293049477) (lf 1884262) (lf 95118293049477) (lf 95118293049477)) (lf 4228358203) (lf 53332287348809) (lf 2056419)) (node (node (lf 33537319477275) (lf 139654083887216) (lf 33537319477275) (lf 33537319477275)) (lf 9371810785588751483038) (lf 1826911) (lf 9445872513900345131196)) (node (lf 99517413499013) (lf 99135754527527676485877768) (lf 1062977070576468132) (lf 3293467)) (node (lf 7449600047) (lf 62128917192721) (lf 139104127393965) (lf 3391835)))) (node (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (lf 91882494582086001678942224) (lf 6107603027) (lf 140203773255855)) (node (node (lf 1220755) (lf 126455112319016) (lf 1220755) (lf 1220755)) (lf 95507501207548606221221916) (lf 1117015867454570696) (lf 16980549813)) (node (lf 10551960982613844549658) (lf 1613893) (lf 123710025162959) (lf 141304359002337)) (node (lf 2751782921) (lf 14631420108) (lf 1908841) (lf 3178801))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (lf 8855234388183685070992) (lf 102762974708232082422267924) (lf 132507191877809)) (node (node (lf 99516339626117) (lf 123158187999296) (lf 99516339626117) (lf 99516339626117)) (lf 139100905906333) (lf 53332555767885) (lf 140754200363224)) (node (lf 53330676293663) (lf 47834058006599) (lf 12986944728738600517712) (lf 141303956119745)) (node (lf 1532077) (lf 14832738445) (lf 132506789404873) (lf 3547567))) (node (node (node (lf 92918464454789) (lf 1179664) (lf 92918464454789) (lf 92918464454789)) (lf 1098981675319574692) (lf 12618104422856315822162) (lf 974899)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 12953575583) (lf 123709890928845) (lf 68726792364093)) (node (lf 123708011454609) (lf 127008023109831) (lf 9445746396616225063072) (lf 3514795)) (node (lf 12684992677) (lf 13893165199) (lf 68727060930637) (lf 3375445))) (node (node (node (lf 9961593105864873598982) (lf 2080894) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12685107355) (lf 66526963769429) (lf 1859763)) (node (lf 85837127663781805736230924) (lf 4362592289) (lf 53332690001999) (lf 9445872510601273245884)) (node (lf 810742502202318980) (lf 119311039013063) (lf 1892455) (lf 3359007)) (node (lf 11879702671) (lf 114912858284177) (lf 62129856897103) (lf 3318163)))) (node (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (lf 106114751783057) (lf 14698586323) (lf 1974385)) (node (node (lf 1269907) (lf 109963242962996) (lf 1269907) (lf 1269907)) (lf 103916399665309) (lf 14967087323) (lf 8523817079)) (node (lf 14966595743) (lf 1459212463857246212) (lf 140202833862815) (lf 141304358969537)) (node (lf 128104984289447) (lf 7315529805) (lf 66527500755017) (lf 3424565))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (lf 3557187603) (lf 121510599237781) (lf 141303419117745)) (node (node (lf 810733704834072708) (lf 138551351017536) (lf 810733704834072708) (lf 810733704834072708)) (lf 9298010295745849426076) (lf 53332555702301) (lf 8389615675)) (node (lf 53330676293649) (lf 56629748359175) (lf 12986944727638820388896) (lf 9482770506746634698944)) (node (lf 3288703013) (lf 6376005711) (lf 128108608430249) (lf 3227975))) (node (node (node (lf 756683911430455428) (lf 1294366) (lf 756683911430455428) (lf 756683911430455428)) (lf 1098981675319459988) (lf 14967054551) (lf 811091)) (node (node (lf 102815008792731) (lf 136354475212896) (lf 102815008792731) (lf 102815008792731)) (lf 140200686117023) (lf 123709890863261) (lf 14020088513050138345532)) (node (lf 1315075283132653572) (lf 1035945575462789254) (lf 15906660517) (lf 3326221)) (node (lf 15906218125) (lf 53331750412361) (lf 16980517101) (lf 3539285))) (node (node (node (lf 927837191354310790) (lf 126454307012636) (lf 927837191354310790) (lf 927837191354310790)) (lf 1548349) (lf 119311441764553) (lf 8389599349)) (node (lf 121506840682645) (lf 106115691421857) (lf 53332689936415) (lf 14093884496544902398014)) (node (lf 1324114368627269638) (lf 119310502109321) (lf 108203214755541699262988326) (lf 3227941)) (node (lf 16040583343) (lf 123709085556937) (lf 69826438291535) (lf 3473761))))) (node (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (lf 62126769446959) (lf 132506252353737) (lf 132507192058031)) (node (node (lf 7674638256168252850316) (lf 105563719991326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35738221977645) (lf 123709622493385) (lf 7852433461)) (node (lf 8117414157133615939724) (lf 141300197728433) (lf 69825364418639) (lf 1153061709118554334)) (node (lf 15503532199) (lf 8560262138234951729288) (lf 127008828350631) (lf 3522857))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 132503030833321) (lf 981902380739747986) (lf 13577312605488510992464)) (node (node (lf 46732801122323) (lf 131953475846196) (lf 46732801122323) (lf 46732801122323)) (lf 139101174472885) (lf 14698569883) (lf 7986798679)) (node (lf 14966841503) (lf 13490495621) (lf 140202699579551) (lf 141304224751841)) (node (lf 1044928033423917192) (lf 14027432133) (lf 62129453998121) (lf 3309885))) (node (node (node (lf 40134925950983) (lf 3359103) (lf 40134925950983) (lf 40134925950983)) (lf 1466515) (lf 9002984002601856041108) (lf 9445818464106941382832)) (node (node (lf 14429708435) (lf 131954818023496) (lf 14429708435) (lf 14429708435)) (lf 69823350956063) (lf 105181121517887267174711324) (lf 16980598971)) (node (lf 123705863954589) (lf 12027736550504854511622) (lf 123709890961569) (lf 3219847)) (node (lf 7315234853) (lf 7449731087) (lf 16712016041) (lf 3162443))) (node (node (node (lf 95117487743109) (lf 1736788) (lf 95117487743109) (lf 95117487743109)) (lf 8120705077) (lf 53332287348821) (lf 2007267)) (node (node (lf 981871590655615122) (lf 138553901154406) (lf 981871590655615122) (lf 981871590655615122)) (lf 17114325167) (lf 139103053652125) (lf 141304224653501)) (node (lf 99517145063557) (lf 99135754527527676485877828) (lf 15906414757) (lf 3293461)) (node (lf 3288719375) (lf 62128917192777) (lf 16980484301) (lf 3490135)))) (node (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (lf 62125695639569) (lf 8855446076609906966728) (lf 140203773452495)) (node (node (lf 1812111379) (lf 139648580960286) (lf 1812111379) (lf 1812111379)) (lf 68723570810925) (lf 1008925627905638600) (lf 16712114357)) (node (lf 34636831121435) (lf 9445602264933595480224) (lf 123710025195735) (lf 1148555359906676926)) (node (lf 15503515783) (lf 1695949) (lf 1044962122311188646) (lf 3309867))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (lf 132504104607913) (lf 102762974726248130400632900) (lf 132507192107217)) (node (node (lf 99516339626131) (lf 109964048269376) (lf 99516339626131) (lf 99516339626131)) (lf 103915996946589) (lf 68725987057755) (lf 140754200461544)) (node (lf 53328528793629) (lf 14295801989) (lf 9371954918371161129118) (lf 141304224555201)) (node (lf 483375) (lf 14832738501) (lf 15638257865) (lf 3408193))) (node (node (node (lf 92918464454791) (lf 3473791) (lf 92918464454791) (lf 92918464454791)) (lf 93091568025196665124454420) (lf 52232775721031) (lf 958547)) (node (node (lf 1761439) (lf 131955623329876) (lf 1761439) (lf 1761439)) (lf 106115691405471) (lf 139103053766869) (lf 1144052860663316666)) (node (lf 106113677893777) (lf 127008023060679) (lf 9445746397716005191840) (lf 3350935)) (node (lf 11879686309) (lf 14027448463) (lf 132506789159081) (lf 3293515))) (node (node (node (lf 112710479093893) (lf 1966192) (lf 112710479093893) (lf 112710479093893)) (lf 8254890043) (lf 66526963769431) (lf 2056403)) (node (node (lf 51129237069845) (lf 138555109113976) (lf 51129237069845) (lf 51129237069845)) (lf 1581121) (lf 53332690034775) (lf 9445872513900345000124)) (node (lf 12148121765) (lf 99135754527527676485861384) (lf 1099005867595432100) (lf 3326235)) (node (lf 7449468943) (lf 101553901350691461298487312) (lf 1135039063399170220) (lf 3440987)))) (node (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (lf 106114751783081) (lf 5704933395) (lf 1080995317645164718)) (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (lf 106115557187765) (lf 1117015867454554312) (lf 2007253)) (node (lf 86441664369572614550798350) (lf 46734412161093) (lf 140202833862871) (lf 141304359002305)) (node (lf 7046766601) (lf 1679437) (lf 66528037642343) (lf 3211569))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 8855301943827497320592) (lf 102762974726248130400518164) (lf 141303419347153)) (node (node (lf 117108525670533) (lf 126456722931776) (lf 117108525670533) (lf 117108525670533)) (lf 9298023808194401697964) (lf 68725987057749) (lf 2056315)) (node (lf 35736342732817) (lf 56630151028807) (lf 12986944728738600517664) (lf 141303419248833)) (node (lf 1532079) (lf 15906480269) (lf 132506789404841) (lf 3178821))) (node (node (node (lf 110510650499205) (lf 86871082516496) (lf 110510650499205) (lf 110510650499205)) (lf 1098981675319574676) (lf 12618104419557713788998) (lf 1007715)) (node (node (lf 32437673615379) (lf 131955757547606) (lf 32437673615379) (lf 32437673615379)) (lf 17114341567) (lf 139103322218709) (lf 14020088513050675347548)) (node (lf 1008894837821505680) (lf 127008023044231) (lf 1859683) (lf 3547567)) (node (lf 11611185293) (lf 16040845519) (lf 68727060930605) (lf 3391829))) (node (node (node (lf 113809185431687) (lf 105563585773596) (lf 113809185431687) (lf 113809185431687)) (lf 16845873339) (lf 66526426865737) (lf 1728691)) (node (lf 88521223397525) (lf 4362575905) (lf 69825498701911) (lf 2089087)) (node (lf 1368103) (lf 114912455614601) (lf 61029942616135) (lf 3522847)) (node (lf 16040468655) (lf 132506252353743) (lf 62129856897071) (lf 3375457)))) (node (node (node (node (lf 13221568645) (lf 3441009) (lf 13221568645) (lf 13221568645)) (lf 132504104607919) (lf 14295916691) (lf 62129856946257)) (node (node (lf 1466515) (lf 116560312827956) (lf 1466515) (lf 1466515)) (lf 139100906021045) (lf 16846135515) (lf 8121147495)) (node (lf 10671579279) (lf 117111747322053) (lf 140202699612375) (lf 141304358904033)) (node (lf 97318121808009) (lf 6241755205) (lf 66527500754985) (lf 3506485))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (lf 1482931) (lf 121510330671253) (lf 9445818464107210014928)) (node (node (lf 954848892909928580) (lf 139650862661696) (lf 954848892909928580) (lf 954848892909928580)) (lf 9298023808193998979228) (lf 68725987057693) (lf 8523833435)) (node (lf 10625612834976808796176) (lf 56630687948871) (lf 123710025212065) (lf 9482761497348356702400)) (node (lf 4094042157) (lf 7449747535) (lf 16712081641) (lf 3375433))) (node (node (node (lf 900799099506311300) (lf 1376296) (lf 900799099506311300) (lf 900799099506311300)) (lf 1466535) (lf 14564384967) (lf 811059)) (node (node (lf 120407194837147) (lf 138553498501216) (lf 120407194837147) (lf 120407194837147)) (lf 12819325087) (lf 139103322218653) (lf 114852565098911132447113276)) (node (lf 1315079681447600132) (lf 1035945575865442438) (lf 15235326117) (lf 3326223)) (node (lf 8707709976289488437388) (lf 62128917192783) (lf 16175177933) (lf 3359063))) (node (node (node (lf 82209907429028706310520840) (lf 131951865233436) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 35738222026805) (lf 136903762043093) (lf 8121131093)) (node (lf 121506572181645) (lf 106115691323553) (lf 69825498701855) (lf 14093884496544365527102)) (node (lf 11745435815) (lf 119311039013001) (lf 108203214782563847118569510) (lf 3326245)) (node (lf 16040452239) (lf 132505178579145) (lf 69826438291503) (lf 3490145))))) (node (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 62125695672361) (lf 123709085524113) (lf 140203907735759)) (node (node (lf 7674638256168252850312) (lf 116558836432926) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723839311925) (lf 136904298930389) (lf 16980582645)) (node (lf 8117414155484147122316) (lf 869299194305052832) (lf 52232641437727) (lf 1153061709118554302)) (node (lf 127004935774343) (lf 8560262142083443769480) (lf 131407143297191) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 1744981) (lf 13577312605488510992432)) (node (node (lf 46732801187861) (lf 136351522422836) (lf 46732801187861) (lf 46732801187861)) (lf 106115557073053) (lf 9224371956933029675162) (lf 2039929)) (node (lf 8191210140627843104910) (lf 14295867589) (lf 140202699514015) (lf 141304224751809)) (node (lf 1044931881915957384) (lf 14832771277) (lf 66527500509225) (lf 3326269))) (node (node (node (lf 40134925950981) (lf 3383707) (lf 40134925950981) (lf 40134925950981)) (lf 1482805) (lf 9003002017000365523092) (lf 9445818463007429755056)) (node (node (lf 1761427) (lf 138551887888456) (lf 1761427) (lf 1761427)) (lf 69823216705567) (lf 123709890978005) (lf 17114816731)) (node (lf 106113677910161) (lf 118211393167559) (lf 141302345474209) (lf 3227907)) (node (lf 4094009357) (lf 14027448519) (lf 15638012073) (lf 3195211))) (node (node (node (lf 95118293082253) (lf 1753174) (lf 95118293082253) (lf 95118293082253)) (lf 8120606761) (lf 48934106603593) (lf 2007251)) (node (node (lf 981886983952621714) (lf 139653412798566) (lf 981886983952621714) (lf 981886983952621714)) (lf 17114325151) (lf 8265136760400524181660) (lf 139104127525053)) (node (lf 12148088997) (lf 99135164195684672269221896) (lf 1099008067021586628) (lf 3162395)) (node (lf 7449485359) (lf 53331750363153) (lf 16980484269) (lf 3539287)))) (node (node (node (node (lf 4630585349) (lf 3506535) (lf 4630585349) (lf 4630585349)) (lf 62126769446929) (lf 8855378520966094717072) (lf 140203773452463)) (node (node (lf 3422724115) (lf 98967321215016) (lf 3422724115) (lf 3422724115)) (lf 68723570810909) (lf 1117015867454570708) (lf 2072821)) (node (lf 52231030448159) (lf 1153027620231053472) (lf 140202833862875) (lf 141304359002361)) (node (lf 1035923583082487942) (lf 1794253) (lf 1071984270166769830) (lf 3326251))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (lf 132503030800529) (lf 102762089264516544363790356) (lf 132507192107185)) (node (node (lf 117108525670547) (lf 116561118134336) (lf 117108525670547) (lf 117108525670547)) (lf 139100905971885) (lf 53332555816989) (lf 140754200461528)) (node (lf 35736342749201) (lf 954875284611965060) (lf 1843297) (lf 141303956250849)) (node (lf 163831125229612) (lf 15906480325) (lf 15638257833) (lf 3506497))) (node (node (node (lf 110510650499207) (lf 3506559) (lf 110510650499207) (lf 110510650499207)) (lf 103915996881045) (lf 103367511432038939215151174) (lf 1007735)) (node (node (lf 1761415) (lf 136353669906516) (lf 1761415) (lf 1761415)) (lf 140200686117051) (lf 121510733455517) (lf 2072701)) (node (lf 123705863938193) (lf 118210990497927) (lf 9445746397716005126304) (lf 3416479)) (node (lf 12685025453) (lf 14966972615) (lf 136904835670185) (lf 3342667))) (node (node (node (lf 112711552835717) (lf 2031736) (lf 112711552835717) (lf 112711552835717)) (lf 12819341499) (lf 66526426882121) (lf 2056371)) (node (node (lf 33537319477269) (lf 139654620758136) (lf 33537319477269) (lf 33537319477269)) (lf 35738356260897) (lf 69825498701915) (lf 9445872513899808129212)) (node (lf 11611185285) (lf 119310502125765) (lf 1099008066618687652) (lf 3440925)) (node (lf 11879702695) (lf 123709085573321) (lf 1957999) (lf 3178845)))) (node (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 97318524493969) (lf 6107619411) (lf 1144046262788145326)) (node (node (lf 12013707411) (lf 139649252048936) (lf 12013707411) (lf 12013707411)) (lf 106115557187741) (lf 6376104027) (lf 2007221)) (node (lf 10551960982613844549646) (lf 46734143692805) (lf 140202833862863) (lf 141304358969585)) (node (lf 89464347790445215167578120) (lf 5436448837) (lf 62129454243913) (lf 3326257))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (lf 1466419) (lf 119311307530389) (lf 141303419347121)) (node (node (lf 117110136348821) (lf 131954281152576) (lf 117110136348821) (lf 117110136348821)) (lf 9298023808194401697948) (lf 53332555767837) (lf 8523849851)) (node (lf 53328528777233) (lf 56630687899719) (lf 12986944728738600452128) (lf 9482770506747171700960)) (node (lf 12483674284) (lf 8707854109071898083468) (lf 136904835915977) (lf 3227973))) (node (node (node (lf 110512261111941) (lf 126453501706256) (lf 110512261111941) (lf 110512261111941)) (lf 1098977826827436180) (lf 12618104422856315822150) (lf 1007699)) (node (node (lf 10404224882845128286226) (lf 136353804124246) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115691307167) (lf 123709890928797) (lf 14020088513050675347516)) (node (lf 1008911880453079196) (lf 963883583378350214) (lf 23757373539) (lf 3383707)) (node (lf 15906218149) (lf 16040714383) (lf 1639371844329504812) (lf 3424597))) (node (node (node (lf 96217938927759) (lf 109961632350236) (lf 96217938927759) (lf 96217938927759)) (lf 16845889723) (lf 66526963769417) (lf 1126034062429536434)) (node (lf 103914654638235) (lf 11806208975238779502624) (lf 53332690001951) (lf 14093884496544902529118)) (node (lf 56628003266567) (lf 119310502125705) (lf 108203214782563847118798918) (lf 3244321)) (node (lf 12819226791) (lf 123709085573265) (lf 69826572574799) (lf 3408225)))) (node (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (lf 132503030849681) (lf 14698602707) (lf 62129856913489)) (node (node (lf 1728659) (lf 117659824472116) (lf 1728659) (lf 1728659)) (lf 139100906021021) (lf 14832853147) (lf 8121147479)) (node (lf 12819095707) (lf 13758963909) (lf 122610245099679) (lf 141304358904001)) (node (lf 792726454291169416) (lf 7315497029) (lf 57731273269289) (lf 3522869))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (lf 12550840499) (lf 9003002018649834406084) (lf 9445818464107210014896)) (node (node (lf 954862087519248530) (lf 116561655005256) (lf 954862087519248530) (lf 954862087519248530)) (lf 1564735) (lf 68725718556749) (lf 8523833403)) (node (lf 10625756950164884652048) (lf 56630151012359) (lf 123710025179297) (lf 3162371)) (node (lf 7315267629) (lf 6375989319) (lf 16175145161) (lf 3408201))) (node (node (node (lf 1155085) (lf 1474612) (lf 1155085) (lf 1155085)) (lf 1564839) (lf 14967038151) (lf 679987)) (node (node (lf 120407060603027) (lf 139653010145376) (lf 120407060603027) (lf 120407060603027)) (lf 17114325179) (lf 139103053717709) (lf 14020088509751603462204)) (node (lf 99517413531813) (lf 1646665) (lf 15906709701) (lf 3522833)) (node (lf 1433647) (lf 53331750412305) (lf 16175177901) (lf 3408215))) (node (node (node (lf 6493974569610265067656) (lf 136349911810076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723839311931) (lf 123709622509769) (lf 8121131061)) (node (lf 6936696433977169445004) (lf 141300197744817) (lf 69825364451415) (lf 14093884494345342271550)) (node (lf 96218610196615) (lf 8560262142083443769540) (lf 108203214782563297027211302) (lf 3227943)) (node (lf 8781505959783715618958) (lf 114912724066449) (lf 13503521126143398363182) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ce23b8473117d 0x23d619b846b089d 0x23de19e84f3089d 0x946128866904b5) (w 0x1bea12dc0b302ca 0x104422948f98d6e 0x1b5432b842c91f7 0xb3c16c81b691fb)) (q (w 0x194432b86fa859f 0x24062dd838291ff 0x114622b865108a1 0x115e37986630ddd) (w 0x1f72377c52308c1 0x240e3de86f3908e 0x20f441d490588a2 0x1b54484c7f7120f))) (q (q (w 0x15c2486c5351217 0xe4a2b5c56b0cca 0x3fc08183b30936 0x15c6339858a8767) (w 0x1c12487c5f10df1 0x176c37449118cda 0x38a489c6910d86 0xe4a07ac0f5012a)) (q (w 0x110248ac5170a1e 0x1ba2220c4490cce 0x245e34884498d82 0x246620884670861) (w 0x20e448dc8471089 0x2e41918444923b 0x1a1c3878448923f 0xb3416b81b68893)))) (q (q (q (w 0x218c2448864859b 0x122c43442d790de 0x248e437892190c6 0x24964228847104d) (w 0x249e36087150dd9 0x1f74494c8470fa5 0x24b641b87c69257 0x249a497c6c10dd9)) (q (w 0x1fd2498c2a50d26 0x24d64228933908e 0x208c33049378a72 0xabc37646618eae) (w 0x18a2411c7130d82 0x20843f149398b2a 0x173c359493b901a 0x24fe41e87d4927b))) (q (q (w 0x170c43749418fee 0x1f724a2c8631287 0x251e22789339266 0xd344a4c1850b19) (w 0x1ff63ff87fc9297 0x253617b85390f5e 0x253e42787fd0a6d 0x1f5a4a8c6870d5d)) (q (w 0x195c37b4953905a 0x255e18e843e92ab 0x1eaa4acc6c10dd5 0x1c4c497495b908e) (w 0x17262e486b2925f 0x206a4aec221036d 0x1a44467495f908e 0x1a4444e49618d0e))))) (q (q (q (q (w 0x1fcc3e6489d8d26 0x258e0d7838b0f1a 0x9524b2c609036d 0x2a4b3c0b10482) (w 0x8b418449698162 0x25b61a7800a92d7 0x10d24b7c15f04a1 0x1e3a217c42f0c9a)) (q (w 0x14ea3c7c1af0e9a 0x1a4c37649718fee 0x8f412a49738562 0x25de0e681b692eb) (w 0x14ea3ccc83d0f31 0x2bc22049799282 0x9524bdc31d09c2 0xb7c0db497d8562))) (q (q (w 0x256e4ad884485bf 0x1f6221ac9790869 0x1c3c356497f8ffe 0x260e25a88709303) (w 0x20aa2a1c5430dd9 0x24fc4144985905a 0x26264238806930f 0x129a4c5c6bd0df5)) (q (w 0x176c31f498d8d86 0x26462688392931f 0x21124c9c78d035d 0x61c0d3495f92be) (w 0xf4430c41878b76 0x265e0e781b6932b 0x266624d83ad0725 0x129a4cdc6690dd1)))) (q (q (q (w 0x1aa206fc42301be 0x894323499d930e 0x114a4d0c5e3133f 0x1d5c3ee884511fe) (w 0x268e23685390fea 0x25f611e869312f9 0x11424d1c4f51345 0x8b40d349a588da)) (q (w 0x8c2b649a78b9a 0x20b441f49a9804a 0x26b605c89689357 0x1ac24d7c4bd0db1) (w 0xc8422249b18d16 0x26d62c186b09367 0x110a4dbc68908c6 0x1b624ccc4451332))) (q (q (w 0xea42b349b98c9e 0x218c23888649377 0x26fe34486b0937b 0x27060fb81ef060d) (w 0x15b24e1c6870d61 0x122435849c58642 0x271a4e4c68b138f 0x216a4e3c68b0b06)) (q (w 0x24b440a49cb8266 0x214a496c5ff0716 0x1f824e6c129010e 0x274642589cf905a) (w 0x1a2c4da49d3889e 0x275641687c0936b 0x14e44ebc36b0ff2 0x276e360870493b3)))))) (q (q (q (q (q (w 0x14e402080491399 0x27363de87f506d6 0xdac113804910a5 0x1d1a4e6c7bd139a) (w 0xc4c2b349dd904a 0x1ef44e683650bda 0x27362d283e50c36 0x277e3ab87dd08a1)) (q (w 0x273627a8331139a 0x1f143a087b50635 0x75c2f6431b8716 0x6a24f0c5670ada) (w 0x278e2f681d103ae 0x27344f2c18510b9 0x1ab41c688610e4e 0x218c1ab83d3078e))) (q (q (w 0xfc2c289b7138e 0x11f4433868b0b06 0xabc0db49cd936a 0x179c011817293cf) (w 0x27a64d685670ada 0x9544f3c29d13cd 0x217c11e818b13d7 0x160c01f89e904c6)) (q (w 0x1bd4176873b0b0a 0x27a642e852f0c36 0xc4c482c90506c9 0x61442e85a513d2) (w 0x218c35683e5139a 0x160c19889b7138e 0x11f443384f50d16 0xcc448249cd936a)))) (q (q (q (w 0x49a4f4c86709ea 0x126429a80d30252 0x1f1c1c584ad082e 0x17fc42d88150e8a) (w 0x1bdc15f82c50586 0x1fb43fc884b11f2 0x34e35b84f50d46 0xe2c00189dd0f91)) (q (w 0x1d443f0845093bb 0x27a44f6c3e101a6 0x27a643384f50662 0x23e437b82c30bfd) (w 0x13d44f649ef8d6e 0xe7429949f190e2 0x1d5c3a887f501a6 0x114427a87dd0fc2))) (q (q (w 0xcc44f489f113e7 0x27a6438886709ea 0x21c427a833113e5 0x34c25c853293e3) (w 0xd9a069c4f50ff2 0x34c3a887c1032a 0x21c4431833113e2 0xcc44f489ed10ba)) (q (w 0xf3c1e983b910c6 0x219c27a803f06ae 0x1c8c430818510e2 0x15cc4e6886d0e62) (w 0x271c4da847d0d5a 0x34e3458583136e 0x1b620cac90b0a65 0x1b621b3c74f1076))))) (q (q (q (q (w 0x242e29d87c19212 0x24124e6c32d13c1 0x217442d85a509ee 0x2c1f281850186) (w 0xcc44f089cd0626 0x21b42c28583007e 0x27a611e8256920b 0x21cc38787171209)) (q (w 0xd5c1c686ad01a6 0x218c4da847d10ce 0x160c01f868b138e 0x13d422740d3936e) (w 0x17442b349058d46 0x1f5441e87be936b 0x112c24689be8f7f 0xd7c06985830a5e))) (q (q (w 0x27b6131885e938f 0x27c606e84d1094d 0x94a4f9c5e50ad1 0x117435849f582da) (w 0xa7c15981b693ef 0xace2728990853f 0x2c2f58025076d 0x36c04a8393036e)) (q (w 0xa7c084810501ba 0x1b0c06f41058566 0x1a403183930016 0x1bea082c2b3020a) (w 0x13f429c8991926a 0x1d343a549f9858a 0x1d3614582f68e97 0x13f44fdc0cd10b5)))) (q (q (q (w 0x2cc056800a93fb 0x8f4500c25513ff 0xa1c145885f10b2 0x90c33b4a0384f6) (w 0x6dc20f86cb140b 0x159c2ee85df0726 0x1ff429946cb8626 0x160c4fb4a07909e)) (q (w 0x271e34489c710ce 0x1bda4fbc6f31071 0x212c29986d50c3a 0x1d5c3a887f51072) (w 0x12d422787dd0fc2 0x1a8c27a86b70d02 0x1c6c393887310e2 0x1ffc3f24a098822))) (q (q (w 0x26d417a86de9417 0x20e421685350626 0x1a0420887d30fea 0x1a2417ac9df096a) (w 0x277e1988a0910c2 0x28363a087b50631 0xe54507c38b0f8a 0xb9c38686c70726)) (q (w 0x1f5c21684310026 0x26dc2c3883f0ea2 0x12d434084110692 0x13cc069886510e2) (w 0x219c27b885b09da 0x1b7a2c3c863069a 0xdbc3584a119406 0x277c2c38a11136a))))))) (q (q (q (q (q (q (w 0x21c439d8681096a 0x16142c1803f0a5e 0x21b450488610d12 0x271c431834d10ce) (w 0xcc44db80d310ca 0x216c0c581048b0f 0x4e4099885310b2 0x14d41ec83eb0252)) (q (w 0x21cc27a803f0a66 0x2b44be410590ce 0x277e061885a936b 0x19da4f6c9b513d9) (w 0x1b841c98107094a 0x15b42b385e50042 0x41c12181b6820f 0xa7c4d485670bce))) (q (q (w 0x1296059897c820f 0x2c358836f020d 0x6140c5885d13da 0x41425484b710b2) (w 0x113c3ee87570fea 0x1c3c43986a309ea 0x21b450488610b0e 0xd242c28583007e)) (q (w 0xd3443386890822 0x34c43289c710c6 0x23e2082c331136e 0x212c29a86d905de) (w 0x1d5c3a887f51072 0x41e22787dd0fc2 0x13d435b8681096a 0x218443988710d46)))) (q (q (q (w 0x41439887170e46 0x218c1a688670822 0x21944db8331138e 0x1a8c083410581a6) (w 0x12d434086b70822 0x217c3468a02820f 0x20e42c3c6d9050e 0x10c404680d68dc3)) (q (w 0x1f5c1c584130932 0x1d143a887690f8e 0x27bc36c8815107e 0x14d41ed813905de) (w 0x12d434086b70a66 0x35e47c82c50582 0x1fdc3a7883b0b0d 0x147c1c9839501ae))) (q (q (w 0x13ac47c82c510b6 0x35e25a86810d6e 0x161a177c6890d95 0x10b43eb8751107e) (w 0x35c328818b05de 0x1b843ab87e9108a 0x41c433834d10c6 0x21c435b8681096a)) (q (w 0x1c5c391886110e6 0x15cc198861b0e62 0x26dc2c28583007e 0xf3c27580d310ca) (w 0x1adc36a40d7820a 0xecc0c5829e85df 0x284094813910b2 0x1f4c3fa84310a6a))))) (q (q (q (q (w 0x128c22787dd0eae 0x1c3c43985290d46 0x4141e784eb0a5e 0x219c50488610822) (w 0x21b44e38863069a 0x26dc069886501ae 0xbd443843b38662 0x13ac2c285830766)) (q (w 0x219c5048861020a 0x21b44e38863069a 0x26dc069886501ae 0x19da06bc6890662) (w 0x14a425086c3047a 0x116435842f58896 0x1c3c17a88670767 0x1a14340885f10e2))) (q (q (w 0xeca17ac3cf0cf2 0x35c25a88710d0e 0x160c2c2810505ea 0xece06988650a5e) (w 0x75c1bb836f0051 0x1ac437889a900d6 0x90c14f800b036e 0x1b0c33b818b048a)) (q (w 0xecc1ab85290942 0x216443886870e1e 0x35c25484b7096a 0x14bc08283cf05ea) (w 0x21942c28583007e 0x1b0c33b403f81a6 0x12dc053843081a7 0x160c35640d78d0a)))) (q (q (q (w 0x1ab201fc689007e 0x1adc36c41058d1a 0xdbe484853a85eb 0x1ab21d9c2cb0615) (w 0x251c29a44598d0e 0x14a634486ac8943 0x20fc36a45858b06 0x161e21887d70ea2)) (q (w 0x18f2365c7c10a69 0x14d2370c64503a2 0x11f435547459266 0x1b240db47578d16) (w 0x1f062ea86d68ed3 0xb323e1c7ff0f85 0x50c188830f054e 0x24261f585388fd3))) (q (q (w 0x10c24a3c953107d 0x1f644d4c6d90cae 0x1e743a88753107e 0x1d1c00147518f36) (w 0x1a043a847498e92 0x1d4e34485668ea3 0x7de0fb81ef0611 0x19023cdc78f1031)) (q (w 0xe7c36a47d98ba2 0x6660cc856a9033 0x1f143a088110bad 0xf6432047418716) (w 0x26de11e82529023 0x6da3c2c7550f09 0x16941b541818302 0x1d543cf49c787ca)))))) (q (q (q (q (q (w 0x1e7e0b689b68eab 0x6ba4f6c0c70015 0x1f241c5478b8f16 0x280e14a81b693df) (w 0xa6e156829b036d 0x195c36c487590ea 0x1f5441d842d1413 0x208440f474f8e9e)) (q (w 0x18ac508c7fb103f 0x1c5c4744a138a76 0x1c8c4754a158e1e 0x129a475ca1511e2) (w 0x2856363852101ba 0x1ab250bc1d304a9 0x1c9c3564a198e46 0x179c2b44a1b8d0e))) (q (q (w 0x287e32c86fa943b 0x2802510c4b30859 0x1cfa500c23d0536 0x14d239fc003141a) (w 0x13d40834a0d896e 0x288e049800a820f 0x9e2500c18b1401 0x1b043834a258486)) (q (w 0x28a62088904944f 0x15b24f5c23d13d5 0x11f43584a2b865a 0x28be013800a945b) (w 0x110433a841d04b2 0xae2518c9ad0886 0x1d9a519c1d904ea 0x24cc29c4767906a)))) (q (q (q (w 0xcb42204a3588a2 0x28e61908388946f 0x19da51dc321087d 0x1c3251ec41d048a) (w 0x211c3c14a3f85c2 0x290639186448f07 0x104425b897901ad 0xa3c09686ca92f3)) (q (w 0x1e6c2ff4a438d06 0xa041de81eb0f37 0x1bdc47c81c90c3a 0x212c36a86d90a66) (w 0x211c41688390fea 0x1a8c51487dd0fc2 0x13d425a86b70d06 0x175414686d6948b))) (q (q (w 0x29264998532948f 0xad2525c9cf089d 0x1b2451f42b584e6 0x293634686b0947f) (w 0xae2501c2a11405 0x5c412b4a4f83a6 0xadc0d982bc94a3 0x1bdc4af8626856f)) (q (w 0x21a215ec5f90406 0x16144398719007e 0x294e20c84448b0b 0x295628482c50df5) (w 0x246452bc9470db1 0x1a0c14780a70982 0x19141d4863e94b3 0x28b63458a2c94b7))))) (q (q (q (q (w 0x6da52ec5c30d61 0x98410d822704e2 0x1c02138c30f0616 0x1c062f885770caa) (w 0x15da52fc171136d 0x298e22a8a618cb6 0xc3c185821b1405 0x299e260891894cb)) (q (w 0x1aba534c0930179 0x295c2184a6b8902 0x1adc537c4c114db 0x1bda539c68114e3) (w 0x8f41304a758be2 0x29e6260843094ef 0x26da53dc95f0c51 0x212a0b5c16b0d2e))) (q (q (w 0x121c3574a7d905a 0x2a063998a7f8d16 0x7c417581b30461 0xbae2ac858c8463) (w 0x140684a838b56 0x19a41304a85800e 0x7d40e78232950f 0x29aa544c30f0616)) (q (w 0x9bc15c4a8b8e66 0x2a3601180b3136e 0xe4c20f850d08c1 0x11fc1c083ef07f6) (w 0xb5428a8708951f 0x1e0e3c187dc9523 0x2a4e47d892b0861 0x1f942be87ff101d)))) (q (q (q (w 0x2a5e2d586ac952b 0x2a6614b82a7036d 0x2a5a54dc51b0e11 0x2a7e3998a9d8d12) (w 0x2a86352833708a9 0x11523c1c78308a9 0xcdc551c57d1276 0x1cbc2de8104954b)) (q (w 0x2aa62d58104954f 0x2aae04980230015 0x258a556c3d10c2d 0x15ea557c5fb0bfa) (w 0x1a243574ab18cb6 0xda255ac48b1567 0x15642c543699206 0x2076416881c9207))) (q (q (w 0x2ade2bc880b0c4e 0x119c48c892b08a9 0x246620886a5066e 0x14a2495c21d061d) (w 0xb4454c4ab98e66 0xeca55dc30f0622 0x8a410e81b71532 0x2a5422743b39576)) (q (w 0x216c43985090be2 0x2a5635282d305aa 0xc2c13081ef132d 0x14fc33786c9061e) (w 0x17c4439870b0e0e 0x118c54a8aa30bde 0x9c24cbc6a5066e 0xdac1f4885302a6)))))))) (q (q (q (q (q (q (q (w 0x11543ee88470f7a 0x2a5632a857684e3 0x1ffc425880f0e01 0x113c3f087e5105a) (w 0xb5442d88730a12 0x1c0635282bf05a6 0x265c0ba819304e1 0x164c2de886d0e02)) (q (w 0x248c19b84631572 0x1044352852f0d4e 0x121c4328a6b10ce 0x9c639986890d5e) (w 0x1b72380c4c10db1 0x16f44624947928e 0x29f653e880a932f 0x2032494c9291089))) (q (q (w 0x444078480d9042 0x9c4430410f821e 0xcc42c8427190d6 0x28453948218bde) (w 0x20b43f08452957b 0x16ac4df4abf9096 0x9541378a4e9583 0x7bc1874a4f84ae)) (q (w 0x280c11383109587 0x54c53282d9059e 0xb4411481b694cb 0x2b1618583110596) (w 0x2182563c18b04c1 0x20aa138c271153e 0x1aa44d5c6d91356 0x2b2633d86b7153f)))) (q (q (q (w 0x7bc385853f061d 0xb44390826103f2 0xcdc55884549597 0x1f74403886310ce) (w 0x2194423848508f2 0x2b2435484c1104e 0x5d40c5886b0b3a 0x118c33d823d04c2)) (q (w 0x8f456588730d36 0xb44151885904f6 0x217c15288711406 0x209a403c86f04ce) (w 0x1aa42288acb8de6 0x1912566c46f066e 0x13045644acf8b7e 0x15f2568c69b08d2))) (q (q (w 0x2b3a226c6f7089a 0x21b439a8ad3880a 0x2024424844d0be2 0x11bc41d8863107a) (w 0x1a6c33d8ac90db2 0x27c517444d8d6e 0x111256ac4430882 0x219c20c86770aba)) (q (w 0x12a4263844d0d9a 0x1a644d6825715aa 0x113643586f510e2 0x17c443685bf0ad9) (w 0xcc42bd857d0aaa 0x95c0128019151e 0x2c40481710d2e 0x20ec0638863107a))))) (q (q (q (q (w 0x2b2436c886708ea 0x113443284c115a2 0x6240f7886b0b3a 0x9840ba818b03f2) (w 0x9ec11e869b0d6e 0xb441518859052a 0xa94438867b1406 0x201c437826710be)) (q (w 0x174418983b6889b 0x20e43e986dd085a 0x104422987dd108e 0x266443284c108d2) (w 0x34443380710126 0x146c28a853d150a 0x13ac2a089150a2e 0x1a74331866d0d6a))) (q (q (w 0x21ac383870b061e 0x62c0fc818903de 0x21cc3908a6504c2 0xb4433d8807089a) (w 0xa84501887110b2 0x8f413d82a50546 0x1c6437826710be 0x29a2226c9250d51)) (q (w 0x26dc12a8a3102e2 0x5442a385490d2e 0x8f40c481f71382 0x114a0c4c26710be) (w 0x11a420886a91596 0xb440c482608a8f 0x626133885f047a 0x9e22a4c2cb036d)))) (q (q (q (w 0x1e7c42f455d81b6 0x1b760c481b704ce 0x11a4403c9d111f5 0x1a64438886511f2) (w 0x142436e88098d26 0xb2c067885b10ce 0x8f413082bf05a6 0x1b7634d826710be)) (q (w 0x982404c69b1011 0x113447c483b85aa 0x24c12a444d8d36 0x112c28480d11012) (w 0x5ac005480990b6 0x6dc4048867018e 0x29dc15f82d30596 0x8f441d88730dba))) (q (q (w 0x5ae0c4826710be 0x62600c801b04a1 0x217a36ec7211521 0x21bc13388098d2e) (w 0x8c01d8a22922b 0x5ac48a89b704aa 0x99c42f823d00e2 0x1c6138886110de)) (q (w 0x5ae35489870861 0x24562d3859d1185 0x1baa492c5d10add 0xcdc46249878bb6) (w 0x7c44bb48d591aa 0x266601c858c92ef 0x2706234899d14f1 0x151e33e869f0a8d)))))) (q (q (q (q (q (w 0x28c6332867304a5 0x15ba3a5c74b0005 0x2b0c1304a6583a2 0xb445014a8f85a2) (w 0x294634b8a509523 0x2952561c3370af9 0xb9416f4acb8d46 0xae60da82b885bf)) (q (w 0x1c1c568c1f904c1 0x1bfa56ac6c105ca 0x256e2f882f712b6 0x270633e84111381) (w 0x20aa50bca1704ad 0xb144ad481d903a 0x17c4313482b8a12 0x270634f89c095af))) (q (q (w 0x1ec256cc5ef0e19 0x214417b87b18f66 0x2b762338a7295b7 0x98256fc2c505ed) (w 0x2afc52a4ae1857e 0x2b8e35186b70a12 0x2b96429820d10d9 0x219c573c0cf13d9)) (q (w 0x1a8c2f88aa495d3 0x8f456a89e6954b 0x2bb63b4870695d7 0x2bbe01d803d1505) (w 0x2bc60a582cd061d 0x21b2579c5bd0d59 0x9a4437820b154e 0x16ac4354aa780e2)))) (q (q (q (w 0x10442c98aa515eb 0x6bc06a809095ef 0x1fcc3a3878d0006 0x1f243e6842b104a) (w 0x175430e838b06ca 0x1b6436b84bf0962 0x1d842bd865d0caa 0x1ecc41c87bd101e)) (q (w 0x1f943f388470ffe 0x11542f985f50fba 0x1a9434084111546 0x1405e4091866e) (w 0x11404840d58012 0xcdc3c18197008e 0x2194208886b0d4a 0x11e2c985ab04f6))) (q (q (w 0x344048c03b04c1 0xa6c05682e50cbb 0x193c47d4747847a 0xbdc36c80f10222) (w 0x1eb43ef883f0ede 0x1f543eb883d105a 0x216409584c114f2 0x5644f480a10e8e)) (q (w 0x2bac4388681008e 0x16f44368af710e6 0x118c082844b154e 0x2194208852f1246) (w 0x21bc34686af090e 0x1c442d827b04d2 0x3c6579886e808f 0x4ac351882b15e9))))) (q (q (q (q (w 0xac4575885910e6 0x29a2088c27b020a 0x21cc16f8a17055a 0x21b4088887115c6) (w 0x5d41308a8501e2 0x2a9c11e885b008e 0x219420884630896 0x21bc34686af090e)) (q (w 0x63a023c07104d2 0x98438581f90b02 0x21cc06482e70a36 0x118c57b810481e3) (w 0x285a088c68d0d5e 0x6dc4388859157a 0x9bc17189e70536 0x4422c0c27b047a))) (q (q (w 0x3c42c0826102ea 0x21b42088191008e 0x248c24388650b7a 0x41435784630a5e) (w 0x9a4437868d047a 0x24c32e404780e2 0x21cc0b6823d05be 0x137435a897281e3)) (q (w 0x2b8c55f88711596 0x2f407886a30a12 0x1044225885b0126 0x1abc231848710ca) (w 0x11c12a89b714be 0x9a4437868d047a 0x32400540f180e2 0x3c426ec0c30223)))) (q (q (q (w 0x21bc346804714be 0x1ac2023c07104d2 0x21bc2978923128a 0x197623388fa81e3) (w 0x1ac44f485630881 0x219424380b709ae 0xbdc09588590cba 0xb14351868d04f6)) (q (w 0x135e439885b0a12 0x158e2088467157d 0x2dc42c812b0e99 0x135c12a856310ca) (w 0x211c41687ab0fc2 0x142452a88451096 0x8f4346885b058a 0x135e43986b70d46))) (q (q (w 0x216453980a114a1 0x5d4552886b1402 0x160413080c909ba 0x8f4346841108ce) (w 0x26b4528456384f6 0x160611e80c909ba 0x219232ec82d1015 0x158e43985630b02)) (q (w 0x135c2b18a5f09b9 0x21c443680f10b4a 0x11c38c87250e5e 0x1c4134886f0d1a) (w 0x4ac56d4047954e 0x17c435088590df2 0x2b04528886b0166 0x33c063800b058a))))))) (q (q (q (q (q (q (w 0x216c35b823d04f6 0xfa442940f190e6 0x3c452f8ae689af 0x1c9443887190902) (w 0x1a34535872f10da 0x2a9c0238867019a 0x11e038826910de 0x1da2038c4d50885)) (q (w 0xa640db40f183ea 0x19ec22645638552 0x1a140538a78889b 0x6c40da82ba8b03) (w 0x158c0fa8a26836b 0x1d1e33787068577 0x292a3a6c4111525 0x1dd23b0c84b0a12))) (q (q (w 0x99c437476f8f66 0x17223c1c85f0eeb 0x11c42f478d8916 0x1e0c13182708f93) (w 0x2952023c7c9008e 0x18243b442718d6e 0x283a3e4c70b0e12 0x8a418847d58ba6)) (q (w 0xb8438447d78542 0x26da170c769036e 0x1b8c51947dd8d1a 0x1e36397878c8dc7) (w 0x61a3f0c6931045 0x1a3c4f9418780a2 0x1ffe34a89c48fcb 0x28a2405c68f1439)))) (q (q (q (w 0x1a54515480f88ca 0x20ae35288f49047 0x23da416c6a1121d 0x1a6c37d48458d4a) (w 0x23de3408a7891eb 0x2b22138c6a304e1 0x119408349738d36 0x25e62328978820f)) (q (w 0x27324d1c69f1345 0x119452249c58d2a 0x27a625e8a42939b 0x27aa2c3c6810b0d) (w 0x1a9456649eb8d26 0xaee18282ba93e7 0x2a92182c6a112b5 0x1d0c001495b8b2e))) (q (q (w 0x1d0e3c381ae8007 0x72a0d7c789035d 0x1f141c541cb8f22 0x1e263e3838a8f0f) (w 0xe2a3c8c7cb0715 0x1f3c1c547c58f9a 0x1f1e3f584988717 0x155a24cc7ed0931)) (q (w 0x20142ab47cb9006 0x1dce42387728aaf 0x1f1a0e5c83d0395 0x1ecc3b847c7907a) (w 0x1d7e3d9875e8ee3 0x1e1a3a1c8350e85 0x20dc3d14787906a 0xe41b80028f47))))) (q (q (q (q (w 0x1e220d7c837035d 0x20943b14789906e 0x1dee412877a8ec7 0x1eda3bfc8250efd) (w 0x20943dd47b3904a 0x1eee41287ca8f6f 0x1d923c8c8170f21 0x1fcc3b547658fe6)) (q (w 0x1f163f987c48ed7 0x1df23aec7a90eb9 0x1ea43b6477d8f52 0x1e063d487808edb) (w 0x1d6a3d3c7a90f4d 0x1ea43bc475b8f52 0x1e5e3d487968ef3 0x27e23d4c68d14bd))) (q (q (w 0x166c4f947cb8266 0xaee17c82ba8f9b 0x1f3e20285bf1471 0x95a3f5c1d90dd9) (w 0x1fce11e87ed82ca 0x11a447d48038d26 0xfd42a548058d3e 0x1aa440e862a902f)) (q (w 0x3c240ec5a107d2 0xb6418740f1839e 0x152215dc5630576 0xc44185821b044e) (w 0x20d6168830e904b 0x20de41285630436 0x94a15dc2bb0615 0x104c4ee483d8046)))) (q (q (q (w 0x1b043844415882a 0x89c10d81b6908f 0x27e615f830693e7 0xe2a4c5c4ef1315) (w 0x1c12500c3dd07c6 0x27c250ec5ef09d6 0x147e361851f083e 0x17663e288130bb1)) (q (w 0x13bc4c589350a69 0x13bc29a49f18956 0xb4c16a888c9453 0x246c47f84309457) (w 0x14d43fb87f5127e 0x28e628e83929467 0x211a521c6c50dd9 0x291638a852505b6))) (q (q (w 0x1bba257c4af1451 0x137c4ab46ef868e 0x18c02a808892af 0x28a638a884680ab) (w 0xc32525c5d10c49 0xb1c37d4a5585b6 0x29ae067800a94bf 0x1e863a187a10525)) (q (w 0xb5439b426d84da 0x1b5253cc311060e 0x1b62136c6df04da 0x1a6448f4a938d76) (w 0x78c0f386f8923f 0x2a8e38a895883c7 0x1f4252ac71f14a9 0x1c444ed47d18f0e)))))) (q (q (q (q (q (w 0x2a9e1738846954b 0x1f2255ec1f913cd 0x1c7c16a83090542 0x6f60de86de9593) (w 0x25d252ac14314a9 0x1912566c693054a 0x36408a4adb8c02 0x1a4c15289b695eb)) (q (w 0x2be606c811295ef 0xe0a57dc419088d 0x6fc0de4afd8812 0x1c34300873c837b) (w 0x1afc37c473d8e12 0x1e41fc808495ff 0xfe640985d680f3 0x2c06302818b0b15))) (q (q (w 0xb5456482290f91 0x1a842ff4ac98e3e 0x1c32581c6fb0dfa 0x275c29d4b058cd6) (w 0xb0435f8b0293af 0x1e263c48963102a 0x1bf637f864f0df9 0xb3c3e446ff9236)) (q (w 0xb3c5764b038e3e 0x2bb638f8229043a 0x1a6415180b712e9 0x24464888460960f) (w 0x1f12584c6c50dd5 0x27ba585c4f909de 0x1fd2586c4f909de 0x11f422146ff8dfe)))) (q (q (q (w 0x1c3c4ac4b0f8832 0x8a410e81b69623 0x2c560a683109627 0x21258bc3470725) (w 0x106448f4b19843e 0xe1c00e837e9637 0x2c760588444870f 0x14d458fc9410861)) (q (w 0x20f641e82549643 0xe02591c1fb0c29 0x24d437b4b25806a 0x1adc37b49358a6a) (w 0x178426f8916964f 0x2dc14d82548bc3 0x21c00b80849653 0x13ee27d8538810b))) (q (q (w 0x1182595c17d04c1 0x17bc2bc4b2d8a3a 0x1ad432a870d165f 0x209c48389890db2) (w 0x2cc634e86a91052 0x2a7e3288657153d 0x1fe432789850d51 0x162a599c5350d96)) (q (w 0x161637a85890b0a 0x109259ac2870dad 0x1ff44184b37813e 0x172624485c89673) (w 0x2542506c4731419 0x1c6435749518e4a 0xf3e1e7835c9677 0x5ae234841102d5))))) (q (q (q (q (w 0x1aa22a1c53d0a85 0xb5415d4b3d8b36 0x158c58988348577 0x26e2562cac50532) (w 0x20a44bf86a91082 0x11d435449b9927e 0x2bb63008aec967f 0x191a4ccc0371331)) (q (w 0xf2c4884b418bba 0x1c6c3574911878e 0x2d1634a84449687 0x2d1e379833708a1) (w 0x114a5a4c65708a5 0x114a5a5c5351266 0xa3c5994b4d8de6 0x14e25a7c67f097a))) (q (q (w 0x2a8a5a8c6a91672 0x18242b183090c5e 0x1adc4f44b53944e 0xd9c4244b5589fa) (w 0x12f414788f90d6e 0x2d6659c86a896af 0x289a15dc7150575 0x16843544b5b8e2a)) (q (w 0x2b163958ac496bb 0x2d7e2d083e516a1 0x1aba5b0c6a31695 0x26fa5b1c6870e4e) (w 0x1d6c0304b658b86 0x17cc19a857680c3 0x1d6e2f886fc866b 0x14ea5b3c2c509fa)))) (q (q (q (w 0xc2a5b4c6291422 0x28325b5c7d7059e 0x166c4494b5996b2 0x195c5a548919122) (w 0xdbc36f48938d96 0x17e435f896286df 0x113c37e86fb0782 0x111a1e0c6f31236)) (q (w 0x2ac44154b6d8836 0x2dbe3fa85329563 0x162a5b8c5610dd5 0x14e201fc589007e) (w 0x15a25b9c13309ee 0x1c5c5794b758ab2 0x16ac2ac875296ef 0x1dc0f7807e8ea7))) (q (q (w 0x2dee35188f896f3 0x2b425beca2f088d 0x2e45284ad183f6 0x2e0635288fa96ff) (w 0x2a0a5c1c3210881 0x8f40484b85831a 0x2bce3918af28123 0x1f2c3fa86571699)) (q (w 0x20ea3e5c6a30a72 0x2e1e0c5860f0e8e 0x249a5c4c03b031d 0x14d25c5c2ab09c6) (w 0x156401f49919322 0x1a2c2464b8d8b56 0x15da5c7c6ad0d66 0x1a8453a493b9276))))))))) (q (q (q (q (q (q (q (q (w 0x2bce3448af294eb 0x18925c8c5c31391 0x257e2f88a7512be 0x1d325c9c419087d) (w 0x120c3584b958d46 0x1da25ccc5c3172f 0xb7c385870915a2 0x2e760598a509737)) (q (w 0x1c224fac2a113e9 0x121451d4b9f8e36 0x2e0e2428b829477 0x298e379898914c5) (w 0x63a4bbc2cb12ed 0x25dc4db4ba183de 0x2e8e202864692ef 0x1e7a41bc153106d))) (q (q (w 0x10444ad4ba5855a 0x2e9e2ac867692b7 0x942214ba98d12 0x2eb63458bab887e) (w 0x2e325d7c5c30d55 0x4e429a4bb18bde 0x2ece23284f5096e 0x1bb25dac1311211)) (q (w 0xc8c2204bb78d1e 0x59c1284bb9816a 0x2ef630087049777 0x2efe2ed868f0dd1) (w 0x181c5e0c5170e15 0x2f160eb81729787 0x1bb25e3c2ab08ad 0x2f2e3478bc98556)))) (q (q (q (w 0x1baa28dc51b0e15 0x179c34786c10552 0x1c63488070979b 0x11125e7c70f108d) (w 0x14d25e8c443075a 0x1a3412a4bd38266 0x2dde3448b7697ab 0x11825ebc7190d59)) (q (w 0x106423e8bd9807a 0x120439786aa97b7 0x2f762ed85688d57 0x95a5efc5e902e5) (w 0x2c8c3844be182ce 0x1a544d94b238e0a 0x11ec34889569367 0xfc41c449578832))) (q (q (w 0x2f961398bb697c7 0x110a5f3c22d0c8d 0x176c5844be9883a 0x76e0ed85ec9613) (w 0x15b25f5c41d1365 0x14344c64bed8ab2 0x261e3478986931b 0x2a5c5c6911715)) (q (w 0x19b43744bef97b2 0xe941d4843f17e3 0xa243e043a58d22 0x83c1f486288513) (w 0x1f060ec85ec87d3 0x1bf25f9c20b0c51 0x17143584bf5926e 0x2fe61f8864497ef))))) (q (q (q (q (w 0x11825fdc60b0c7d 0x26742164bfd86b2 0x2e4a5ffc4b5133b 0x19c42b34b938642) (w 0x300e36086dc9803 0x19c42b68bc50acd 0x6140d24bc58cce 0x2cfe33e8b3e980b)) (q (w 0x1aba603c1690ad9 0x2862604c6870e1e 0x1a4421f4a198d0e 0x1c4c48b4c0b89aa) (w 0x16c450c4c0d89aa 0x8f434b82568b63 0x692608c167181f 0x15c0d24c1380a2))) (q (q (w 0x185a60bc5bb182b 0x8fc1294c1983ea 0x8544ae4c1b82ce 0xf4401c835c92bb) (w 0xe2a60ec37f0712 0x5ca60fc3a3092e 0x7a40bc4c21804e 0x2522611c5770af6)) (q (w 0x2dc12b4c258ab2 0x24d2613c68b047a 0x30ae25a8c298d6e 0x115a19ac5970669) (w 0x1d2a616c2ab0e56 0x1d3a617c0a50152 0x107c4c6474f896a 0x1684470498d8992)))) (q (q (q (w 0x9bc0db4c318b36 0x30ce37686e903b2 0x5e0108017033d 0x30d60118019033d) (w 0x2cb25c9c6951725 0xa3c4d74b2d883e 0xa3436c49af8d6e 0x30962d78c24986f)) (q (w 0x199433582ab0dd5 0x7f41eb86149873 0x30ee3378a8e83fb 0x30f625e828b0d95) (w 0x275a61fc1cf1869 0xb445954c4187ca 0x21c07c80829887 0x1a6405c87ec8107))) (q (q (w 0x1fb635a89aa81f3 0x2bda4d5c47b1635 0x640d24b1b82ce 0x7c40d04c4582ca) (w 0x60c04d80d0988f 0x240e0c589029893 0x25542294c4b95a2 0x31362e286ac92ab)) (q (w 0x26ca627c16d1015 0x1c2a628c41908f6 0xcba629c5ef09d6 0x13d437b4c55875e) (w 0xa5460d4c578d6e 0xb3c4954c598d2e 0x1f5e5b587d71406 0xd5a495c6f31349)))))) (q (q (q (q (q (w 0x111a5b5c58b07a2 0x2fe262dc3210d2a 0x5a40d44bf98c0e 0x317e121826098bb) (w 0x2efa630c5c517ad 0x18242b14c638e52 0x319e1cc84c498cb 0x154e20284850aa5)) (q (w 0xd5a2aec2430ab9 0xb545ad4c69807a 0x2694410895498d7 0x13d423682610ce6) (w 0x252e2ac894a9043 0x76a636c6c51409 0x1a1c58841db876a 0x2c3e3458b0e9623))) (q (q (w 0x2e4a5e6c7151799 0x12143e74b9388f6 0x2e9634b8ba48f9f 0xe9251dc6951475) (w 0x1a3c58443a5874e 0x306e34b8c1a9613 0x244a4a5c5af1295 0x1a0c4d74913899a)) (q (w 0x2ca634c8b28935f 0x26e20b5c69f02d5 0x193454f49b98cf6 0x1f5e38f87d6953f) (w 0x256a41bc72d106d 0x1a94531495b88ce 0x2d7e23b8b5e94c7 0x2cca4aac6a312a9)))) (q (q (q (w 0x13d43e54b338cf6 0x2d4e38a8b528f97 0x2cc2410c69f1041 0x1c0604b318cf6) (w 0x9a442e40bf817e 0x315e3518c568183 0x2e1a0b5c67d02d5 0x1a0c5ab4b8785ca)) (q (w 0x12ac259838a96af 0x224648a889098df 0x115a48ac5cb1431 0x172c35643af875e) (w 0x153c202849098e3 0xcdc2bb4c738a9a 0x31de19c845498eb 0x14ea016c02d02f1))) (q (q (w 0x10b259cc6a91672 0x1d2c39f838b0962 0x12fc40c842c98f3 0x2d7a63dc907127e) (w 0x13dc46c4c7d825a 0x13d444648d989fa 0x276a444c8d91112 0x24cc47d488d8e1e)) (q (w 0x236625a84650a66 0x10c421783170829 0x153a499c6d30ba6 0x18a22a7c40109b6) (w 0x2a6a0f0c1e103d2 0x6fc2ec4a9b85b6 0x1bf22ecc6250c52 0x13fc37b4a7b94f6))))) (q (q (q (q (w 0xfdc1c94c7f8d7a 0x19c42234c818806 0xe6429a44478cca 0x126c2954c838a72) (w 0x321e1ed8962990b 0x2902329c653143d 0x11f44334a1f8b96 0x287c4364a4190de)) (q (w 0xf64310886f10e2 0x287e10085ef0a72 0x17dc3c78c6f0a6d 0x14de0f382090c42) (w 0x1acc35886870e75 0x1bd4176861b0b8a 0xfc4724c898a5e 0x322e35886650d0e))) (q (q (w 0x1714646c463137d 0x287c648c86f191f 0x1e643fe87ad05ee 0x23e437e81330f3a) (w 0x21aa3ccc2c509fa 0x98c42e8b67030a 0x20043b781168f3b 0x17fc1ef83c50a72)) (q (w 0x28ca1efc4fd0dfa 0x1c8c46645ff98de 0x1acc4d88a1f91a2 0x2906520886498df) (w 0x17fc63782d71056 0x2abc64187f50de6 0x1e7410983df0bf6 0x23e447f81330342)))) (q (q (q (w 0x2174132864b1316 0x1e543c7820104c6 0x1bf40f381af102a 0xb1427e86fb0d7e) (w 0x5640dd8c8f0b8a 0x98c42e8799049a 0x1bec325865304ca 0x21720d7c2c509fa)) (q (w 0xf7e13181bb8b8a 0x118c16b83e51299 0x31c22ffc3051916 0x1e5634588710e46) (w 0x1e544688a1f08b1 0xf7c2ff845990da 0x99447c86fd0bde 0x4cc27e826310ba))) (q (q (w 0x21b22ffc1af058a 0x23e4438879595e6 0x543d983188f3b 0x320c21983e513de) (w 0x17dc6458463129a 0x17bc47f879d060a 0x192c4c588f90dfa 0x1ff43d6893f0df6)) (q (w 0x17fc2e282f70f5e 0x21743cc824d035e 0x194c099826504c6 0xb1427e86fb0c96) (w 0x44a00ac26510de 0x29457c40ed81da 0x1db43f780ed18ce 0x320c1de838b0f0e))))))) (q (q (q (q (q (q (w 0x1eac3b985350a72 0x21ba0d7c7af0ffa 0x98c42e430584ca 0x14b624d852c8bff) (w 0x452046c08d0225 0x1d9c3c380d9078a 0x322a06cc4c50fde 0x1bf42f78b670b8a)) (q (w 0x44e16284fd11f2 0x45663785cb10d9 0x11c446243c588c6 0x32341e285cb0b9e) (w 0x23e423185ff1912 0xf1618282c509fa 0x21b4262ca1910e1 0x171416284fd11f2))) (q (q (w 0x1dbc3b58af88ecf 0x14dc10488011326 0x4cc05380a50ece 0x79c37d86bf1316) (w 0x79e27e82c50dfa 0x114c29bc6a71481 0x14e43fa86f30226 0x1bf447f81330c42)) (q (w 0x2382089c4fd058a 0x172c2dc85cf11aa 0x1166225890508b2 0x14d464180ed01b1) (w 0x1bcc3b787f5011a 0x14dc08a408d8fce 0x79c089808d08b2 0x4cc2ff81af05ee)))) (q (q (q (w 0x262c47c86fd11fe 0xb1427e86fb0d7e 0x561e28305002a 0x23635885b910d5) (w 0x1994358845d10cd 0x6142dc803f0b1e 0x1a8c37e85ef10d6 0xb1427e80150d42)) (q (w 0x16bc2c540d98bfe 0x17fc076c559030a 0x1bf42f780d911c6 0x1a6c35084fd058a) (w 0x26c44de4015802a 0x6fc1fc40d988c6 0x1adc25686d70f8a 0xf9443684c50d06))) (q (q (w 0x36429c8c8307b6 0x93206cc4fd06be 0x1e3c61781590472 0x280440783410352) (w 0x214c29c886700b2 0x82410784630906 0x1a1c43686b1040a 0x12d42558871098a)) (q (w 0x218c4e488650d0a 0x241c3aa84fd01b2 0x1ff442589cf1092 0x17fc17b8201109e) (w 0x5442887b107be 0x14d206cc133058a 0x22c57a4113991a 0x84c00581ad03ca))))) (q (q (q (q (w 0x214c3b68797009a 0x218c1ed83e70716 0x219431181bf1392 0x27a425a84ad0dae) (w 0x22e27e86830d6e 0x83c431805910a5 0x22c262886d07ca 0x6c64685391906)) (q (w 0x21ac0c281a70342 0x44c131876f01b2 0xbdc10085ff07be 0x1ff416288510f62) (w 0x544248907109e 0x99443784fd0266 0x75c0e68640802b 0x23a43448c708117))) (q (q (w 0x1e2c3bf817881b3 0x45624089508227 0x2c820bcc3e50c51 0x2a0d6c4ed0956) (w 0x94c0c481af8482 0x126c1ea839283cb 0xec438a8b5b108e 0xa943498aa31262)) (q (w 0x8265e682ce83cf 0xeb41d741e783ce 0x115c36184e68427 0x31945ad43058dd6) (w 0x19cc3348924875f 0x69c02b800a878b 0x6820c3c5bb030e 0x266a1fcc1a70036)))) (q (q (q (w 0x135c43144598cde 0x1e0c42e448390da 0x135e0b7856a898b 0xce40bb85fd0af9) (w 0xe2c4f78c2f0f76 0x13b44f7417792c6 0xb7c38644e789e6 0x1d9e00c83808c43)) (q (w 0x162a01cc03906ad 0x1edc1a1476b8b52 0x1eec4f7476d93de 0x1e0e35b890e8ee7) (w 0x2ff23cbc6891731 0x258a3cccbdb0832 0x1c6c383479d8baa 0x1ebe5c482608f5b))) (q (q (w 0x11423d9c33706c9 0x9419747ef8662 0x15a461085669003 0x2146023885c902b) (w 0x235601280950015 0x135434884191755 0x23fe31d838291c7 0x2ac2482c6871301)) (q (w 0x1714428490f866e 0x1bcc4c4890e924b 0x6660cd8198921f 0x1b5a0cdc5f512c5) (w 0x12b4557494d8d6e 0x20ac32d8c749303 0x315c42589cf0cba 0x14ca4c5c6a109ea)))))) (q (q (q (q (q (w 0x274c53a499b89ea 0x197463a49b18d42 0x29d44d8884b0cb6 0x197619b85f10d42) (w 0x1bda4e9ca1102f1 0xfb24f4c4f90bf6 0xa0436b43ed8fa2 0xf744b147d18d76)) (q (w 0x1adc53a4a19895a 0x2906259853a943f 0x18aa551c0a11821 0xe643124ab18732) (w 0x20a448385d30daa 0x264a57ac82f103e 0xc3a57cc2c30582 0x104463d4b6785a6))) (q (q (w 0x28de05a8a369713 0xde61bc83710ad5 0x29d45ccc6550af1 0x2a43a44bdb8be2) (w 0xf0c1dd86288e93 0x1e443f884c28777 0x2bdc01180bc8987 0x17c42ec4791959a)) (q (w 0x80c0de826c8fe3 0x10141bf426d8c56 0xccc4ee4c658b66 0x79c4394317862e) (w 0x1632633c85f10e2 0x1afc52f4c6f831a 0x31ee566885e94bf 0x1afe35f826b0df5)))) (q (q (q (w 0xcce19983370ee5 0x80e10382030f15 0x81e25f84b113dd 0x21c42b1868f124d) (w 0x1e2e49888728ee7 0xc5e18a8339062d 0x1404052841108aa 0x1ca439588b28673)) (q (w 0x24c62ed8c2c924f 0x283c1cb839f0c55 0x140405483bb0672 0x130c1d18ab08673) (w 0x28a21ddc3bb092e 0x1cb446f462b85aa 0x1c5438988b29563 0x30b455888bc985b))) (q (q (w 0x30b655388849563 0x28a66168a2b1451 0x1dae2ac86010ed5 0x1152616c2d50e11) (w 0x1044617838b077e 0x21a4639886c877f 0x22ac38a8a28985f 0x13d443888610f16)) (q (w 0x99c2a384eb09ee 0x21a23c5c4a90182 0x1e2c0b54a29808e 0x1b04616478b9452) (w 0x159a639c8ab1132 0x2b344594c898cd6 0x11c06088dd1142 0x22ce3c580a104ce))))) (q (q (q (q (w 0x31ca645cacd10c1 0x322c45588990e2a 0x22cc27a88710182 0x151c275878b0142) (w 0x16a42b3478b84ce 0x4dc29d48998ab2 0x644367878a9167 0x22d416f873c98e7)) (q (w 0x322e3eb886c8e7b 0xc2c645871f1149 0x6e4439873d1456 0xd0c3dc87a30526) (w 0x13dc29784eb08aa 0xd0e13d84f509e6 0x10c0cb803100f9 0xa4c09e81bd0382))) (q (q (w 0x1d943b187a50eee 0x9b41a180010156 0x1ad435d812901de 0xe845c4853b0dbe) (w 0x10441cb8315073e 0x151c27b82670d4e 0x1d7c3c280130856 0x1bcc41489071066)) (q (w 0x207c41887fd104e 0x11a433e86a9105e 0x1cc03e40018d3e 0xa4c0d581bd038e) (w 0x10e0e2815c8063 0x1ce10681bd0bad 0x5ec0d581e10bad 0x1b7c0218073032e)))) (q (q (q (w 0x1aec29d813d0062 0x1154330836106c6 0x10443a580a3011e 0x1d7c3c284f704ce) (w 0x1ff441386f31066 0x283c417881f1062 0x1e043be875d0026 0x1eec1c587790f4e)) (q (w 0x43e2881309ce 0x1e2c3548829120e 0x31cc215869f08d2 0x151c27984ed0cfa) (w 0x45078c770322 0x1e2c35488270de6 0x1a7c33e84110026 0x13b42798c7308d2))) (q (q (w 0x2ffa000c1910a8e 0x43c580318cfa 0x644234869f0822 0x2a8450740019452) (w 0x14ec07786de8087 0x13cc0218397073e 0x4c25a854709da 0x20a448384110062)) (q (w 0x20c43fe88270de6 0x1a7c234867d0d52 0x4e009804280e7 0x217c4308c8b10e5) (w 0xe7c29d826d0252 0x207c0398013072e 0x20bc48386f30ffa 0x1aa441488271062)))))))) (q (q (q (q (q (q (q (w 0x10443c584b50062 0x99c234869f0cfa 0x13b427a84f30002 0x651481910a8e) (w 0x4e434814b10b5 0x443484b502d5 0x6443c5819110a2 0x10e42888688003)) (q (w 0x60c880c10001 0x30ba039cad10c41 0x1f6439886d0e3a 0x1b043f082df0e11) (w 0x21a443988710e26 0x442e408f90be 0xa8433189b68147 0x8f45cd8c2d02be))) (q (q (w 0xc3c364895c8157 0x21a40098721185a 0xe4a077c0a31456 0x1f42a786070996) (w 0x1b7a03ec86910da 0x1a5c13d8257078a 0x10b41898bbb02ce 0x1aa4414893f120e)) (q (w 0x11a434f867d0822 0x4f643880a10146 0x5aa0aec17d1405 0x182454c413d827a) (w 0x1c7c116870b14aa 0x1da42ae417b85b6 0x29e410a822112ba 0x1e720cbc14305b6)))) (q (q (q (w 0x1b7c0ef86bb073e 0x6ae13d8a990db2 0x14bc05186a7032d 0x21b40d580a710b2) (w 0x2164414890702f6 0x216c01880a70d52 0x19f4208887110be 0x13b405184690d3e)) (q (w 0xc627584f709e6 0x1c2c31f85df059d 0x21b403e822d0b82 0x1f643481510e42) (w 0xc42077c0ef10e5 0x140419c81ab0402 0x207c21680ef0a0e 0x20bc49f89070de6))) (q (q (w 0x1f43548829104e 0x1c84053885902a2 0x109c438886910be 0x13ac33e86a70896) (w 0x11a443980310146 0xc609e84110d3e 0xc2c1888221059d 0x58c2ef856880fb)) (q (w 0xc40b540ef8b82 0x58c2ef856a8063 0xc4430413d8b82 0x5ee16f87c88063) (w 0x65e166895d060d 0x21cc01884eb0c55 0x6ae14c895c8063 0x6f6167895d061d))))) (q (q (q (q (w 0xc4418582cb12b9 0x158c4ae88348383 0x21820e2c1c10532 0x5a40d240318062) (w 0x98408c8c48838f 0x9b60db824304f2 0x28a149c2870dbd 0x5ac05083399822)) (q (w 0x217c14386d88687 0x16bc5f6436190e2 0xe5e132885e86c7 0x96a018c3430062) (w 0x30c0be800b0536 0xd0e17382610192 0x176c2b5439f847a 0x17941c943a18b82))) (q (q (w 0x2164053885e878b 0xfcc1a489008857 0x139e2e68ba287e7 0xe7e445839f1101) (w 0xac4280c167136d 0x28c1cf88590d26 0xc425b84b509ee 0x8bc2e681a6873f)) (q (w 0x1a5c0b383628a9f 0x1c4e1cf88688baf 0x8f4051834310b5 0xd0e01884c110b2) (w 0x57c16f807304d9 0x8f44ba82510cc6 0x1cf616f8b2a80e7 0x1d2e11e82ad10ea)))) (q (q (q (w 0x60c1308ba505bd 0x1cc3aec0ad0016 0x8f4225874b04b6 0xab439e829a8ebf) (w 0x28a039c23d00e6 0x13ac01884c10ebe 0x1db23afc71302a2 0x207431389630bea)) (q (w 0x1b4c13f886d10a6 0x67c100822505ee 0xafc16f81b902be 0xac0c1803504c2) (w 0x20cc3d8823d01a2 0x9fe354882f103e 0x1aa441386f308aa 0x53c03980ad0ebe))) (q (q (w 0x11a434f867d0822 0xc405184bf092e 0xd0c085850709d6 0x1ce094844b0e26) (w 0x2a055c7210155 0x26c13086d38306 0x40c12881d505be 0x1d7412d823d0212)) (q (w 0x1cc11e874b04b6 0x130405180ab10b2 0x13ac01884a90e26 0xb7c14d896e8157) (w 0x26c08141d585ca 0x60c0be80d10536 0xb9611e81d504c2 0x88c13f812f10a5)))))) (q (q (q (q (q (w 0xb7c22a815f033e 0x2c0c18261006a 0x1bcc17280ad0166 0x1cc05586a9104e) (w 0xd0c085850710b2 0x1a7c33e84110896 0x12fc11e849708d2 0xc425484c10146)) (q (w 0x12a4275839f011e 0xa9c0de40738062 0x1f6390807d052e 0x47414f821700fd) (w 0x23e03181010212 0x21a2039c07310bd 0x6da055c031096a 0x17620dec219044a))) (q (q (w 0x1c44386886d0bde 0x216c55382e70d82 0x13cc27b84eb10e2 0x19f4354882f103e) (w 0x14c4259869f08d2 0x2ac4348031092e 0x9fe10783ba8157 0x218403ec15100f9)) (q (w 0x3094435429790b2 0x28c132829685cb 0x2182055c0730156 0x130413288710c56) (w 0x1cc01884eb0156 0x1ce34b85008063 0xb740db40ab8546 0xaac0e0429785c6)))) (q (q (q (w 0x6ac5b342dd82a2 0xc601888728357 0x151a1a1cc6710c1 0x88413640318062) (w 0x9b616a8309042a 0x211c51383d50a55 0xeee0af89b6873f 0x2240848217053d)) (q (w 0x2162280c3ff00d2 0x1ae43e3450793fe 0x10142e686448a57 0x1d7601a819e8e27) (w 0xcce25883330cc1 0x1d7e4308c7b10e1 0x65a3b1c18504c1 0x19cc13040db81b6))) (q (q (w 0x88406d8102832f 0x5f453b40db860e 0x1c4a3b2ca0305a2 0x1db611685cd183a) (w 0x1cb40a581ab0381 0xb7639682dc8357 0x1522166c2210599 0xa5c595454985a2)) (q (w 0x200c26e47778536 0x1e16061800a8efb 0x1df642d877d10e1 0x270442d80c90a0d) (w 0x1e2e01880a10a12 0x1e8e213800d14d1 0x283a3d2c34110d5 0xb923d3c50509fe))))) (q (q (q (q (w 0x115419887a71542 0x1bcc234869f0822 0x130c07480310f46 0xe7427a88270f16) (w 0x10cc28284ff02d6 0x20a449f84110142 0x11a434f80310d52 0x28e05183390cfa)) (q (w 0x31da172c5f90df1 0x1ca19cc8270de6 0xcca3c5c8e513ce 0x1a7c33e84110d6e) (w 0x28e05185468667 0x1e8e6128aad01d9 0x21b2051c0a310bd 0x1cb4394886104fe))) (q (q (w 0x1534438836d0096 0x51425f83990eb2 0x21a442d83bf0006 0x29405380a90856) (w 0x1bcc3e1881f0866 0x20c44178339127e 0x10443548829104e 0x4234869f0cfa)) (q (w 0x13d427580a3048e 0x12a401884ff0a12 0xd7c353844b0922 0x5146174003884e) (w 0x109c215886910b6 0xc4ce404b848e 0x11a434f867d0822 0x9fe13280a28007)))) (q (q (q (w 0x30c22a81870f49 0x36c54c821502fa 0x51413f886105a6 0x10ac42d83bf10c6) (w 0x24fc37984330142 0x12fc3548829104e 0x11a434f867d0822 0x13fc28480a3048e)) (q (w 0xe25480030062 0x12e43687290095 0x17bc2f880ed10d5 0xe8c1cc804b0c4a) (w 0x10cc05388710986 0x20a4417893f103e 0x1a9c208844b0d52 0x28c234869f0cfa))) (q (q (w 0x13fc28484f509d6 0x12e25480310a0a 0x36e43881ab10c1 0x21a44ce80030095) (w 0x11a434f867d0822 0x442e803109ea 0x12e39a83b28007 0x115418b823b0665)) (q (w 0x1adc5c484ff0d3e 0x19f423484110de6 0xc64006800a8477 0x1e1c3da80c90186) (w 0x13fc28286b71712 0x1aa441488270476 0x28c34f84690cfa 0x142442d80030062))))))) (q (q (q (q (q (q (w 0x5dc3ea423b8062 0x514025866110da 0x218412482810152 0x30dc434885b10b2) (w 0x25cc0b582ef06c2 0x142427a82470476 0x1b3c001850509fe 0x262435b8b89120e)) (q (w 0x20a449f8581104e 0x1a7c33e80310d52 0xe20880a308d2 0x9fc43480db10b5) (w 0xc018850909ea 0x62a3800110ba 0xe19b8369089d 0x3222018c26510c1))) (q (q (w 0x2efc2e085db0d1e 0x21c416e88588147 0x5de1cc836482d7 0x70455d82151531) (w 0x130414789468383 0x285c3bb423b8b02 0x92611e868d04aa 0x9fe2dc8b6b0b19)) (q (w 0x173c16ec48b0d61 0xc66556858a862f 0x2c0db809b04f1 0xce6245893c8667) (w 0x2fda1b0c68918c1 0xe4430a4369891a 0xe6633b870d084a 0x76e2b581db0051)))) (q (q (q (w 0x217a1d1ca110c51 0xa8c44243b39546 0x8f434682550492 0x282c42786fa8493) (w 0x1adc13088fb057e 0xa8c14d88bb02fa 0x8f412a86a312fa 0x7ac0e487a0877f)) (q (w 0xa8c3a588bc884b 0xa6c1dd44c381d2 0x21ba1ddc2e3052e 0x12dc58f45478002) (w 0x29ba3a5c4111766 0x2b623acc6b70516 0x1d74068477789d6 0x5f413083bb03e2))) (q (q (w 0xeee346823d0536 0x1cc056844b049e 0x151c3c3cc110ebb 0x97c61f82968f43) (w 0x21f42f88ab68f4b 0x174410086370aaa 0x15ac08281a90ada 0x1d6443d868d0b8a)) (q (w 0x3623acc6a30822 0x231c4ad88e90e5e 0x23943a588dd062e 0x6144f387591102) (w 0x1e94130817502fa 0x2a140b28019004a 0x304404980bd0f52 0x8f41d9844b084e))))) (q (q (q (q (w 0x3663d085470d1a 0x15f23acc72f18e1 0x15f62f8878314fa 0x24c05e87a501a1) (w 0x1e943d4800a8f4b 0x1e96049823d04c2 0x23fa3d3c4270179 0x1ab40d4873b0662)) (q (w 0x1bcc2e7831708aa 0x1a9448c87d31192 0x23c447384c111ee 0x12323dac4111106) (w 0x109c2258bf706c2 0x26242aa8b2e8f73 0x13ac3e98399147e 0x216426088f70e9a))) (q (q (w 0x6dc3b4886b0d4a 0x1ab40d48717039e 0x112c21387b90b9e 0x943da88710822) (w 0x279c3d38a850032 0x24c346823d049e 0x97c0c2817d02ea 0xecc1768c110f4a)) (q (w 0x112c2a387a101b2 0x1ea43d340d9884e 0x1e84608809301b2 0x109c60880d50a8e) (w 0x279c52740d98f42 0x2ac45c424f84aa 0x14241df40ab8002 0x8f412a82490986)))) (q (q (q (w 0x364055875d0d1a 0x1adc41d88ee8157 0x9ec50186d902fa 0x60c1994249847a) (w 0x5942a4826102fa 0x25d4128866302be 0x23dc4bf88410492 0x8f456688ed0982)) (q (w 0x210412480728667 0x23b426088f712fe 0xccc21380930f22 0x104400088b910fe) (w 0x280c2a48b2a8493 0x1a3411e8bd5142e 0x1d943d480bc8667 0x109c43083330126))) (q (q (w 0xecc06c80ab0492 0x18dc39d40ab90be 0x9262e78c1481b3 0x3132138c76104e1) (w 0xe6638d83338d12 0x118c2a3868d17ed 0x1ca055c0ab10be 0x1ab21d9c1670776)) (q (w 0x256c3c543bb8b72 0x31140ba817d030a 0x24c39280bd11d2 0x1d642e28c11020a) (w 0x123435843bf884e 0x112c1df83688987 0x4340886f0cf2 0x44378787084e)))))) (q (q (q (q (q (w 0x1ac4392848c86d3 0xda446385c5020a 0x1a0443786790896 0x3621b4c4270002) (w 0x5f40d4819913ce 0x2f46228057004a 0x30440b380730126 0x1e1c17686f5084e)) (q (w 0xda42e78317020a 0x366000886f0cf2 0x1d940be89e71175 0x24c1d980bd188a) (w 0x109c2e28c1100e6 0x1a0443780d90896 0x1c9447840d98002 0xc5e2e28361020a))) (q (q (w 0xffc1b0c35d0705 0x73c11a85ed071a 0x6140d4819913ce 0x311402b802502fa) (w 0x186c24680d5017a 0x1ac404988eb0766 0x30440b38073020a 0x1ca06ac3170b8a)) (q (w 0x36406a81998eca 0x4225842710de 0x228a06ac6810cf2 0x36653a86f71762) (w 0x36218bc1631015 0x228445584f5100e 0x1ab423187250e1e 0x24542e288a50d62)))) (q (q (q (w 0x1a0406a88a71152 0x2ac33c86490c96 0x1642a740ab8002 0x13dc0998b4a81ab) (w 0x8640bf81a681b3 0xda62f88a9482ff 0xece2ed85c10ad1 0x6da1dfc5e7036d)) (q (w 0x279c60d8a311016 0x153e0d281a903de 0x1aca324c14d060d 0x59c2a746798e5e) (w 0x2a844e8882c8a9f 0x15a40128c548d67 0x77c0db47178ada 0x1d860fa81868ebb))) (q (q (w 0x1e723b2c70f0209 0x1c9419c47878ba6 0x132c26d83928f17 0x136e16d8b9e8997) (w 0x4120e0c1510381 0xc7c2b5479d8b8a 0x15641d947a18bba 0x1e9e2e7848c8f4b)) (q (w 0xe141c483c706b9 0x241c3c38b348f6b 0x1f7c16182c10a0a 0x1adc55086b30cba) (w 0xb0e30683568583 0x171c0b483250ad5 0x9fe0c2827e8d67 0x13fc16047b98ab2))))) (q (q (q (w 0x3243dc886b0cba 0x112c436892310b6 0x17143588ae30d6e 0x1a1400084110d12) (w 0xb74439852f0156 0x1cbc38c86890b8a 0x26fa160c8710a8e 0x324416042dd8b8a)) (q (w 0x193c36542c18002 0x36606c81330f73 0x13d417a89f711f5 0x13dc06c47bb896a) (w 0x1f1e27b8bd281b3 0x2a0f6c1ed12c5 0x29c3a547c9807a 0xb04434474b8d0a))) (q (w 0xe341d483608fc3 0xc943598c0513c6 0x324005816900ae 0x2ddc246885b0186) (w 0x112c21387bb10e6 0x36434485c50d62 0x10443428287096a 0x6c3))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,19608222563470349995623340293432573960),(9,106113677393950),(10,4685909879624235917343),(11,792726454290980997),(22,1324083581899038729),(24,12885893173),(28,963883583378350217),(31,9187550532977523703905),(33,1376352),(35,1843241),(37,1085491218207735965),(42,62871559003799854209179781),(48,15089778950056423038980),(56,9335065929974743187604),(57,12617949353),(60,72845418376549429549342860),(62,1148541612990996637),(65,62870636581021727692275848),(66,7674638256168252850309),(69,8892402627796626940069),(70,1121530462130741350),(71,42041297915282864026091046714267992197),(72,12752167047),(81,9445872508950931865769),(85,761165517469425716),(95,116560313417877),(96,11275280449),(105,9335151503865624019122),(106,1085478022457639057),(107,102762273731957281459183645),(108,20771540433841510270124888224279527455),(109,1013402835562233920),(111,9224371956933029240979),(118,15973802153),(119,1099010815397568681),(120,1148555909729329329),(122,837758051981418645),(124,959366238378991749),(130,140754200363189),(131,38388006895679902000398401),(135,703178657696796512912113115156),(136,10671505540),(137,2140029502325107515398),(138,139104932864215),(158,132504305901737),(174,869298644079419559),(181,1013416030372855836),(187,812120101274010197505650245700),(188,111225344864159682557190192),(189,1153061708514443436),(191,8892375574860163776647),(192,1040433780048076967),(195,8523301082347280318610),(196,103366240837765),(202,2535603292888878138225496202870864),(203,15235268774),(204,12953493673),(205,279808000370424894123485380652),(213,1139534413736255647),(214,2352999701897524548000900513529876),(215,99517815898244),(218,1135011022027219100),(221,16712015912),(222,132503634845865),(224,1153045212618367133),(226,1153060605781156000),(227,1044928033423687813),(229,126034501461787381667758092),(234,9408699764637844086932),(237,623994323909180582197724250245),(240,13577312602188096593959),(241,14093884496544902029359),(242,9002857884217016131718),(243,140204712665269),(246,33551012259561783586816015),(251,1153027620096827559),(254,131957436235919),(257,1783487578738401321),(259,1783494178157273166),(260,140204712665279),(265,1153060606586691772),(280,76775644847480476873851038),(285,2535603292888878097688151082835997),(292,9187383865152332136581),(295,604172774658078561908974387348),(296,103366241058964),(301,846776247090651269),(310,633902378359451046648762146977),(312,2576175540340142186356811485421599),(319,75264155684703896891367558),(324,114852565098911132782436397),(329,114852565071885135562416181),(331,12819202207),(333,103915996954781),(335,139100905914525),(345,139103053660317),(346,9298023808193998979227),(347,1135012671898681500),(348,9298023808193663434908),(349,140204712665248),(350,2576168112700828905866535981408297),(352,636377350821117181622923993153),(353,77077839584549018143350918),(358,869299743322611871),(359,140200686117036),(363,119305065365576),(366,16711876777),(367,17114325164),(368,9445881505701738938527),(370,115457101795695841719599151),(373,127558852591782),(375,14020097521899197530204),(378,14020097521899197399100),(386,5192923329947888899567644306800796),(395,1139538264241578153),(396,628946084066479763372562038950),(397,3320792278522472734724),(409,17181909161),(410,108203214796074095909396553),(412,1153058408905646249),(417,69277554573364),(432,2810232853474123689264448309159355550966226997),(433,1099005315826131108),(435,15385147574505182036028),(436,886403456061535570322036416582),(439,2535588435190149223542019976560672),(444,1062960026334036105),(451,8560262142083443769477),(453,224306412503116),(459,12080586817),(460,140204444229801),(463,633902378470176560832933511326),(464,1139543210030604452),(465,13023910283276955811888),(466,9445872495206566863053),(471,9408979020801700774077),(473,9335151512112430653604),(477,1153058410180960425),(479,139104127238318),(480,4605276766547374598339218445303158230772858924),(482,139104127500494),(487,1035950524204638342),(495,136904834555957),(500,111225344864159680946511889),(502,33853465129440271045066768),(505,69823103940122639177228424),(508,1044931881915957381),(522,3136320334185749331972),(530,274855634311405921422960656412),(533,98966516178965),(535,12544200349672429617172),(538,2352999702199755993894608833871892),(544,990910679573102740),(547,1022438075987951764),(548,1148557009912430812),(550,38388007003775639510253630),(552,1540282755513507910),(555,1153060608667254972),(556,1153060608667254963),(577,131954818285649),(588,126941712488478997090025498),(592,2393564522011669832017055712854048),(594,139100368904325),(599,106390158035981287140098077),(609,75264635327076909601947848),(610,16644473000),(613,123709890871453),(619,1062977068563013765),(621,9408965514402811355295),(622,1302660),(627,77380144848953015792959657),(637,106389051190798420002734111),(640,42041298004426938713237873677122543752),(643,99515802632220),(653,9445881514501254660255),(655,1139531116677685405),(660,17181909224),(661,126035128804232467466305562),(662,9371954918371362455710),(667,136903760986196),(673,76473782561664169179316385),(675,136346421878869),(676,12953575596),(679,1139538261221646472),(681,77380144799410671918325920),(683,27112816739),(686,9224227824150619873437),(689,139101174472878),(693,129757942939812),(696,1071984270166614182),(702,2576175540341064600133235500367910),(704,102763306749625409194074141),(706,9408961004756541432034),(707,309521886043754414385807376404),(728,139104932995303),(740,1153058409979486409),(747,127006747828393),(748,7464233777429770646554098381996108),(752,9445881522748665798861),(767,11274821685),(784,1148555359906676908),(789,140204712902849),(804,7121298999746992775313),(809,1720444882952634419),(814,2576168111189339567431426643779657),(816,124826092412252981700476978),(828,1121528813937500376),(853,9187577559523157352663),(857,129755862343813),(863,14093884494344268259387),(869,2535603292888472296343975930331168),(873,92919940923524),(878,1148555359034204353),(880,9445818464106941382829),(881,1130533811484336284),(887,9408812373322977894601),(889,3383639),(894,1720444884026638398),(895,1589840494832894014),(896,114852565098911130903347229),(905,77380144857960215047700649),(907,73753035303672658330419349),(926,1148515773259808937),(927,2804229396311381688324),(928,4132561614353581309996),(929,213858904293420),(930,12654903335411828588576),(931,1153061708312854707),(932,14647097629632178044934),(933,314466089676631061455933186077),(934,292188911588520834529724375060),(935,1032479775975951629076266516540),(936,93394131665628081068408852),(937,136905037242564),(938,3547445),(939,1153058409375523029),(940,1121530463808921769),(941,14093884491596093440062),(942,12483657775),(943,81372182478900),(944,72241841023055890713198738),(945,127006345150633),(946,1148557009912398005),(947,65289669010057028514783365),(948,140204578291884),(949,140203907670182),(950,348489191385925354324619846342153684394153),(951,3547423),(952,3547421),(953,1148538864211968124),(954,16643432489),(955,1148555356684542047),(956,3350817),(957,3252517),(958,815244451219734558),(959,3252519),(960,3350823),(961,115457101809206640602046526),(962,10671407236),(963,37783101318059662709833774),(964,63473212942076378570752009616767696940),(965,1139547610023534761),(966,136905372737737),(967,224854020571180),(968,9335007370533055725714),(970,16980582512),(971,16711868617),(972,616563660990074482535658275016),(973,33854018585804027250196524),(974,140754199945385),(975,134153036538029),(976,1085495067304075428),(977,1144046262251012265),(978,9335151512112766197924),(979,75264229462674642682151081),(980,136901815607429),(982,9408965514403885097150),(983,1035932379846656168),(984,3547457),(985,812120101642945084477869203524),(986,574473699433001609407595872390),(987,3252551),(988,2535595865248236584062326535585824),(991,2793801),(992,1135039063399170237),(993,3514697),(994,222657145061452),(995,106389051208817217095868447),(996,13355860100),(997,314466089676631058707153944607),(998,4464634540025644245065),(999,1085491219550249096),(1000,14020088509751603191861),(1002,309519165997544756919897989124),(1003,1148550409084117152),(1004,8892402627796626964589),(1006,136901815607460),(1008,636377348754789106993628618817),(1010,1139538264241840292),(1012,1153027619291390109),(1013,77380587633871627382128813),(1014,13909975503810734030908),(1015,1540340480276627543),(1016,61147063979169079650284075099575926860),(1017,1098977826223325317),(1022,3514721),(1023,1044959372659728548),(1024,954875284611965077),(1026,1540297599323136085),(1028,2007092),(1030,3481959),(1031,12618144956902162473030),(1032,8892402629997260832849),(1034,73753182904654541010337960),(1035,77380144799411771899838671),(1036,114852565098911131373248581),(1039,3481969),(1040,7748727289404285895216090713956439),(1041,1044959372659425413),(1042,1153027620096704657),(1045,103366958043230825345597513),(1051,139103321989265),(1053,140200686010534),(1054,1098981675319574661),(1058,103366958043227526810714191),(1059,1153061709319749822),(1064,1843368),(1092,1144031963700273247),(1094,1148557009912447198),(1096,1035937876733272169),(1097,20771581045703950444968155034079952928),(1100,1099010816069132484),(1102,139104663273524),(1113,106389051208817216625811473),(1130,108312298430598),(1132,37783285731459403904360528),(1137,9335065929974877429893),(1141,1157562001888608368),(1145,954873080286290009),(1146,14093884496545103724606),(1147,102763306749625409193877524),(1148,14093884498194169839678),(1149,12618104422856315822165),(1150,7708157486397560813708492415868996),(1153,130857454854319),(1154,140204713124072),(1155,3416445),(1156,106389641527148872540094481),(1157,2535603292888472287334577115463712),(1158,2535603292888878138225496202870816),(1159,8376927351593283010995480424947750),(1160,77380661294731738014687439),(1161,1153060609002791125),(1162,139104932995241),(1163,9445881522748330311893),(1165,3383679),(1166,3137917),(1167,7969952822025367494789),(1168,136903761068104),(1169,119305065463880),(1170,16712016097),(1171,1157564208629153856),(1172,3137877),(1173,15237555593771624357958),(1174,33854018585810625662386222),(1175,9408979022453115945148),(1176,1139543211641413789),(1177,3791296844209764524356824658059280961262223366),(1178,2576168112700718175857000131002400),(1179,14130642861308324216864),(1180,111225640025578959729721392),(1181,103669742959008987713650758),(1183,3416405),(1184,2892117),(1185,15638012024),(1186,15637348424),(1188,1044962122311188649),(1189,127008023060649),(1190,14020097521899197530172),(1191,14130642861308592652320),(1192,139104932864216),(1193,3449173),(1194,115465033918161135642280023),(1195,1139528917520589001),(1196,9445881522748867313852),(1198,106115355779241),(1199,314473646385435442613838397520),(1200,139104663568468),(1201,3320765255823988736044),(1202,1148550412171165868),(1203,1098995419684708499),(1204,959366236432547972),(1205,9445818439365111021737),(1206,968384434159108228),(1208,15348127969073642995744),(1209,38388007003775639376035900),(1210,134153036538004),(1211,9002880407714322096305),(1212,29319661241973535297241117),(1213,7969952819276588228755),(1214,139100368904340),(1215,3514709),(1216,2576175538225075449395465706487852),(1217,138544975421525),(1218,3449209),(1219,1153060609606951100),(1220,3383655),(1221,314474552969101674194794111049),(1222,1139534415481462938),(1223,9445872508952140120240),(1224,2576168112700238546999185020272672),(1225,222105241501740),(1226,1144045712428294318),(1227,1121524413742579784),(1228,1044962122310688903),(1229,106390158035981836896362576),(1231,77380144848956864553394345),(1232,77380587593332631719485609),(1233,38387859321727311988375584),(1234,12618117935304868028486),(1235,8892235973167320187016),(1236,7708157486397560741648699153154068),(1237,968391031363379333),(1238,117110136283270),(1239,14020097521897922011165),(1240,2576168111189302633407583976308806),(1241,972894631594893460),(1242,139100368904339),(1243,134153036538020),(1244,103065538353158300222816316),(1245,9003056067342652514500),(1246,116561655111769),(1247,16712007896),(1249,139104932921560),(1250,76171182117836391251017861),(1251,812122821504678280811744927752),(1252,136904768659657),(1253,86867928686625),(1254,314474552673922235021151223861),(1255,3449175),(1257,106691873040604823152042032),(1258,3449161),(1259,2109610786955935926285395525107720),(1260,2109610787560398836092710112460808),(1261,1153061709319880926),(1262,3320765255821304053764),(1263,1204254),(1264,76171329727821077353693380),(1265,76171182140357687318487176),(1266,15503515688),(1267,139100905971886),(1268,115457101795695841048797263),(1269,139100369043604),(1270,14429503620),(1271,217709342736460),(1272,314472436869243447634991497248),(1273,106115355779217),(1274,1098984424098644141),(1276,869298093987987519),(1277,1761310),(1278,118206023606367),(1279,99516339626118),(1280,1837530776884428881),(1281,106115557138606),(1282,1126034062429536443),(1283,14130642861308592717904),(1284,14020088509750529646652),(1285,3514711),(1286,106389936675054051691593757),(1288,3023201),(1289,2292179711696774792755625400336416),(1290,9408830389920510238877),(1291,1098977826827509908),(1292,2535581004225219883821356227608620),(1293,139104932921537),(1294,1153061709117513823),(1295,14093884498193834369118),(1296,841834289141892124979080306756),(1297,10000318596),(1298,1126004373065261210),(1299,1153061709319880894),(1300,786473),(1302,136904768676053),(1303,108312969494662),(1304,124807187701924),(1305,21103847432788343848839105142306635796),(1306,29319919509905216216023072),(1307,990910679572783237),(1308,1148540514956067020),(1309,1013430876733325513),(1310,1126034062429560979),(1312,106389051190801168849281056),(1313,9445872510600199241915),(1314,1148557007630377119),(1315,114852565098911132782338093),(1316,12654903335411828588624),(1317,13577871053491706593360),(1318,136904768684213),(1319,623995531359238162279860240532),(1320,99517748904069),(1321,9002984003701568995476),(1323,12581242475301330190396),(1324,37783433260371048564957213),(1325,9445818464106941358256),(1326,136905573990601),(1327,14093884494344268242975),(1328,108203214782563847118676038),(1329,124825649627337670391423046),(1330,9003029029250066129060),(1331,841837009925958029095454613524),(1332,116558702747780),(1333,14429601924),(1334,2535603292888287801877792377241620),(1336,2576175539735679267542296971943956),(1337,314474552157359355011298205716),(1338,14093884496544566927454),(1339,12752167078),(1340,623996742056093833370596147360),(1341,314470926191642825358326612016),(1343,140754200305877),(1344,136904298897601),(1345,136904701427878),(1346,14362591365),(1347,16443228326),(1348,633897844481704544924962390160),(1349,1121530462735098049),(1350,623995531359238162279457529989),(1351,1153027619425738912),(1352,106115691421877),(1353,14020088509750529458235),(1355,140754200461543),(1356,106115557081245),(1357,9445881521098324451487),(1358,17181909223),(1359,37783396443447944108728380),(1360,12618036865563303231561),(1362,1148557009375576286),(1363,1153061709319749791),(1364,140754200354997),(1365,11074183302),(1366,1144046262788087982),(1367,38387490413869084560539692),(1368,1157564200911634496),(1369,17181909208),(1370,140754200305865),(1371,2393604140929220610521119093817382),(1372,136904768757953),(1373,1153027619291398301),(1374,1139542110049312935),(1375,14130737436900499054674),(1376,16711999704),(1377,886400735498763035596462563366),(1378,139104395731104),(1379,127006345150639),(1380,1148550411030372533),(1381,14093884496542821785631),(1383,9445818464105330712752),(1384,16040476847),(1385,9445818464106471563440),(1386,1153061709319389359),(1387,111225861386506744800010288),(1388,1148555358832672879),(1389,77380661380308928101482672),(1390,2576175530970856381356046513578004),(1391,96718751334932020552007711),(1392,11946737727),(1393,38388006855147505152696351),(1394,131951059410985),(1395,1761412),(1396,1081430),(1397,1153061709319479477),(1398,1148550411634352305),(1399,16711999623),(1400,9445746381770133438623),(1401,16980582641),(1402,933444573054567718107344601165),(1403,139101174407332),(1404,1819524072808636460),(1405,9003002018100078477460),(1406,72846340826363998915141768),(1407,14093884494345342009403),(1408,1085495069049110703),(1409,1148550411030372524),(1410,1148548762098712766),(1411,117110941851805),(1412,1153060609002537147),(1413,1824027674583752780),(1414,1783495277937418316),(1415,1121517267924459668),(1416,1148557009912430780),(1417,132504104681649),(1418,9445602263833278390417),(1419,981902929958609095),(1420,72845455265533976401526924),(1421,139101174407337),(1422,73752444949314404689027219),(1424,2352999702804366491168061698342932),(1425,77380661420845722727334094),(1426,7969930299079227113607),(1427,14093884498194169970782),(1428,959366238379032733),(1429,104465551450281),(1430,1148538315999994054),(1432,347124904190207610425597335876238062354470),(1433,2535600813381616266739538607964192),(1434,114852565098911132446892085),(1435,119861130461395),(1436,2454463750953809599533818548191264),(1437,1148554810553540824),(1438,113643491687329514750935113),(1439,13872496543862660702281),(1440,9445818460806795862192),(1441,1148554810553467073),(1442,972894631594852500),(1443,15237474527328661594185),(1444,12618126954048994869335),(1445,292183169190877665041144496160),(1446,15237542081323072151634),(1447,2535600813381616266737337235669021),(1448,2454463750953809599534918059819040),(1449,9408979022454189465790),(1450,38388006895680449608409117),(1451,314474553264218049226603929629),(1452,20106967047813608239390048746373120029),(1453,1148557009173881022),(1454,113643491687329515422023753),(1455,299617157098894243277373513760),(1456,314466089898014509989328732192),(1457,139104932790465),(1458,16711876809),(1460,2292184663456931934276724996833312),(1462,9003002020299101733012),(1463,15200554017583746711632),(1464,77380587633871627113431205),(1465,106389051190802268360810527),(1466,1099008067021627556),(1467,17114800369),(1468,52896666541324006669254792),(1469,14093884498192559169598),(1470,604181237950603200797040853126),(1471,117110136520837),(1472,12618036868861905264725),(1473,1013430876733251732),(1474,136904701427847),(1475,1153061707843117231),(1477,1148557007496159389),(1478,136905171460193),(1479,9445854489604888641736),(1480,16711852233),(1481,120960709206217),(1482,314471832295657679477908611092),(1483,1121530463204860105),(1484,108203399286036679835312166),(1485,1153061707239014572),(1486,99517748977797),(1487,9408965514402811355326),(1488,1035925232349929606),(1489,77380144848956865694474416),(1490,12148121757),(1491,1126034062765080754),(1492,1126036811544150194),(1493,9003002018649834406021),(1494,9187469459386929922181),(1495,1153058410180837577),(1497,106390158035979087915786269),(1498,106389641527148872540086289),(1499,1153060609606779068),(1500,8117540287063193264261),(1502,9445881521099398504670),(1503,1153060609606951132),(1504,9445881514501254799550),(1505,9445881516150522241214),(1506,8560239617486827618436),(1507,9445872506202152771741),(1508,77380587633871626241056925),(1509,9445872513898734166173),(1510,140204712665261),(1511,1148557009912316094),(1512,9002984002601856114836),(1514,1121499673456427156),(1515,1148554810553598177),(1516,999917878962176135),(1517,7748766872050815147554488925798438),(1518,9335151512112833773732),(1519,8744680027829260558468),(1520,1098977826827477140),(1521,72846340893922941463986312),(1522,9445872513898734117019),(1523,77380144848956864553558185),(1524,9003002018649833898131),(1525,972894630990479507),(1527,8191327264458146988164),(1528,9445872510601273245907),(1529,111225344864159681416273961),(1530,314470019017617729175188652064),(1532,77380661380308926490812592),(1533,77380144848956864486310063),(1534,569519521424225367597751271558),(1536,1099008067021463748),(1537,1148557008301646017),(1538,1044962118485704840),(1539,9003056067341779804293),(1540,140204713124056),(1541,9335065929974743187652),(1542,1148557009039925461),(1543,12148048020),(1544,12148088980),(1545,8560194566646207381639),(1547,8523301078498788278405),(1548,1144046262788145329),(1550,591805464962424588981524570308),(1551,1837528577726980174),(1552,887308094182588581),(1553,7261830582517546880698291272876038),(1554,15503769769),(1555,1121513417351659677),(1556,2576175540340953888138649525747744),(1557,2576175540340953888138649257287712),(1558,1153061709118423233),(1560,1080990362527146057),(1561,77380587633871626241040558),(1562,792726454291046533),(1563,114852565098911131373051949),(1564,9445872506202622533789),(1565,1153059506269577376),(1566,2535603292888472296341775363342365),(1568,2292169806060655839924442538180616),(1569,106114818891945),(1570,8560104494653659848837),(1571,8560149533948669903012),(1573,127558852427951),(1575,1139538264241643693),(1576,118211795820692),(1577,1153061705090981983),(1579,14093884498193632993367),(1580,106115422920873),(1581,990909030104375444),(1582,1044931881915711621),(1583,12752216230),(1585,1139548160853287132),(1586,72846304040972138493558980),(1588,117661570236615),(1589,140204713033921),(1590,1139544861311647931),(1591,1044962122311188615),(1594,886400735498763035597200875593),(1596,3791296844209257404693797833607582357229977604),(1597,139101174136884),(1598,2454463750954141640928243824713757),(1599,14093884494345342246999),(1600,123709689569425),(1601,12986944728738331992096),(1602,8265145769249180598430),(1603,240187571441019956135555612716),(1604,1130537662728175812),(1606,16712007769),(1607,16711491673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614022,get4 s2614022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3242ac8c070015 0xc4c42d886b0186 0x1b6441f8953085a 0x3641b0864f0d4a) (w 0x1a242e286850822 0xb043f084b5050e 0x36643880ab0a8e 0x119c46085cf1919)) (q (w 0xb042a380d908ca 0xb062d78c0481b3 0x1ccc1b0c0d910c1 0x27e23ddc8690a8e) (w 0x8ac02a47e184f6 0xf94524882a80ab 0x201e398886c9007 0xfac431805510a5))) (q (q (w 0x10ac09483d907ca 0x13d43a68b4b11b2 0x324061800b10e6 0x1b5202ac4b50822) (w 0x21cc35b8c570c3a 0x1f7c5058907109e 0x15444488fb11b2 0x12d434282470896)) (q (w 0x315c30e858680ab 0x161e25a84110d6e 0x1c6c0558055100d 0x1563dd854706c2) (w 0x246c3fb85870a65 0x104421887d3127e 0x1544384361896a 0x161e32a893a80ab)))) (q (q (q (w 0x13d432e83371056 0x13d41b047bb8be2 0x257417f8c5e86c3 0x202e38d8872900f) (w 0x151c02a86a310c2 0x173c4df405581b2 0x230240ec8ad1027 0x151c40e87331026)) (q (w 0x154231846508ce 0xf4401c405581b2 0x10c44a0853281b3 0x151c02a83329027) (w 0x2076260885880ab 0x69a1fac3f50c31 0xdde0c2894906ee 0x20ae1a0833d13b9))) (q (q (w 0x85e1118217036d 0x1402416c24b0029 0xb143ad450189ca 0xc7c64486e8906b) (w 0xc2243ac68f0bca 0x21ee11685e30a92 0x9b60e286c104d9 0x151c02a872510d1)) (q (w 0x21fe387887290fb 0x1542a3887d09ea 0x221609d89089103 0x3b43d180c30ec1) (w 0x71c0054761830a 0x2f6c06480c302ea 0x123402c876110d6 0x109c42985c50d62))))) (q (q (q (q (w 0x1c3c39286870896 0x203402a85470e46 0x23ec505884f0fc6 0x21b442d86a31102) (w 0x22142a380550e46 0x1c8c125801510da 0x2ac43e80550a8e 0x220447d86f30fea)) (q (w 0x151c39388610d46 0x1c8c43641c780aa 0x7b23b0c0550a8e 0xa1408b86fd07ba) (w 0x5416287cb14be 0x23208bc6a30266 0x112c431848d0f76 0x2f6c435408d8d46))) (q (q (w 0x8c1248c0502ea 0x30c0058053011e 0x2342e781410192 0x109c42c885b10a6) (w 0x203435186870822 0x45c505884f0fc6 0x151c3928761110a 0x12cc25b84a900aa)) (q (w 0x1dbc43e874d0956 0x213c37987f50fce 0x1a8c44088fb1416 0x21840e380ab0d0a) (w 0x23602a85470e4e 0xfac10783a31109 0x1c3c0468872811f 0x1d4a02ac54700aa)))) (q (q (q (w 0xe4c06e81030dca 0xfcc15981410a02 0xccc2a3408d80b2 0x161c227411780aa) (w 0x1a8c2f883371362 0x15602a8332838f 0x14e20f6c52705c1 0x7b2170c6251422)) (q (w 0x1bb437582b30bce 0x21d20f6c6c1053e 0x148429383930566 0x1a1c0f682e9179e) (w 0x1fa4166830a83db 0x1e9c35742b38286 0x25fc06b42cd8d5a 0x14bc4a1848c85d3))) (q (q (w 0x1a8c5a643dd884e 0x2d8c35383dc87e7 0x28a422586870d5a 0x156430805510ba) (w 0x1b0438383d5108d 0xf762d5890487ab 0x9445ea866f16e1 0x1bd41a145018d0e)) (q (w 0x15439388608b0f 0x1ab42e1848c80ab 0xa644f946af8d5e 0xb4c0a38825061e) (w 0x9840fb87ae828f 0x1d863528c748e9b 0x218402a85931435 0x8dc570865280ab)))))) (q (q (q (q (q (w 0x1dbe49486fc8ca7 0x15b42b586e51461 0x59c2a786b106f6 0xcbc15482128f4f) (w 0x159c2b480271842 0x156434785db0b52 0x1fa62fc89628fcf 0x15b22a3c0550a8d)) (q (w 0xcba43ac32502e2 0x21f60b882138426 0xe4a02ac05510dd 0x261c31f86c30c06) (w 0xc7c61082a90452 0x15642ed85690ace 0x21742d1886d0d1e 0xf644d042298b26))) (q (q (w 0x98415f85491346 0x4a40c28187048a 0x21ea440c22d158a 0x2e8c38986050ac6) (w 0x21ee116888110d2 0x1e8c2a482150611 0x982445c6f51103 0x61c2a488a1848a)) (q (w 0x222c14c895d0302 0x164c43d8559062e 0x91c43588630452 0x2562114c54700aa) (w 0x1dcc2b1849b078a 0x211c5ad83d50c1e 0x21cc3478bcd059e 0x8a6367886b0452)))) (q (q (q (w 0xc7c1c983f10c8d 0x1dce2b386c31626 0x211e2b18605131d 0x2c4a43dc26710b9) (w 0x1a3c5ee488b9612 0x229e4ae81a69147 0x261c584866b0ee5 0x211a3b9c5db0d1e)) (q (w 0x183c5ad48a99626 0x162a455c2090ac6 0x21f444d48b98c1e 0x176c3b985690ace) (w 0x164c213868f0ab2 0x21b244dc2290a8e 0x223a45dc85d0b46 0x22ea447c8a50b46))) (q (q (w 0x226e02a85471136 0xa6415288a9111d 0x1542a385931136 0x59c3d2488f8452) (w 0x8a442f87a58d2e 0xc5c440489b911e 0x226c37a85930ab2 0x217a440c547111e)) (q (w 0x8a4440888f854a 0x1b3c114834310d6 0x159c152887c8453 0x15642ed87e70ad2) (w 0x164c44888950d1e 0x5a410985668fcf 0x1a3c2ac83b30bb6 0x21ac213886d0b26))))) (q (q (q (q (w 0xd7c2d385a10fce 0x8b44234213884e 0x1f9c109886b10da 0x8a41af85a70b42) (w 0x1542a38593084e 0x15445d85468427 0x61a114c2130e56 0x15241308807013a)) (q (w 0x5a41b1409d830a 0xc5c04e43b3864a 0x151c10985930ab2 0x276435822910c6) (w 0x1cac04e85a110d9 0x2762a380550426 0x2f6a109c1f50c29 0x21b2114c9891236))) (q (q (w 0x42c988630ee6 0x1f9e395886c8a8f 0x15400085950a8e 0xf644bc4547813a) (w 0x2e8c323812910d2 0x21644ae85db158a 0x164c431885d10da 0x151c15582990002)) (q (w 0x15400085950b3a 0x151c152885f013a 0x15400085950fce 0x166c0004547813a) (w 0x15604e854700aa 0x163204ec6c51449 0x152413043198632 0x1dce2df87728a8f)))) (q (q (q (w 0x2a3f3c03500b9 0x15443048479142 0x6dc0c088b880ab 0x604308858a90fb) (w 0x1b0c3628393036e 0x178e2f181b69103 0x19ac3628b0108ae 0x15740db48918dda)) (q (w 0x232424588de8abb 0x1b0c26886f09137 0x22862d48b7489a3 0xefa452c615144d) (w 0xa5c2ae43bf8d8a 0x1ba22aec6f10bce 0x21aa454c5e509ca 0x22e62f785f1171a))) (q (q (w 0x24d245ec5ff00a9 0x217a464cb210c96 0x179c58848bd917a 0x1bb41df845691b3) (w 0xf5445243bf853e 0x6dc2f58456914b 0x1144e345eb853e 0x23763078902808b)) (q (w 0xeda0cdc5f30335 0xc7c27283ff00d2 0x8f407c40698bca 0xede23c88e281f3) (w 0x31fa3d0c5bf0f41 0x1c8454d48e38d46 0x239e34d8b2691cb 0x21d2177c67b05dd))))))) (q (q (q (q (q (q (w 0x1a3c45448758d2e 0xbe617c89769153 0x2b5a477c683186d 0x19ec5ae48f18b2a) (w 0x1e0e350878291ff 0x291a3ccc47d0f31 0x1a844f449018d06 0x12e0a8804a9207)) (q (w 0xa4a484c6831669 0x13f45da42938d06 0xefe34783be9233 0x1d3a3e5c1330f95) (w 0x1a94487474f8d02 0x8ee341823a921f 0x8a21bbc5bb06ed 0x105c0d642298d42))) (q (q (w 0x19762cb865c835b 0x1eea494c67f0d51 0x11ac40147bb8d4a 0x71e2cb81c69007) (w 0x2202136c71504d9 0x170c0f648818cd6 0x1576347855c83db 0xf022e1c6d11265)) (q (w 0x105463c43c18d46 0x1b463928a7e882b 0x24a20d6c4650359 0x11ac3dd49298d36) (w 0x7b638781ec8f77 0x105214fc29f0ab9 0x2bbc00544158d02 0x31b2252c4a5136a)))) (q (q (q (w 0x2b4405e81b70132 0x2b04482889b171a 0x26dc2d5855902da 0x1a1c2138255107a) (w 0x312a05ec4a5047a 0x8f405e89e70b56 0x17bc4e9853a817b 0x4e45c684b707ca)) (q (w 0x220c46f85a50416 0x414482872511d6 0x129625286cf0b56 0x2f425283dd112d) (w 0x254205ec8bd00aa 0x236416f43dd8916 0x1c3c56a87af15d6 0x22f4439848b847a))) (q (q (w 0x104459040bd817a 0x281404c800a894b 0x2af40db87a90d8a 0x2ab45c28a8313d6) (w 0x15645c68c4f15a2 0x8f437a86870b56 0x16dc46040998b62 0x26449186b112a2)) (q (w 0x26645e80bd0d0e 0x1d414b82310105 0x141c1c98091009e 0x25f45d2806909a2) (w 0x21642e883d90562 0x214c5d9862717e6 0xfcc04787f51036 0x21b42cc820b1172))))) (q (q (q (q (w 0xbb4343841110c6 0x2bcc02a84f50dea 0x2974460404f90d6 0x264027892312a2) (w 0x217405e88bd0d0e 0x21b42cf87ba809f 0x2b02034c86910d6 0xd7c2258427091a)) (q (w 0x167c470407590a2 0x1d403440838b4a 0x2174208885115e6 0xb32027c0bd009e) (w 0x1a1c225842710fe 0x1d62c9811680d3 0x1a404cc7250d5a 0x178a034c04f0d0e))) (q (q (w 0x2f637684570d8a 0x19ac3628317036d 0x1c943564231853e 0x9222aec687053f) (w 0x324061800b02d2 0x214a124c23102fa 0x1fd40118885011a 0x2c3798c17004e)) (q (w 0x61406180c911f6 0x21b427a86a300aa 0xbcc3b7408d922a 0x9222d2c8c90862) (w 0x21ac2f885a50952 0x13d43518411011a 0x1a1c48a886d0d5a 0x273c407424980aa)))) (q (q (q (w 0xe0c37e83311096 0x214c1ec861f00b2 0x10cc4428b730626 0x12cc1e087d30fea) (w 0xb140d68b21050a 0x92442d89cb002a 0x104442c886d022e 0x1543a584f50d0a)) (q (w 0x92603a8863122a 0x217a1e0c9230d61 0x1d434383c10492 0x2aa034c069009e) (w 0x213c29c86fd0c3e 0x23ec3798a0b0fea 0x8f40c28261057e 0x2ae27a86a3048e))) (q (q (w 0xb32124c37b0ad5 0x112c21384c30f4e 0x1a403a855d0d0e 0xd2c1c14069809e) (w 0x270c14f848c80eb 0xd7c343844b084e 0x13e02780690b8a 0x119c43183dd10d1)) (q (w 0x21a2027c04f08ca 0x119423388630f16 0x13e027886e80d3 0x3b461283d118d1) (w 0xb363398a8e853f 0x1a8c27a84b71695 0x25f4208887310b2 0x4e442c43c18142)))))) (q (q (q (q (q (w 0xf0643483c107bb 0xf02219c46510d1 0x10cc02a80a112fa 0xf060278433117a) (w 0x157623284671181 0x2843568aeb0a01 0x119445e8693009e 0x140643783c10e1e)) (q (w 0x122e3878aa90915 0x15642d5860d0b09 0x236c24588bc8b0b 0x1572245c3c10a02) (w 0x1c3c2458463175e 0xf0428088db0d0e 0x13d45c043c190a2 0x69c12182168917))) (q (q (w 0xf8c299421784c2 0x15fc118882b0952 0x16410b817502fa 0x238c4298655057e) (w 0x213c44286f70eb6 0x1bcc505880d0fea 0x21ac45c848b0fc6 0x1ab448a808d10da)) (q (w 0x2a443986a309ea 0x1a1c42f81ed014a 0x171402a804f0856 0x112c2e284c30782) (w 0x21a434383c1084e 0x24144168872811b 0xf0442f81170b26 0x21a4046885b00aa)))) (q (q (q (w 0x1a1c1e08099009e 0x215a046c3c100d2 0x22143ad80ab00b2 0x1fd442789cb034e) (w 0x282c15f82e303e2 0x13d422982610de6 0x8f44f3886902fa 0x284343841112ea)) (q (w 0x23402a86a3009e 0x21cc48a886d0782 0x1a1c213844b0986 0x17141e0808d0eca) (w 0x1c943ce404f8782 0x1a41e0808d009e 0x21aa027c86f0782 0x2052034c85d0b3a))) (q (q (w 0x2362ac88a103a6 0x15204cc3510015 0x2ae02784690182 0x1520e9c4f51699) (w 0x1560278469072e 0x29a20f6c575089d 0x1cc60882b1004a 0x2ac21381670742)) (q (w 0x290c0db421780aa 0x1bb2118c69313ce 0x21f2158c66b0cca 0xb7c13086730486) (w 0x7ec3d143c1830a 0xcbc1b88c248917 0x175c3f2854f003a 0x42c984270ab2))))) (q (q (q (q (w 0x2ac02a8167009e 0x5f4623826080ab 0x15ac37286e70462 0x1cc157823d02ce) (w 0x21b42ca886a8157 0x13c10b80010463 0x1654461404f80aa 0x17fc42f4055918a)) (q (w 0xcbe1d18538842f 0x21ca1b8c2d507a9 0xe8e27584f50c56 0x214c155813710b1) (w 0x4a416981470616 0x214c155882487ab 0x216c096813110b2 0x2f1a1eac12907aa))) (q (q (w 0x1c9c54b44c389c6 0x85c027896110c2 0x157630286448a03 0xcb441180230881) (w 0x158c181855c8aff 0x10142a985b31122 0x13122a9c72d09aa 0x1fac48b45018a02)) (q (w 0x6da2aec6910d82 0x2d408445958316 0x320404045a580c6 0x1ffa08ec0dd023a) (w 0x15ba2d8c5590b5a 0x16ce34885e5064e 0x140628086a70989 0x16e413f803d1291)))) (q (q (q (w 0x133426f839284ff 0x7c60f881b689bf 0x1bcc48d85ef12a9 0x14e419887f50b1e) (w 0xeea2e2c4f5146a 0xfec1c445e38e4a 0x25245d580988c3f 0x2663398675048a)) (q (w 0x2ab2313c7270775 0x19bc2c5894915a2 0xac60c286ed0562 0x19962ac81691045) (w 0x1bdc2f787ef0b1d 0x1bcc27a81d30cae 0x58460241d39236 0x324061800b052e))) (q (q (w 0x122e24580ec8b1f 0x47603181450239 0x13fc20b86bd0931 0x1266455826c828b) (w 0x1a4e56585091691 0x98235ec39710c1 0xac40e2809905f6 0x154c39684d50133)) (q (w 0x11b443188690b76 0x1a440c2846308de 0x112c24c804f10ca 0x112c1af829e8563) (w 0x154c2428098853f 0x1a440c2872d09aa 0x91400540998b76 0x1e8c1a88ad10aa7)))))))) (q (q (q (q (q (q (q (w 0x16ec61280ed0cca 0x9844d085488dcb 0x61c2e2824507b2 0x1b94395822d07aa) (w 0x218c2dd809910d2 0x6140278865053e 0xac4225849910e6 0x2a04cc5010d7a)) (q (w 0x324061885300a6 0x98442d813b0b1e 0xf9433987cb0b8a 0x21a413f887310c2) (w 0x189c436846305ae 0x1ac42f189c9120a 0x26443785b9122a 0x140443281850d22))) (q (q (w 0x2ea04cc04f0896 0x1104336841d1792 0x1cb424284d51476 0x2bc00541878642) (w 0xac62db89c8853f 0xe4a24cc5a10c49 0x6140e94501864e 0x163e2da81d38d46)) (q (w 0x2182229c41708a5 0x122c13045b78bfe 0x178e16a8b528b8b 0xc842df8c011365) (w 0x10fa313c6910bb6 0x1a8e34884cd0836 0x1af60e2811b0c55 0x13122f1c6910bc5)))) (q (q (q (w 0x16a404646e5848e 0x19d4130408d8bb6 0xaa416783ae8dcf 0xebe3358986859f) (w 0x2efc05186c30a01 0x1bf6336843e8147 0x2f23a5c50f1779 0x2fec0db40bd8ac6)) (q (w 0x19ac3628317037a 0x2f02362c5c10bb6 0x100432142d985b2 0x1d9623788628c87) (w 0x13545df86c50145 0x1dbe6298a628d8b 0x15216cc61305b1 0x143c31540559862))) (q (q (w 0x158a309cc0d078a 0x1354348892f05b2 0x1e2e04980ba85b3 0x302a3cec17d0ac5) (w 0x1a4428083c517e2 0x22a41c947a789aa 0x23142cc88c28f77 0x4b442c40838106)) (q (w 0x12ec29d47cb8a6a 0x4dc42944bb87c2 0x195c1f9413790b2 0x195c0e343f394ea) (w 0x63413041c78cba 0x1a4437e86ec8cbb 0x1fae064885a8dfb 0x2c0b685490121))))) (q (q (q (q (w 0x1d7c05c80b115ee 0x1a9c36784c510c2 0x2f9a262c87b0182 0x137c051475f8e56) (w 0x8b43af863f0796 0x28e2ed85c10e56 0x2a1443180bb18b5 0x106c5688b5f048a)) (q (w 0x32142b1867f10da 0x178c35e839f144e 0xdc413683430252 0x1c545c581e705aa) (w 0x1b3c37a862b0576 0x1314297869f0896 0x21b20f3c8610746 0x21ac48d80a307e6))) (q (q (w 0x91c4948099104e 0x21cc43083a308da 0x217a051c4c503ce 0x28c26288611636) (w 0x171c19083828147 0x9b613280a283cf 0x279a1cfc5c70a9d 0xabe11e82af0e7a)) (q (w 0x216a1d1c4c500e6 0x3e434985e389ba 0x11b434f891b0de6 0xe8c43984c50146) (w 0x218a349c26d10be 0xc4c19080410006 0x59c2e083a10a9e 0x1a4c41386a90c9a)))) (q (q (q (w 0x9b442f846d0d3e 0x23d2001c86d098a 0x1aa4325864d157e 0x6141308827057e) (w 0x21b4001886b0b1e 0x8f4262846d0d3e 0x9b442f83a310e6 0x214c02c839e8007)) (q (w 0x71c2f88863011e 0x6142e2408f88da 0xc30d808f10d6 0x217c11e83a310e6) (w 0xe05184c504da 0x25a2047c3970145 0x23c07c877d0192 0x1b3c00184f710b6))) (q (q (w 0x246c1f94003898a 0x28e2e387fe811f 0x21aa047c08f104d 0x166c456426d8132) (w 0xf2c1c9439f916a 0x1d7c31f8913074a 0xe7c2ed822d0e56 0xe7e2c986a70926)) (q (w 0x1524130879d0ee5 0x159c33988610e56 0x176c1cf8321027a 0x131429786910896) (w 0x2621cfc0030b26 0xe7e262839f0f4a 0xe8e435859b10c5 0x6821cfc397073d)))))) (q (q (q (q (q (w 0xa744f381bd02fa 0x13141cf816700e6 0x2ea0dec0030b26 0x8c40014095812a) (w 0x59c04c4003837a 0x30941e88c690b62 0x112c262800301da 0x21440dec8690007)) (q (w 0xe9620d8a14873f 0x19d42b182fb1655 0x945d586fd07e7 0xe4a249c1c50d22) (w 0x184a262c3f107fa 0x6f4439886105b2 0xb6613280031562 0x1b122a7c5f114c5))) (q (q (w 0x23c354458f924e 0x124c5c1408f8d3e 0x23c2318765030e 0x1cb40d5885b0a12) (w 0x91c348886110da 0x163c26a82d90cfe 0x61e001839f037a 0x298a0d5c7290d89)) (q (w 0x61a16cc5f1066e 0x6ac434418784ca 0x19c405144938462 0x14243f540a39476) (w 0xabc0058873038e 0x304407c80730162 0x59c051876510c6 0x13540d5886d10be)))) (q (q (q (w 0xc2498187037a 0x15ba001c86b073e 0xa0c3c171065a 0x7d40d140998132) (w 0x6040db89990ae2 0x68e120823f0016 0x68c5f084390ced 0x175c18b86651102)) (q (w 0x1a442ac81670b66 0xc1cf80990b5e 0x2663a187928007 0x11820d1c46b10c5) (w 0x1b74336851508fe 0x1f742b08b108357 0x1182082c10515d6 0x10fa0dec41908f2))) (q (q (w 0xf243b341f58a02 0xe7e09d8538855f 0x1634301845d18d1 0x3dc07143c98b16) (w 0x3de08c809b04e6 0x244c2074439976e 0x132451d838f0722 0x1b0c21c898c8927)) (q (w 0x124a26ac4c90a9a 0x163e46784938836 0x235a2d9cc63081d 0x152c2c7804f09aa) (w 0x163e264854d0292 0x13241c783910b65 0x163c55a838f8d86 0x13242a681490a96))))) (q (q (q (q (w 0x163e00188648293 0x4642a645b3809e 0x263443341198992 0x4660a485b30232) (w 0x15320a4c04f10cd 0x1b0c0a4898d0872 0x11d443144398992 0x129c14e80f48b67)) (q (w 0xc20d8071113e 0x1bb443284c90d86 0x153408c86c3113a 0xa7621c84d50992) (w 0x1c45d58095094d 0x91c43286910836 0x1b0c1c7814f053a 0x10e4264854d0a96))) (q (q (w 0x129c13980f4812b 0x1324361841b00e2 0x1c44a888ce80e3 0x1b0c04a89610dda) (w 0x10e408c84c90a9a 0x101c249886480e3 0x10e4264854b00e2 0x2561fc885080e3)) (q (w 0x21ac43685f10931 0x38a07ac86310e6 0x263436180c717ca 0x3345e5872d0992) (w 0x38e264872d0d86 0x1bb434386910921 0x1cb4251807101ee 0x1c607184c90d86)))) (q (q (q (w 0x3de33383f30dd9 0x466433804f10c9 0x38c2a1814f8d22 0x1cb442880f7094e) (w 0x1c603884c90d86 0x3de0d38561033d 0x2a1454386e90fce 0xbec181856302fa)) (q (w 0x1cb436184c900e2 0x21440a9814b01c6 0x3dc02880d080e3 0x158c0be8261048a) (w 0x1bb437482fb0606 0x13244288071029e 0x52c071872d0d86 0x1cb40e2885080e3))) (q (q (w 0x1b44437407180e2 0x3de432800301c7 0x1e9c28980c717dd 0x219c20c8479076e) (w 0x3de07b80710e5a 0x21920a5c0c70f21 0xf440ff40f781ee 0x1514230839307a6)) (q (w 0xe4a0a7c4d90a7a 0x11842a583c70752 0x9ce34d8b3e83ff 0xbf44ae83030139) (w 0x5c2f381dc813b 0xc242a4825f02c2 0x1cb40e280e5013a 0x36c06380cf0016))))))) (q (q (q (q (q (q (w 0x1b3c0b580e905da 0xd8c07a401780e2 0x67c02b801d0906 0x1d5440f824d02b2) (w 0x19f43548833105e 0xfe42c988730d36 0x116411b85d10b82 0x53c543826107f2)) (q (w 0xbec2b183f302fa 0x21bc601801704f6 0x217c41b842b022a 0x1cb40e280e5013a) (w 0x52c06380cf0016 0xbb406d80f7084e 0x1c4367816b01d2 0x150422f8380802f))) (q (q (w 0x67c22c81ff004e 0xfcc0be814f04c2 0x71403882fb0ac6 0x67a013c0570e5a) (w 0xc242a4816104be 0x118c2d98057004e 0x274067800b002e 0x3a40e280c701ca)) (q (w 0x454437816b01b6 0x1c439682ed0d9e 0x52407b401781ee 0xe1c0054017802e) (w 0xfbc1a380cf018e 0x16542c8402788fe 0x5c42840718ab2 0x15b43388460802f)))) (q (q (q (w 0x192c36f409d8d1e 0x133c1d240db8db6 0xc842e3856a81cb 0x3de2cb87b281eb) (w 0x45630683530b11 0x52e334867517a1 0x15b20a7c4f5038d 0x90c589416b8b56)) (q (w 0x1aec35c878683ff 0x13dc48787f4846f 0x11ac0a7429d96e6 0xbee1ef89be829f) (w 0x1bcc5318a1d08a1 0x54454c830a8607 0xe1e04980d086c7 0x28e21c7c5b91809))) (q (q (w 0x16f429443a58a46 0xf942358a34876f 0xe740bb43c7866e 0xf4e2f2856e82ef) (w 0x6f21efc0a50e91 0x1cc41db43f386b2 0x10e654f8430876f 0x176204cc0990421)) (q (w 0x174c47e4211903e 0x1ccc19c4459862a 0xe4428683f28673 0x10e633e843887e7) (w 0xd641e882d50e15 0x1b621acc7210a2a 0x12fc22c445f8962 0x120e23c8b4488b3))))) (q (q (q (q (w 0x14ca248c699087d 0x3c41854493896a 0x10fa078c70b061e 0x2b4403844998912) (w 0x128e0e68a6480e3 0x13261f284ed0a65 0x1356327865708a9 0x23b226cc6e30add)) (q (w 0x2db229ec04f0d02 0x1efc07b45418d32 0x150e2088467085a 0xe0a2a2c183033d) (w 0x26ec4f043ff87fe 0x5cc00d83828a97 0x27842b381d70752 0x8f401d883a8a9b))) (q (q (w 0x196432f8a6c8ac3 0x16563408751049a 0x14ea2dcc4650f8d 0x2f122e2c3e10972) (w 0xf3403f45d78642 0x17742b343cd8112 0x86c54c45d98b7a 0x175e2eb89b28bcb)) (q (w 0x180e27084cf0725 0x307a309c6991639 0x3fa325cc230f02 0x39a32cc0930136) (w 0x1074309465f893e 0x40415a81088c27 0x1a242ac816a856b 0x199611681a082d7)))) (q (q (q (w 0x278a333c5bd1459 0xc94359838907f6 0x8c04b800a8ceb 0x1a4e38e8ada812f) (w 0x1ace2ee85c10c8d 0x1af61c6839109d1 0x1c1a362c09318a1 0x31400546db9512)) (q (w 0x1405d40c58196 0x1d5c2af84c28197 0x1b7e20083928abf 0x2142371c9251571) (w 0x11945ca43398672 0x1292374c4f50d02 0xc22252c4b50d02 0xc22109c7070426))) (q (q (w 0x179441241ff83fe 0xff45a045e59576 0x158c44546fd8b7e 0x177444c4729843a) (w 0x1cf631c81a88e5b 0x22623a1c71f1779 0x26e421c47498bbe 0x1cac2b187728873)) (q (w 0x1ca639587288ea3 0x2a921b8c71506e1 0x28823afc6070a46 0xbc1a24767862a) (w 0x239a017c36506da 0x241c48d86d5084a 0x25cc414882704d6 0x1a6c35b86a9089a)))))) (q (q (q (q (q (w 0x191c38f861884d7 0xd2c0f343458c82 0x13c44b141e780a2 0x1a6c27e8c7c86cb) (w 0x109605a829e86db 0x1092278c4d30725 0x24065477d819e 0x10fc46a84a68013)) (q (w 0x1e0634a8afa8197 0x2c8a3c8c67b1299 0xcb457d47938d8e 0x116c220479d8d2a) (w 0x126634584988f4b 0x276a2f0c7110bc1 0x1b043848c3303f6 0x13ee1ed84fa83f7))) (q (q (w 0x1c46348871103f5 0x15aa3d3c9650c41 0x6401281a90c5e 0x18be0b28c110b82) (w 0x1ece00c80350015 0x19bc13047bf8126 0x7c23eec70d0f8f 0x67c0f8c26f039e)) (q (w 0x1f9e09c8c3c84df 0x94a3f5c35118dd 0x94e0b6856903b2 0x19dc13a809312e9) (w 0x1a5c11e8559013e 0x62c12981b684eb 0x9d434b823d0ab2 0x15a40ec825884a7)))) (q (q (q (w 0x6da12cc69702da 0x162c049825915a2 0x8f42ac827504a6 0x21d438b8a5084a7) (w 0x2a12cc69702e2 0x9643e4858d031a 0x966129823d0ab2 0x9d60c6803d0b19)) (q (w 0x2a38bc8230015 0x156413a871702e2 0x31ba129c25904a6 0x107c069425986aa) (w 0xe4c19583d281a7 0x34c4f6869702e2 0xd5434b823d0ab2 0x2e743e440d386a6))) (q (q (w 0x29da13ac23d018e 0x15ba1e9c2530b06 0x1c5e34b81710656 0x5b42f4806f03b9) (w 0xbe406387c91406 0x1be34b82d10a92 0x20f438b81d91519 0x1bc06387c9149e)) (q (w 0x8f42ac827507a6 0x15ba037c0d30d2e 0x294441e80250f82 0x156406387c902e2) (w 0x94c2d48697047a 0x342037c0d300de 0x8f4130803d05a6 0xb7c0a486cc81a7))))) (q (q (q (q (w 0x52613b823d142e 0x2cc41e802509b1 0x24c069800b02e2 0xe4459b86770292) (w 0x1564130803d06ae 0x160c2d68697047a 0x1be432806f04a6 0x34c4b38a9104c1)) (q (w 0x30443740d3847a 0x218412985af0b56 0x160c34b80d30293 0xe4a069c06f04a6) (w 0x1e740c3849d0762 0x26b433b89ed0d2e 0x34c1aa83530832 0x1a5c11e855900de))) (q (q (w 0xa540388a0280df 0x1a5c11e8975142e 0xe4430b40d380de 0x280c3cf416d8d9a) (w 0x21820c3c6970a92 0x61a060c86f0182 0x164411e865d15a2 0x6360378559031a)) (q (w 0xa5450182a100e1 0x634049800b107a 0x1bc34b823d01a6 0x225413488b680df) (w 0x1bc12985af0b52 0x1be037814880e3 0x317a069c12d169d 0x14042b3414985be)))) (q (q (q (w 0x133c004418d8d2a 0x94e20d8445087e 0x14040c68bdf02d5 0x14aa0c6c5ab0ab2) (w 0x1d2213ac4130962 0x95213bc6950642 0x94434b8171035e 0x94634a8ba6835f)) (q (w 0x14d429c84ad190d 0x7ac59342f99906 0x19f429e435596f6 0xf4e34187d08763) (w 0x120a222c6890bb1 0x148c48844838832 0x61e168818689b3 0x1dca272c4e50bd5))) (q (q (w 0x1a3c046452b8e56 0x2f639580bc811b 0x1d9a082c70f0209 0x1194252453d88e2) (w 0x160e27b87ca894b 0x19d214ec46b0539 0xd641ad459180ae 0x2040f9807a86b3)) (q (w 0x2b8c42d407b8112 0x1464234841110e6 0x20602788710a2e 0x5fa0f9c41115c5) (w 0xd6e283829b00a2 0x13c438846903e5 0x59c3d0823083e7 0x143c28bc39300de))))))))) (q (q (q (q (q (q (q (q (w 0x214400081f310e6 0x145a0f9c3970102 0x40f9885b0a22 0x2061cb808110a2) (w 0x166c2d0807110d5 0xe5c040807190c6 0x1c41cb40818002 0x2e6c2ef899e80e3)) (q (w 0x21620f9c8510e3a 0x7cc4398a7106b6 0x284118827b080a 0x164c608806f00e6) (w 0x21c41cb823d10a2 0xec4027808100e2 0x423484110d4e 0x1cd4569886280e3))) (q (q (w 0x7e443582310b36 0x25741508a030302 0xdc0f2408198b2 0x25740d081a90102) (w 0x218462c869702ce 0x1c442880010b26 0x1c242758804806f 0x1bcc42086d90d6a)) (q (w 0x130414787d312fe 0x10ac42c82d511ee 0x21cc42f872100fa 0x1a9c1d8804f10e2) (w 0x214401b84690822 0x139c2e8823a8103 0x8b4025886310b2 0x8c435b859b0e6a)))) (q (q (q (w 0x13c42f887110d6 0x401b84690822 0x295a0c0c08110a2 0x1adc2c084c1051e) (w 0x70442f887110b2 0x104435383b1009e 0x204428803708d2 0x2c1228762806f)) (q (w 0x69c04a848b006a 0x61401b88070e6a 0x214400085930302 0x1c443080810dea) (w 0x122c3f58846806f 0x2a038c559030a 0x1cb2040c2450766 0x1b1c3a54095863e))) (q (q (w 0x7b459341818e3a 0x21cc5fc839283cb 0x177c1128ba283db 0x1da40f7858a83e7) (w 0x3741c9423b8cd6 0xae60d882b881bb 0xd6e35c84970db1 0x1e6a1d8c3e11481)) (q (w 0x2abc0f5861d077a 0x7ae22688e70a66 0xef62d683250ad9 0x2fa2234c51517b1) (w 0x16f435544e7815e 0x102e2058b188a23 0x6da28bc4470ad9 0x1466339824301de))))) (q (q (q (q (w 0xfac09884f716a1 0x28ea2c0c69f08da 0x6822d4c41b098e 0x16b60b38c5912ba) (w 0xf260c283770791 0xf441bb845d0071 0x1ac44a4895d114e 0x19a433982430ae2)) (q (w 0xc7c1ff4039830a 0x1b6c61d823286ef 0xb54187830b039e 0xffe2678c5a8467) (w 0x176619b84f51255 0xfb625884bf07d9 0x9aa258c6690a31 0x51429a897301d6))) (q (q (w 0x20c43fe8985095a 0xd52075c4f508da 0x4c429d414589ea 0x1ddc314435587d6) (w 0x207c41887fd0a66 0x1bcc55044bf905e 0x1d8228ccb3d104e 0x2b443d745eb8336)) (q (w 0x144634485108cbb 0x19a619280570711 0xb1409984fd1321 0x2f1400d87fe8ceb) (w 0x195c1b346978ce2 0x13b420b84a086cf 0x18543b4870c882f 0x17400e84d68d57)))) (q (q (q (w 0xb0411181d106f2 0xf41e081630342 0x1760c28c250b5e 0xb060db87691409) (w 0x19f434e84751679 0x1ac61ed85388783 0x146634e846f0a31 0x12e4299839b0da9)) (q (w 0x1b3602b8c5c8737 0x1c8403e85e50465 0x8ce1c8879280fb 0x189431481bf0131) (w 0x6fe3eb885e8133 0x1db236dca0310bd 0xe7440c470d880a 0xcbe2f8832e873b))) (q (q (w 0x122a38bc6c70e11 0x1760c2826100ba 0x61634f846f0d51 0x29d2396c06f10bd) (w 0x195c485436986d2 0x24fc340828f01ae 0x35e25a853b0fee 0x10c2119c51d0465)) (q (w 0xfd431f4431896a 0x13d425243f58c8e 0x104427a8b608e93 0x2ddc439474b896a) (w 0x1d9e1db886c8ec7 0x1b1c28e80df12d9 0x1db61a5837e81bf 0x16b23b9c47316b1)))))) (q (q (q (q (q (w 0x171c2c8415d82ba 0x5ee28a817a8b23 0x234a0ffc1ff0e99 0x219a2d6c69f0d3a) (w 0x31923a6c865006e 0xd241c947778692 0xc842d4837f183a 0x1c4c2e68405090a)) (q (w 0x1d3439a8851045a 0x6d430c434990da 0x7cc2a4817b0612 0x70400b81991296) (w 0x9c39a822d0e26 0x21b41a488510b9a 0x5ee564885e804f 0x1cd4428822d0d65))) (q (q (w 0x218c4368027080a 0x6664b581fe804f 0x9d20e0c28f0871 0x14d41cd81eb021a) (w 0x1adc27e844d0d7e 0x20c43fe88271236 0x20a448382ef0392 0x11cc34d867d0d52)) (q (w 0x1c7c187410d896a 0xf4c4b141c985aa 0x7fe583885e83e7 0x258a0aec15d00e5) (w 0x219a13ac2c70592 0x427e82c793f6 0x11cc33d82ed04d6 0x21645838865096a)))) (q (q (q (w 0x1cc034426b90be 0x2164151826b00de 0x13d4163426b90be 0xe6c0f542c789fa) (w 0x241c48d87fd05de 0x20a4413883101d6 0x25cc35482910506 0x1adc33d869b08da)) (q (w 0x26ac43240eb897a 0x31c096800b0ee6 0x219c066885b019e 0x1bc0ae806901d6) (w 0x19ec34d82ed0b7e 0x57642f82c704d6 0x7ae22687e112e5 0x218c436815d10e1))) (q (q (w 0x2e820aec02710d2 0x9ae184896b15da 0x46c0aa8409159d 0xa8c38f87d71592) (w 0x280c0fc82951626 0x8f4150854710e6 0xa0e135883a8237 0x21cc16a871f0ac2)) (q (w 0x9c436815d0236 0x46e42f823d10c6 0x217c08d82a50a55 0x1d4208dc86310da) (w 0x11cc432415d85a2 0x21b40ae88628523 0x21b4295886282bb 0x18fc339865c852b))))) (q (q (q (q (w 0x1a3c2ed808d102a 0x46c12388630b7e 0x874154815d0e56 0x23643682950ac6) (w 0xfe4028878502a9 0x7140be88a701aa 0xa6410e808d0b9a 0x9c14a82ab0ac6)) (q (w 0x236436872b10c6 0x185a06ac4b91301 0x17b20aec7310e36 0x1a240b58569064e) (w 0x7160b985ab0ab2 0xf2210bc06f042d 0x15642d583330c62 0x16ac01f85ff043b))) (q (q (w 0xbec037885f0ab2 0xe4a14ac06f10be 0x5b43638585031a 0x6c42ac8689147a) (w 0x63603781c50366 0x1bc42f827f0bfd 0x108c5d441c58ab2 0x27c16042998d8e)) (q (w 0xe4c18f87530bd2 0x1a242c288dd0532 0x27e12285ab0ab2 0x17fa14cc5ed1029) (w 0x14bc14a873b0776 0x1bc42f868905da 0x7143f5800b013e 0x27e57385ab0ab2)))) (q (q (q (w 0xcac0b581690bfd 0x5ae037885f013e 0x17fa0e2c3cb0819 0x2784517801d071e) (w 0x1a242d5855902d6 0x27c0028007052a 0x1c2003c06f10be 0x1a2410b83b3120a)) (q (w 0x9fa038c0070b56 0x156416e8c2508ba 0x217c03885ff013f 0x1e0038af300de) (w 0x28bc12284211751 0x1c62d5855904b2 0x217a0b5c21d05b9 0x5ac10bc06f0b6e))) (q (q (w 0xedc2d58559007e 0x1e0038860843b 0x2e144e2818d0015 0x15640ae8aad071a) (w 0x2a7438d87270b56 0x2a0c5778356831b 0xac40c6818b0c22 0x1720c6cac108fa)) (q (w 0x65201cc5ab0072 0x1adc1f285d109fa 0x218c2b4885b096a 0x33429b886d10e6) (w 0x118c225879700e2 0x217c43886831582 0xa640d9816d13c2 0x1bc01c815d071a))))))) (q (q (q (q (q (q (w 0x156401f8ad10d12 0x2a74393871b0b56 0x6cc0b68677166e 0x5741c683910532) (w 0x63438d806f15a2 0x1c9c2ac803f0072 0x1c634485ab153a 0xc941de83310a99)) (q (w 0x21cc433800b139a 0x217c2ac85730fd6 0x1a242d5887100de 0x57612e858c80df) (w 0x2b04297806f0919 0xfc01c818d0e36 0x16ac54e87270ab2 0x572037c071048a))) (q (q (w 0x1c4432806f08ba 0x1c5608039031a 0x16ac2ac803f043a 0x2a743998868800f) (w 0xfe28787168073 0x1e0038039042d 0x27c02e87eb0101 0x16ac00380ed02d6)) (q (w 0x1142003c6890ab2 0xeac0e240398e8a 0x1c60a8807c80df 0x216203ec2d1158d) (w 0x13dc25e885b0286 0x20609485390a76 0x3fa04fc68106c1 0x119421840ed8cbe)))) (q (q (q (w 0x13c43886810822 0x5ae276845282bb 0x1a2c20c847d087d 0x63648081f282db) (w 0x19d20cac60d1781 0x1c3c0fd41c58d6e 0x404031840e83e7 0x17dc5fa40dd81ba)) (q (w 0x85e37f853483f7 0x2c5210ec3fb0725 0x14bc490425d8456 0x246c0f2427f85ba) (w 0x10b20f2c6a10de6 0xa562088465096a 0xa660278a6710e1 0x110a152c1d109ad))) (q (q (w 0x1b0c26686910196 0xa8e151885e8197 0x24d2154ca07143d 0xcb452942b18cae) (w 0xbee05a879c858f 0x24b2195c83d10bd 0x11b44d2816b0aea 0x12d4086897282d7)) (q (w 0x17bc3ec410d88e6 0x2de05b885e8693 0x7121abc4ad082d 0x90442f41c58d42) (w 0x1ae425686ca8483 0x49c0f8807e86c3 0xe3e49f853c824f 0xe4650f891d135d))))) (q (q (q (q (w 0x18a21cdc7a910bd 0x26a20f1c5f903c6 0xeae34087db1086 0x13041d5877101e5) (w 0xab6156885e81e7 0x217a0afc15f10bd 0x95442f425784ae 0xa86150885e84ab)) (q (w 0x2ea12dc25b10bd 0x2cc42f40bb848e 0x2b6056885e8167 0x217a058c0b110bd) (w 0x1a3442f40b98172 0xece34c885e8757 0x217a0b2c16510bd 0x8fc42f423d847a))) (q (q (w 0x59e0b3885e847f 0x5ca0b8c17110bd 0x91c15b4173848e 0xeee4db885e856f) (w 0x217a14dc29b10bd 0x62442f43bd949a 0xf2650b885e8313 0x217a1fcca4f10bd)) (q (w 0x294442f43fb93ce 0x105e518885e881f 0x217a0dac2470369 0x25d442f442195ee) (w 0x10b648f885e8847 0x217a221cb2910bd 0x24442f4453935a 0x11765ce885e8123)))) (q (q (q (w 0x2f1226bcc4510bd 0x26ac42f450f848e 0x1536608885e8a7b 0x217a2c2cc0f10bd) (w 0x91c05f45ab984e 0x3e607c885e817f 0x217a215c2470855 0x93c42f45078a0e)) (q (w 0x1ce039885e849f 0x217a0eac1d510bd 0x2ac42f45b790ea 0xe5e12383968157) (w 0x217a136c24704d9 0x91c3c54105820a 0xad612382b48bd3 0x217a248c49110bd))) (q (q (w 0x158442f45f78c26 0x15062a0885e8ac3 0x217a2fcc62f10bd 0x91c1294187830e) (w 0x17fe4ff885e84a7 0x217a004c2470011 0x2dfc42f41af835e 0x184e12386968c1b)) (q (w 0x175a30bc7f310bd 0x27d442f4247848e 0x18a630d80268baf 0x9d20e0c4c10381) (w 0x10e213ac50b0a06 0xfbc10e44398982 0xfbe5688614843b 0x11e420c869503e9)))))) (q (q (q (q (q (w 0x18be3278b9883eb 0x18c620c847b0ddd 0x193632686570fcd 0xc844d987b30701) (w 0x11fc10e8b170832 0x1b145c984d3098e 0x1b1c28e87048703 0xde41bd8460898f)) (q (w 0xdee027887086f3 0x1c0232fc467038d 0x42233bc681051e 0x6cc15380ed81da) (w 0x17742df8566854f 0x13141c4431f863e 0x83453d468d8b7e 0x8362cc85f107d6))) (q (q (w 0x17a234bc3a709d1 0xe4c20d89b30032 0xe141bf83a707e2 0x9421bfc5bf0642) (w 0x106c24e89b3012e 0xd742d8809509d2 0x1a5422580030d7a 0x17a204ac52f06fe)) (q (w 0x1b94430822d0d9a 0x25e35385bf04ca 0x25604a886718a2 0x1cd4386425190d2) (w 0x26cc00c805a874f 0xe9c2a8861302a6 0x10142df8321079e 0x26ca02dc7350f9e)))) (q (q (q (w 0xc8402b80190c26 0x1ddc02d803082a7 0x9442d484d30726 0x21a2018c37f0642) (w 0xc604a80310702 0x15ac31a875710dd 0xc8400c80230712 0xc44f68c510b7e)) (q (w 0xc6018886e80b7 0x18f204ac72f0b91 0x25435e85db0e46 0x1ed41ae837507a2) (w 0xdfc02d8031000e 0x13a2018c5bf0642 0x19c4028831f0f9e 0x94c4d98627048e))) (q (q (w 0x1a5401880050012 0x2ea018c5bf0642 0x1104338841d0afe 0xc8434a8031087e) (w 0x2f8c1c940318b7e 0x143c005831f00a2 0x28dc27386710836 0x16fc1908695087e)) (q (w 0xfc40f3405b8062 0x10741c9850f0016 0x1db204ac5bf0642 0x26ca05dc39307e2) (w 0x133c05d8095053e 0x16fc018805b09c2 0x54c34640bb8642 0xc402d84cf0176))))) (q (q (q (q (w 0x10b2018c5bf0642 0x2ce202dc5b70ce2 0x16c3e440bb8cf6 0xc8401885f70b7e) (w 0x54c01a838482a7 0xc42fb805b0016 0x2ea018c3210b7e 0x16e2d6887100d2)) (q (w 0x4dc20d80b707fd 0x118c02d86e50726 0x1b9202dc48908f6 0x21c2034c0310912) (w 0x150405b8859097a 0x16c2548069098a 0x10241ec80310642 0x219a02dc3f107fa))) (q (q (w 0x11ec02d80698006 0x18b42c4405b8062 0x1a5402d85591132 0xc41b985bf0642) (w 0xc41b98c2480b7 0xacc45840bb80b6 0x1bd427a888910f2 0x1bdc06a886a82a7)) (q (w 0x79e35b87f51236 0x14e4094831110c1 0x16b41ec815303ce 0xbbc1e986350c72) (w 0x9ec4d786b71212 0x118c2e88791051a 0x59c018847b0176 0x204187415380b6)))) (q (q (q (w 0x99443388610a92 0x18d40a988410ffa 0x4f41ec84630c72 0x59c018847b0642) (w 0x12e40b5408180b6 0x13d462b81451206 0x24a4433886b1336 0x1bcc48d89850ffa)) (q (w 0x16b441c883f1082 0x44442d41458d6e 0x14e42238131015e 0x214c42c84f5099e) (w 0x11420a9c9af10ce 0x13d462b816b8aea 0x2614494886710d6 0x1fd43fc86f31236))) (q (q (w 0x159c1c9814502a6 0x16fc30d86950102 0x10241ec847b08c6 0x2ec19083f107fa) (w 0x16c0b481670062 0x5fc25882608103 0xb7c049800b0076 0xe5c58188608077)) (q (w 0xe4c01d8c5b0936 0xdf41f883fd0b7e 0x59c0188321027a 0x204439805b02d2) (w 0xec39e856a8077 0xc8402d837d0b7e 0x13341c9403b8062 0x1a401d887080b7)))))))) (q (q (q (q (q (q (q (w 0xe4a01dc03108f6 0xec43440698836 0x12141fe83f100d2 0x14403a403b8062) (w 0x1c7c37e40698016 0xd41c14075845a 0xc424288688103 0x25620d80948177)) (q (w 0x2c0c3d382b71449 0x1b1c267849b093e 0x1d40f6414585be 0x16fc37a81450e3e) (w 0x1d61168321027a 0x1adc49a83491219 0x315c0b5886a828b 0x20e4379891b03a6))) (q (q (w 0xc1c0f5827b0db2 0x13d435b81450252 0x8b403a854910e6 0xc438839710c2) (w 0x118c2df88670d3e 0x2ec01d803108f6 0xc8409e867f0952 0x8644ca838280eb)) (q (w 0x1ce4323863d033a 0x51638187ae8177 0xc424480750dc9 0x46c2a680c080eb) (w 0x54e244861b06be 0x1d603a80310876 0x288a0b5c67b0da9 0x3843d3417f8192)))) (q (q (q (w 0x3863638521094e 0xe4c1e786071609 0x16c43d087ff0706 0x5fc00280230032) (w 0x11ec2df832101c2 0xc421b80750076 0x51432340e185ce 0x15ac33981cd0116)) (q (w 0x4f413b85df0ace 0x16fc19086950362 0x202045c0e10076 0x16fc1908081807a) (w 0xc423d83870076 0x2aac3ff408b8116 0x269c43040e18b7e 0x3840c18051072e))) (q (q (w 0x159c01185df02e6 0x16fc19086950ffe 0x2bc034834481c3 0x25c05d822d1886) (w 0x156c433800310f6 0x12242df83210046 0x11ec045803b090a 0x3842ac86730062)) (q (w 0x2bc369866480d3 0x21ec1cb809710c2 0x25a034c0690b7e 0x1b92034c069016a) (w 0x1ffc18f809502d2 0x1a54034844718b6 0xc424485bf0642 0xc40a9806980ea))))) (q (q (q (q (w 0x22e03980c080eb 0x2c405c80810015 0xc8401d806900ea 0x13741c3403b8b7e) (w 0x1d6058825680d3 0xb5a040c2df0e0d 0xc401d842706be 0xee0498bea8063)) (q (w 0x2a04ac0af17d5 0x25e628853d0162 0x2c627a85f11851 0x1bcc4c48a61089d) (w 0x2ee27985f3067a 0x2f0a070c4f501d5 0xf9c1cf40eb8e3a 0x54e27e8a5e828b))) (q (q (w 0x138c155814d0b49 0x5fe4a7883482e7 0x124a019c0330225 0x784317411387ca) (w 0x26242f886a103c6 0x20bc40f88271236 0xb6016836a833b 0x22fa0d8c47510c9)) (q (w 0x4620e6c1b10b66 0x114c2a640e381c6 0x74e11e82610306 0x218413286a70115) (w 0x8f40ea82608117 0x60c01a81a483c7 0x166c334886283cf 0x112c01b8001091e)))) (q (q (q (w 0x2b7a0f5c8650d4e 0x334421885b0f62 0x4d443388710f22 0x214c0f583a110e6) (w 0x18e4100822f0102 0x6a433585d10c6e 0x6409e856d0ad6 0x114c28385f9004a)) (q (w 0x24c43581e70016 0x15340b3872d0b82 0x304045827b1012 0x22e43082650d4e) (w 0x21cc0ab85150c41 0xea42f785f100f6 0x8d40668ab7071a 0x17443e081d90402))) (q (q (w 0x5d40be866b0aaa 0x15b42b580ab0352 0x9400f801909ae 0x1cc40485ff10da) (w 0x8f402e886b02ce 0x219c435869d15ce 0x30402e82310002 0x22c132823d0d4e)) (q (w 0x98200fc86110ca 0x5f45738c3503e2 0x73421c887107f6 0x4433801f0b8e) (w 0x1cc02e827b0462 0x22c11e86a70182 0x99428380a110ca 0x1cb4118401f90c2)))))) (q (q (q (q (q (w 0x1ee137826080bb 0x219c067801f0a99 0x1a9c06088650002 0x2184132808b00ba) (w 0x2184132854c803f 0xeea049c6a70182 0xb7c01a815f00f6 0x60c1d9823d03a6)) (q (w 0xa2457c878280f7 0x1414483891b0f8a 0x20a44138af509fe 0x19ec34f86a9011e) (w 0x304a047c5f10d6e 0x59c04787650b8e 0x1cb4435807b10e6 0x33c433800310e2))) (q (q (w 0x7c04984530306 0x994045886d00ba 0x7e43086a70182 0x12ec58586b10715) (w 0x1764c9878f095e 0x316c33f836d10c5 0x21b4393866d10de 0x158c05e84570de2)) (q (w 0x3144431407b8d1e 0x19fc001836d10ce 0x14dc0e382d68117 0x1c5b1886b08c6) (w 0x21a427e808b10de 0x2642045c427002e 0x218c35a869b08ee 0xedc295898710de)))) (q (q (q (w 0x12a4045886d0e56 0x13f42b1812d00f6 0x40a03dc01710d2 0x13441df80e70602) (w 0xafc03d885909c6 0x216c16a88730596 0x61c168856305a6 0x22e2a485e70d1e)) (q (w 0x29aa035c06b15cd 0xbf40ee808f82de 0x464063806b054e 0x158c2a485e705a6) (w 0x31c047406b85a2 0xc1433583ad0ade 0x1a3c00b86eb08ae 0x21ba047c1190bce))) (q (q (w 0x23c3938a3308e6 0x216421584b7025a 0xafc432868500d6 0x13f416885630a92) (w 0xb54439801710d2 0x1ae0c382d310b6 0x19c5af813110a5 0x21bc084869b0cfe)) (q (w 0x1c9c180886310da 0x138c2618c5b017a 0x1ec0458859083a 0xb442b182bf00d6) (w 0x21cc00b886909fa 0x61c169885b05aa 0x1ae2a485e70d1e 0xc00580cf10cd))))) (q (q (q (q (w 0x1ee43780b5015e 0x1aa42c983171175 0x1ad437d884b130a 0x1b92045c69b0cd6) (w 0x1bc407e81dd02c6 0x19fc03d82910116 0x1c9c17f872b10de 0x13f41688563057e)) (q (w 0xb54439801710d2 0x1a3c0c382d310b6 0x1ee03585490bce 0x1a6c14883d51321) (w 0x128a045c01710d2 0x21bc3cb83111002 0x12a407d86b50116 0xefc37584e50232))) (q (q (w 0xafc03d84c31872 0x13f416885630596 0xb54439801710d2 0x179c34782d310b6) (w 0x17a203dc06b0a92 0x19ac21e856f0046 0x179c34786eb08ae 0xabc2f4408b817e)) (q (w 0x1a8c26f8b1708c2 0x11ec4ab83211726 0xdb443388630832 0x21bc436867f0006) (w 0x2fc04587270e56 0x61c035807b10b2 0x216c16a88730a92 0x21a4168856305a6)))) (q (q (q (w 0x64529406b802e 0x21a40a7886c80f7 0x1ccc398886b05ae 0x1132045c0070d4e) (w 0x169c047c4fd08ee 0xc4077886310ba 0x1c43785590d2a 0x24c3d186e48127)) (q (w 0x2142049c873000e 0x3bc42840ab8f46 0x156404988690156 0x17041fa40938d2a) (w 0x1cd458985df10a2 0xcb461a84828157 0x1d94433825f15ce 0x1744254816a815f))) (q (q (w 0x58c05780f50146 0x261442886a912ba 0x1e0c424884b120e 0x21bc055886d0462) (w 0x1a8434186b71502 0x21c40c3809310d6 0x1524169885b00d6 0x21cc15f82d10596)) (q (w 0xfac52540a385aa 0x974431885301ea 0x1a9c1188737011e 0x13f447c884d103e) (w 0x17c4350887110d2 0x2ae435887310da 0xccc16e808b0a6d 0x21cc0b180ab10de))))))) (q (q (q (q (w 0xf8c50c408b884e 0x257c36a83d3057a 0x166435086830d6e 0x2be16b8b648157) (w 0x2ba205ec6a710c6 0x109c53c80bd029e 0x534436886910d6 0x2ac2e881dd02de)) (q (w 0x83442989f300ce 0x6e4436808b10ba 0x21244838b5710b2 0x21c443484fd11f2) (w 0x22e439886b0d42 0x21bc431859b011d 0x2a6404583b70062 0x21a427e8b5710b2))) (q (q (w 0x24c43586a10146 0xb2c16882bf030e 0x216c16a88730a92 0x22e035887105a6) (w 0x2a640ee806710a5 0x264442c81630262 0x1a6c1488b5710f6 0xedc58985df10de)) (q (w 0x219425a84fd0d6e 0x21ec24582308127 0x61c0498865021a 0x216c03588710116) (w 0x152416a887305a6 0x28e15f82d10596 0x219443189bd0225 0x2a41a0873e8157)))) (q (q (w 0x5744078295014a 0x2ac1af879710ce 0x273c3fe86d50ba6 0x212c427893f120e) (w 0x1c435875b1092 0x24c43680a310de 0xb4415f84fd096a 0xb4c42d85490596)) (w 0x1a0416a88730d6e 0x1ac438808b10ca 0x93830e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,139102516093015),(3,2040039),(4,85771907293237),(9,106113677393950),(10,4685909879624235917343),(11,16980385985),(15,1572985),(19,1013416027151532104),(22,54504311113123151871359202036554203175),(23,54504960150234700260387877024921362500),(24,16174981321),(25,2619698892536864374823),(27,123703179010133),(28,29319919527920164951080992),(29,118761551634579),(31,1153061707440677054),(33,1376352),(34,812122821504678280811744927751),(35,1843241),(37,132506252222621),(39,16979255381),(42,1080990367828877417),(45,1139532216055480524),(46,58488607920742928852792515957224636445),(48,15089778950056423038980),(52,117657744490628),(53,16980123839),(55,8855513638850856026253),(56,1148549861475885213),(57,12617850932),(58,9002970472558433034292),(60,72845418376549429549342860),(61,73752444958323253210849413),(62,127006546477231),(64,1153061709118554284),(65,1080990367828746281),(66,7674638256168252850309),(69,14295769279),(70,1139516816717905992),(71,314474553374930040516258545695),(72,12751790132),(73,12953575521),(74,972894630990553235),(75,968391031362994228),(76,61146779990769586458193985707245371408),(78,626467785767267332048431906980),(79,314474553079750605192651513876),(86,86321663205428),(87,1121506816187596872),(88,21104030026474001167370967570203729952),(89,86321663090740),(91,117108525670452),(92,117107988668468),(93,8376927354313403025639790586028111),(94,16710795336),(98,14429708420),(101,76472749431401102286930054),(105,2535600813381616266737337235660829),(106,314474553005990655443782287404),(107,309514329519480530407497400349),(108,1076477972109123721),(109,1711436585126035516),(110,326707630253518710233325391745822972084357),(111,631415919036265033522105000068),(112,2576175541247426891916886722117661),(113,139103322161272),(114,1148538315798208669),(117,1148550411231813822),(118,465521675725584822268471689356),(120,77380661425339424266764448),(121,309511609325593316669022961676),(123,812122821726039217393512292420),(124,117109330845748),(130,140204713123892),(131,38388006895679902000398401),(134,38388007003775639711555615),(135,703178657696796512912113115156),(136,10671505540),(138,9408884439714182652111),(139,761165517536550997),(140,16980295892),(141,869261256052768820),(142,68007944125088694094856325),(147,4503162921708420250694875018789000),(155,85771571437601),(162,106389051217824415411085329),(163,1153060605781074065),(164,140200283308198),(165,972894631259168916),(167,4685981958111478079561),(169,14093884494344469569567),(174,1531277205459083284),(175,95119098552372),(178,92919806599220),(179,11342749748),(181,14020088513051010891868),(182,1121517267924459716),(184,11074052148),(185,9335011874131072393349),(187,99135754550050072937701446),(188,111225344864159682557190192),(189,1148550411030372404),(191,21103786600415720133422095515993243679),(192,1148550411634614491),(194,13872496542763149090889),(195,12953575476),(196,103363288014900),(198,63140865403075486146672815893079564334),(202,9445881510652964102334),(203,15235268774),(204,9445818459706277478588),(205,34156250045217882449068076),(206,113945944480637461352546351),(209,109957673066583),(213,9408852905719020175553),(214,35062427847049946270531604),(215,103364026220596),(216,116556353445961),(218,1135011021691519029),(221,16712015912),(222,1013431976379195590),(223,1148550409083945012),(224,309521583664707542088912445460),(226,314474552710815725917550682143),(227,38387564200847579227545673),(228,1148550409084076192),(229,126034501461787381667758092),(230,116561655308377),(234,9408699758039968940084),(237,623994323909180582197724250245),(240,13577312602188096593959),(241,9408600677198899347508),(242,8376949640860924514815124446044242),(248,12819341489),(249,9408979025203170099420),(250,8302025744948517314766),(251,1153027620096827559),(253,2576145823432560149684795973550112),(254,131957436235919),(255,117110941655092),(257,1783487578738401321),(259,1783494178157273166),(260,140204712665279),(264,8620331124837915860719091705299020),(265,5192928283521582371481575832928444),(267,314470019017617731374748778528),(270,123709689569481),(276,124826276857169123925016614),(280,131956831363177),(281,9445881515601102069975),(283,4612240023311276949550),(285,77078282337941882249027756),(286,1466420),(287,12550823988),(288,12013690932),(292,8707908157214960156809),(295,604172774658065048909860995124),(298,1098981675118002228),(299,1098976176620339252),(300,1044962122311327879),(301,846769649215381556),(309,633902378027315076080547979398),(310,139095066730549),(312,2576175540340142186356811485421599),(313,13872523567109692366921),(314,4685900878472496381983),(319,136904298537032),(321,633902378027315076080548069510),(328,116556353511513),(329,14020088505352482988085),(330,102763306875732796166021188),(331,12819202207),(332,102762974703728482190598164),(333,103915527053364),(334,2109625643747527731878833028382751),(336,106115557072948),(337,106115556941876),(338,1044942877569163397),(340,2576175538829538359203331123642448),(342,103915459944500),(344,2576158206762072624727727478038560),(346,5111711971772292256281481385705525),(348,1135012671898640540),(349,140204712665248),(352,9408938480159857950892),(353,77077839584549018143350918),(355,9002984003701568602245),(358,1153046312130044064),(359,1148557009375207613),(363,119305065365576),(364,1022576860013929463193333850185),(366,16711876777),(367,17114325164),(368,2292184664666116030829683314130976),(370,115457101795695841719599151),(372,129660873218382780596396061),(373,127558852591782),(375,14020097521899533074524),(378,14020097521899197399100),(380,58488567355925535491650972809385312288),(381,990910129816969349),(385,8377269068686498840691419797708870),(396,76775645027646455489609894),(397,3320792278522472734724),(405,1098981675117879348),(407,21103786602893413711411754050118877216),(410,108203214796074095909396553),(412,136904298799297),(417,69277554573364),(426,106389641527147773028458513),(427,309520676712101926535529283616),(428,77077507516126396958646406),(429,14020088509750731038780),(432,309520072249205631669158510624),(433,9445746381771072979101),(434,240189082487614001732624154655),(435,15385147571205036466236),(436,7748766872050815147554488925798470),(438,314473344264683517546634403869),(439,2535588435190149223542019976560672),(440,140204712779969),(443,8560212598639050236040),(444,584374801858733919802578206857),(445,8322211925),(448,123709488275657),(451,117658348593286),(455,126034796776346090681770057),(456,314474553079777631738687561757),(460,140204444229801),(461,136901815214132),(462,14020088513050675093573),(465,126457259958377),(466,140202699579596),(469,16712114228),(471,1153060609002856636),(472,106389051190801168647921696),(473,16443416628),(475,16712081601),(478,136904768684084),(479,1153060607593136285),(480,1693419987257696329),(482,139104127500494),(483,34155954870293305093595168),(484,1098976177224319028),(486,7637744768020833730696),(490,1153060605780566049),(494,85768417058849),(495,1787975784867209222),(500,111225344864159680946511889),(502,309518863286488021993932832784),(503,1080995317645164722),(505,69521536649080877033783430),(508,623995531359238160629116338228),(509,139100905914420),(517,72846082454832482526281868),(519,97866468073524),(522,56494725339962520523142921374530584580),(523,124807187562548),(528,139101174267956),(529,134153036267572),(530,117108525670534),(533,85767611654165),(535,12544200349672429617172),(536,841837009926003066741801500692),(537,123151275712597),(538,2352999702199755993894608833871892),(545,959364588843016244),(546,1121528813534683332),(548,1148557009912430812),(550,38388007003775639510253630),(552,1540282755513507910),(553,117107988676660),(556,7708157486397560836224291328073801),(558,97867072053300),(559,114852565098911131306205244),(564,9408852906269715611783),(584,8117540287063797563444),(588,9187469457737461080260),(592,2393564522011669832017055712854048),(594,37782510954693660795731988),(607,513188183530213699380055531128780455804976),(610,132505782591689),(611,1153061708313092311),(612,871543943390394558302225358921),(613,123709890871453),(618,1540298698432110662),(620,9445881502405955821775),(621,9408965514402811355295),(622,1302660),(623,139103053717710),(632,1013431426824708302),(637,106389051190797869844267039),(640,119861063303365),(643,81922609283100),(648,136905372737751),(651,73753035276651610053574804),(652,4464634540025174442057),(653,9445881514501254660255),(655,1139531116677685405),(660,17181909224),(662,9371954918371362455710),(667,136903760986196),(670,968391031362986036),(672,8117553797861739757620),(673,2353039319605706712966174352154692),(674,792726454156722311),(675,106114818867366),(676,12953575596),(677,76171329727821077353734340),(679,1022576860013929463193333850182),(681,12013584516),(683,27112816739),(686,9445881522747256512685),(687,633901773859652265782103515293),(688,140200685658164),(689,139101174472878),(693,129757942939812),(696,1071984270166614182),(702,2576175540341064600133235500367910),(704,299616552525263439123412410385),(705,106391227947138112050356255),(706,11007066164),(707,140196054564916),(711,139096341798996),(712,76171182086305695495692421),(714,309512818362206001125912772628),(724,123709756711113),(725,1121513416210751540),(728,127007888842916),(732,106389051208816667205836831),(737,462804790492092632361410888233768722792454),(738,106390084249003342296588320),(747,1098984423897276468),(748,124826276893197370785456201),(752,1148557009375371469),(753,1081374),(754,1153027618217631889),(756,85771907268661),(757,487303126885849985666127102890798314111020),(763,972894630654926900),(767,86321663098932),(769,121510330744989),(774,117109934825524),(779,1098971227744149556),(783,70125999545371894375547016),(788,1085491218207416392),(789,140204712902849),(791,13208422760010325221414),(792,1148536116775346377),(801,77380144857966263972503728),(804,7121298999746992775313),(805,3991994021927009293503177106326372914431328262),(806,37782510954694210417598493),(809,1720466325644230707),(812,846764701413171340),(814,1076486767530885288),(815,38387564200847579160420425),(816,124826092412252981700476978),(819,136905372655829),(826,314473646569853337156956200991),(827,14020088513048594522141),(828,1121528813937500376),(841,77077913376038260135559344),(843,9298167940976811319452),(853,631421964071223004235155488940),(855,9445854496201958408404),(862,1135030266232430748),(869,2535603292888472296343975930331168),(872,139104932864213),(877,106115557081140),(878,1148555359034204353),(879,1085491219885859022),(880,9445818464106941382829),(881,16711950529),(883,14161526950),(884,38388006895682650913808404),(889,3383639),(894,1153054009516957872),(904,9408979020803647176917),(916,139104395731121),(918,1892404),(927,2804229396311381688324),(928,4132561614353581309996),(929,9408965510005369061569),(931,1153061708312854707),(932,38388006895679902000087060),(933,38388006895680451890552864),(934,123709421158521),(935,126035128817741066922393660),(938,3547445),(940,1121530463808921769),(942,12483657775),(943,1148557009375387855),(944,108202919607636519910301769),(945,16712081534),(947,16711688304),(948,140204578291884),(949,140203907670182),(951,68626588210661664615649895393568415814),(952,3547421),(954,16643432489),(956,3350817),(957,3252517),(958,118211795460245),(959,3252519),(960,990910129817288852),(961,14093884498193834369086),(963,37783101318059662709833774),(964,63473212942076378570752009616767696940),(966,136905372737737),(968,14020097521899533074492),(970,16980582512),(971,16711868617),(972,75264118773201901591314632),(978,8228238767004277309588),(982,9408965514403885097150),(983,1035932379846656168),(986,574473699433001609407595872390),(987,3252551),(988,2535595865248236584062326535585824),(989,9445872513898600054941),(991,1220745),(993,3514697),(994,222657145061452),(995,16845881510),(998,4464634540025644245065),(1002,309519165997544756919897989124),(1006,1148548761762906278),(1010,1139538264241840292),(1012,314470926228473254314601037868),(1013,1044962122311213191),(1014,13909975503810734030908),(1016,61147063979169079650284075099575926860),(1022,3514721),(1025,279805582297442758076450619465),(1028,2007092),(1029,141303955857534),(1030,3481959),(1032,8892402629997260832849),(1033,2352999702804366491168061698736148),(1035,77380144799411771899838671),(1038,85770296336469),(1039,3481969),(1040,7748727289404285895216090713956439),(1041,1044959372659425413),(1053,140200686010534),(1058,103366958043227526810714191),(1064,1843368),(1085,11275280437),(1094,1148557009912447198),(1095,139101174472756),(1097,20771581045703950444968155034079952928),(1105,1139543212446990500),(1106,77380661434356521609183406),(1113,106389051208817216625811473),(1134,140203303690415),(1138,1148555359034024095),(1139,14093884498194371297374),(1143,14020088513049064284205),(1144,111225861422538290866479152),(1145,954873080286290009),(1148,14093884498194169839678),(1151,113643639274794003492175945),(1152,14020088513050473570349),(1153,14093884496543895789647),(1155,3416445),(1156,14020088513050138124341),(1157,2535603292888472287334577115463712),(1159,1022569908321500267456127115302),(1162,139104932995241),(1163,9445881522748330311893),(1164,106390158108042179712901137),(1165,3383679),(1169,119305065463880),(1172,13872523567109692391477),(1176,1139543211641413789),(1179,14130642861308324216864),(1180,111225640025578959729721392),(1183,3416405),(1186,15637348424),(1193,3449173),(1195,1139528917520589001),(1201,3320765255823988736044),(1206,968384434159108228),(1208,15348127969073642995744),(1209,38388007003775639376035900),(1212,29319661241973535297241117),(1213,7969952819276588228755),(1215,3514709),(1217,138544975421525),(1218,3449209),(1220,3383655),(1221,314474552969101674194794111049),(1227,1121524413742579784),(1239,14020097521897922011165),(1240,2576168111189302633407583976308806),(1246,116561655111769),(1247,16712007896),(1252,136904768659657),(1253,86867928686625),(1258,3449161),(1259,2109610786955935926285395525107720),(1260,2109610787560398836092710112460808),(1263,1204254),(1266,15503515688),(1270,14429503620),(1271,217709342736460),(1272,314472436869243447634991497248),(1277,1761310),(1278,118206023606367),(1280,1837530776884428881),(1284,14020088509750529646652),(1285,3514711),(1286,106389936675054051691593757),(1289,2292179711696774792755625400336416),(1295,14093884498193834369118),(1300,786473),(1302,136904768676053),(1306,29319919509905216216023072),(1314,1148557007630377119),(1324,37783433260371048564957213),(1325,9445818464106941358256),(1329,124825649627337670391423046),(1337,314474552157359355011298205716),(1347,16443228326),(1349,1121530462735098049),(1353,14020088509750529458235),(1356,106115557081245),(1359,37783396443447944108728380),(1360,12618036865563303231561),(1363,1153061709319749791),(1369,17181909208),(1373,1153027619291398301),(1377,886400735498763035596462563366),(1378,139104395731104),(1379,127006345150639),(1381,14093884496542821785631),(1384,16040476847),(1388,1148555358832672879),(1390,2576175530970856381356046513578004),(1394,131951059410985),(1395,1761412),(1396,1081430),(1400,9445746381770133438623),(1401,16980582641),(1402,933444573054567718107344601165),(1404,1819524072808636460),(1406,72846340826363998915141768),(1407,14093884494345342009403),(1409,1148550411030372524),(1414,1783495277937418316),(1415,1121517267924459668),(1417,132504104681649),(1419,981902929958609095),(1424,2352999702804366491168061698342932),(1425,77380661420845722727334094),(1426,7969930299079227113607),(1427,14093884498194169970782),(1430,1148538315999994054),(1432,347124904190207610425597335876238062354470),(1433,2535600813381616266739538607964192),(1436,2454463750953809599533818548191264),(1437,1148554810553540824),(1441,1148554810553467073),(1443,15237474527328661594185),(1447,2535600813381616266737337235669021),(1450,38388006895680449608409117),(1455,299617157098894243277373513760),(1457,139104932790465),(1460,2292184663456931934276724996833312),(1463,15200554017583746711632),(1467,17114800369),(1468,52896666541324006669254792),(1470,604181237950603200797040853126),(1475,1153061707843117231),(1477,1148557007496159389),(1479,9445854489604888641736),(1480,16711852233),(1481,120960709206217),(1483,1121530463204860105),(1485,1153061707239014572),(1487,9408965514402811355326),(1493,9003002018649834406021),(1494,9187469459386929922181),(1500,8117540287063193264261),(1502,9445881521099398504670),(1503,1153060609606951132),(1512,9002984002601856114836),(1515,1148554810553598177),(1516,999917878962176135),(1530,314470019017617729175188652064),(1532,77380661380308926490812592),(1534,569519521424225367597751271558),(1540,140204713124056),(1548,1144046262788145329),(1551,1837528577726980174),(1557,2576175540340953888138649257287712),(1558,1153061709118423233),(1568,2292169806060655839924442538180616),(1577,1153061705090981983),(1579,14093884498193632993367),(1588,117661570236615),(1589,140204713033921),(1597,139101174136884),(1607,16711491673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214423f859115cd 0xce4437874d0c52 0x19dc42c40a386be 0x1be442489070096) (w 0x21ea055c69b0d6e 0x2ac2f7863f0b82 0x21c439a8b130bbe 0xb54439806b030e)) (q (w 0x219415f82cb0a92 0x2ae04988690116 0xbc33084290db1 0x155c3db82390502) (w 0x1f144f789630c3a 0x1e0c17286f9031a 0x241c48d87c308b2 0x20c42858503127e))) (q (q (w 0x23fc2268829104e 0x734055886d0b42 0xb4c42d869b006e 0x219434086b70372) (w 0x21a4051886310e2 0x1ac04581870126 0xafc2a482d510e6 0x219c284865e8157)) (q (w 0x1a24545886b10da 0x2ac4378007076e 0x24c43480a310c6 0xb4c42d82d510e6) (w 0x1ae045886500d6 0x1cc42e408b803e 0x24e35c845e80e7 0x28e17c84fb06c9)))) (q (q (q (w 0x89c055c769097d 0xc1c43482010436 0x53443682d500e2 0x30625b8858817f) (w 0x4a40a680e78a76 0x162c161858c81df 0x3ee1f588b281eb 0x217207ec16710b9)) (q (w 0xac45904103922a 0x1a604880688227 0x232a09ec1a910b9 0x1aa4328869d0862) (w 0x1fdc3fc893f130a 0x9e20b3c5350cf6 0xa541bd416f847e 0x198c3378254831b))) (q (q (w 0x6e616e885c8353 0x209a0e9c5a30001 0x7760c283370a9e 0x2e7a0f3c59d0001) (w 0x2172078c71b01e2 0x1a9405841eb8732 0x6960d2885c8163 0x148c08a866b0e85)) (q (w 0x255c0658b1683db 0xa6a065c34f0832 0x83611e826102fa 0x324061845d0015) (w 0x8e64e583dd047a 0x118c2c981170cb9 0x1c6459d8bd70a36 0x8f401b886f0756))))) (q (q (q (q (w 0xae43d7411785ce 0x214211fc23d0656 0x2c08b886501f2 0x33406480c310ce) (w 0x10a08bc23910d2 0x196407640438472 0x19e0d982ad00ce 0x6dc005809b02dd)) (q (w 0x5f4033825b0352 0x141c0ea81e3041a 0x57c2a2406790b2 0x13413082df0446) (w 0x214c02180670306 0x45c42d812b025e 0x216a021c129047a 0x21a2033c8590256))) (q (q (w 0xf74434409b9396 0x10e396804281db 0x104408bc28b14e5 0x57e207800a8257) (w 0x18c0c4811d01fd 0x476176801e81ff 0x9820b7c13b10d1 0xa5c14d801b16f2)) (q (w 0xf2412a825700c6 0x21bc283800b0756 0x32406180e9047a 0x4a404d816f10a6) (w 0x132c06e409b823a 0x102c1fb8403080e 0x1dc0598063010a 0xb8c13081ef09ba)))) (q (q (q (w 0x2cc07f4077847a 0x1de03b829b09ba 0x71a042c8510135 0x1c4358509191e) (w 0x2b9c28386168167 0x21b40598867019e 0x21cc042827f0eb2 0x1dc43783ab10b6)) (q (w 0x47407480430252 0x141c0af40778136 0x4bc42d80c90186 0x1dc074823d10a6) (w 0x1dc064806680ef 0x2842088adc810b 0x3e430b887110ca 0x9ec433827f01c6))) (q (q (w 0x26e11e83ab0656 0x114c36883f9047d 0x2ce1d58007047a 0x48c0328019024d) (w 0xa5c1278125023e 0x2cc08c823f0572 0x30c005832b0136 0x216409a8853019a)) (q (w 0x4a4176823d10e6 0x21407680670086 0x47443783ab000e 0xd6c1b0404380ee) (w 0x1de2e6885c80cf 0xdea042c16f10a5 0x1c3cc409b820e 0x3763a4837a8167)))))) (q (q (q (q (q (w 0x7ca071c8090bad 0x1a0404940ed8d0e 0x3e652c837a8127 0xfca07fc0071645) (w 0x5342f241078702 0x47e252837a823b 0xec2091c6e906f5 0x8f42a3412588e2)) (q (w 0x4be3408430824f 0x116205dc6a50175 0x12d41f641358d02 0x5be3a5837a82bf) (w 0xba20c4c6a106d1 0x19dc420841108ca 0x21720d4c37b0d6e 0x88442e41b38b96))) (q (q (w 0x78e111885c83ab 0x21720f9c22510b9 0x85442e416182c2 0x856115885c841b) (w 0x2172110c22d10b9 0x170442e42238b9e 0x8ae2d7885c844b 0x2172116c5c710b9)) (q (w 0x16ec42e42398b6a 0x8be117885c847f 0x217210cc21910b9 0x14c42e405980b2) (w 0x136026885c80a7 0x2172028c05110b9 0x5f442e416582ca 0x58e0b1885c82fb)))) (q (q (q (w 0x21720b4c16910b9 0x60c42e405780ae 0x6860d0885c8307 0x21720cfc19f10b9) (w 0x6440c741a7834e 0x64611081a6831f 0x2bf2123c9e50b19 0x662127c07700b2)) (q (w 0x1d1c130419985aa 0x94e0be8a9884a3 0xe0428a83590379 0x976110830e84b7) (w 0x22212fc01b13d9 0x22603281e300a6 0x6da137c00710d5 0xa4a10cc1f30432))) (q (q (w 0xc940ed4277896a 0x279441d427982d2 0x1774193856a84ff 0xa2e63482468513) (w 0x88439a82250c8d 0x145a14ac4010bba 0x6634a801b0032 0x6e1da80210add)) (q (w 0x682010c58f10e1 0x180c5dc429782d2 0x2cb426780de8537 0x131a06fc6310536) (w 0x28b214fc63b0c66 0x63c13042a78376 0x5a441142ad8572 0x69a157c22b0ab2))))) (q (q (q (q (w 0x183457342b1845a 0x1ee00e807a8567 0x15f215bc1bb0d59 0x3f42c242b98b2e) (w 0x279411c81a6857b 0x174c0bb816a8587 0xb7611189c88597 0x7c613081f10341)) (q (w 0xb5411e85610505 0x1b6c0be81268507 0x60c0c841278542 0x1912150c05100ee) (w 0x942171c60709b2 0x228a128c60902fa 0xf1448b42e58cd6 0xdc431584df0a3a))) (q (q (w 0xbe6289881685d3 0x191a17ec3af1145 0x7ce11285df03e6 0xbfe28a846917f9) (w 0x180434986e10475 0x1c2c1e882fe8477 0x145420c8479037a 0x65401f83928603)) (q (w 0x2429f814a807f 0x1b740ea80d1061e 0x90c0db88e50e12 0x2e1c038866f048a) (w 0x2616a803f04fe 0x3ac38486c70725 0x49c039403f8a2a 0xd3433783ee81a3)))) (q (q (q (w 0xb540d586dd0e16 0x1bc03f40eb8a2a 0x7f449c8201010e 0x75c09e406f8bde) (w 0x23cc434407f83a2 0x5960b282568297 0xd520cac33f0aed 0x29c0e041d1896a)) (q (w 0x75410680aa8383 0x84a055c3070402 0x1c5436083710556 0x3bc0aa41d785aa) (w 0xf9443882bb03ae 0x21b408588310ffa 0x21c4522885a81df 0x42c07783c08217))) (q (q (w 0x7c434886b10c6 0x5f40cf40ef8296 0x2c54c816900a6 0x214c0638215017e) (w 0x21b442c83e506aa 0x20c43fe80cf096a 0x19f435488690382 0x216c431814b0d3a)) (q (w 0x7c06680d110d6 0x66205fc0ef00aa 0x3be38f8871059e 0xb540cc82511531) (w 0x704085c71f10b2 0xa0a0ebc86b0b36 0x3bc38f81d7024e 0x218c00f814b017e))))))) (q (q (q (q (q (q (w 0x3be00b8870817f 0x3bc0e0807110b1 0x2fc0e680d100aa 0xa5401f4071803e) (w 0x2fc038872105aa 0x1da456c403f803e 0x8040ea820d02f2 0xfc4324071860e)) (q (w 0x2fe0008866807f 0xfc43383a30001 0x11cc434403f90ca 0x5e611682788297) (w 0x24c4f785d301b5 0x282409741cd840e 0x75e25a893f120e 0x1c1c10681f9034d))) (q (q (w 0x1c543608209114a 0x216c0e8885283f3 0x8cc3dd41d190e2 0x7f638a86c106e2) (w 0xcc0b181490eb9 0x15e42bb856b02ea 0xe740b5819b0ba2 0xc4c32b865b0826)) (q (w 0x10bc0978281051a 0x241c49f84b503ae 0x1aa441389891052 0x652097c67d0d3a) (w 0x1f5432a873f0be6 0x24c06d86d90ba6 0x24e48384b50e9e 0x2aa06dc2150c91)))) (q (q (q (w 0x214c0e883eb0286 0x2a4049827b01b6 0x26243fe812f014a 0x1aa441488271062) (w 0x21ac438869d096a 0x7f416a867d10da 0x36c12981a68157 0x21a2097c21500b2)) (q (w 0x8b40a5835f0156 0x7e402c81548157 0x5ae1168a450576 0x65642c81c110e1) (w 0x7c0a580ab02d6 0x3aa055c231007e 0x2ac39081ab068e 0x8c405f801f007e))) (q (q (w 0x2ae432801f01a2 0x544187820d06c5 0x4f41bc856a817f 0x107c58181630bbe) (w 0x2fe437e83930a3a 0x34638f80770442 0x13ac1ec81f31605 0x21a438f811f01ae)) (q (w 0x219c438842b0216 0xb3c01f814b01a2 0x4a40cc82511532 0x88438f82d5061e) (w 0xd7c013801f0156 0x7c055861b007e 0x186c08d40d190ca 0x7c05580d106be))))) (q (q (q (q (w 0x45436f403f807e 0x14545de866b0476 0x682055c1810e3a 0x183c16081d502c2) (w 0x19cc005822b0ae2 0x33c0638a870dce 0xfc16a89e504fe 0x19cc12340d1803e)) (q (w 0xf407a40d784fe 0x19cc4f280d7007b 0x7c01f822b04fe 0x15c0ea81a681d7) (w 0xd44307800b0582 0x1b9c33982450ae2 0x279413f80d7150e 0xfc075823f05aa))) (q (q (w 0xe4a01fc0d1003e 0x180438f84c703da 0x21b42d0886281a3 0x8e452d80d081af) (w 0x346110871f0c02 0xbaa075c9e50ed5 0x27942ac822b007a 0x11619d8044807b)) (q (w 0xfa07ac267007d 0x1bd41a1811584d2 0x9ec195411f81ea 0x20ec0ba8b311012) (w 0x21ac11e808b15ce 0x52c43084b50b46 0x4b422e885882d7 0x8f40668ae710b6)))) (q (q (q (w 0x47c08a816a8303 0x6ba0b5c03f01ea 0x1aa434e88b50ac2 0x9ec05087f9130a) (w 0x168c59981670a6a 0x5ac2758181007e 0x52c07a867d022a 0x1cb208fc11f096a)) (q (w 0x21a408f816781ea 0x5ae2ff81ae823f 0x21b401f8047023d 0x5ae151816a823f) (w 0xfc08f81d310cd 0x1714051411f90da 0x47e08f88648147 0x13ac094827b1665))) (q (q (w 0x1c7c0bd81bf04d6 0x8f413080cf10c2 0x3d42c3417b823e 0xfc133817a81eb) (w 0x3d40a58869096a 0x4433808b022a 0x46a07ac03f008e 0x169c2ce88b504ce)) (q (w 0x59c08f861b007e 0x2a4a01fc0f5022a 0xfc43240f58502 0x134029800a807f) (w 0xe940658460809b 0x32e23d841912ae 0x17843af805b0e21 0x2b9c11e8164822b)))))) (q (q (q (q (q (w 0xbec42c411b88a6 0x1f720a5c4a9097a 0x14c0378a9902fa 0x4b4429807110b2) (w 0x52c29d83550252 0x31c00580cd10b6 0x18ac43880cf05aa 0x207c41887fd003e)) (q (w 0x21ac34e86a9105e 0x21a41f280550cfe 0x15601f886310da 0xb5402a87210601) (w 0x1aaa02ac01f007e 0x1be0ea820d05aa 0x8f4093832b15cd 0xfc00f80550766))) (q (q (w 0x2cc40ba82b080ab 0x21ac42c828f097a 0xb5403780cb10e2 0xe0400f805710d2) (w 0x11ec3188ae70536 0x25c118803f00aa 0x106402a847b17b2 0x11dc4314055807e)) (q (w 0x7a04bc05500e3 0x2f6404b886904b6 0xfc20c805508c6 0x8b40b4813c80ab) (w 0x7c037809780ae 0xfc02a863115ce 0x1541578ae680ab 0x33c08d4055807e)))) (q (q (q (w 0x25ec58b406f8766 0x11ec14d80df12da 0xc401f40cb8c62 0x15408a887081bf) (w 0x12f43f64115807e 0x42c3548c2d051e 0x21ac430869d0e3e 0x1c408a82650cfe)) (q (w 0x7a038c86900aa 0x131414f81550392 0xc8c02b83890812 0x1184063800b0196) (w 0x1dc23d80cd17b2 0xfc02a841900e2 0xe8a038c05501d6 0x3ac038805501be))) (q (q (w 0x1c601f806f00aa 0x1b2410c822505c5 0x106417f86070e0a 0x32e38e84790702) (w 0x1c406582390155 0xb1a02ac03f00aa 0x99c02a40718d2a 0x2ae050807080ab)) (q (w 0x154065c23d0565 0x1c541744055807e 0x37e438803f003e 0x21a2075c5010f01) (w 0x3aa08ac0550a2a 0x148c28e8603084a 0x3ae01f80cf00aa 0x35c07580d310b1))))) (q (q (q (q (w 0x1494275847710b6 0x21a406f835f00aa 0x1e92069c0550a2a 0x2d3a075c603084a) (w 0x4a423b810b0746 0x88406881c9022a 0x15427580d3003e 0xfc03780df06be)) (q (w 0x114c5e840d184ce 0xe4c20c856108b6 0x7c1d985230a3a 0x34601f805501a2) (w 0xe22069c03110c5 0x11ec5c9822d0d2e 0x33c0758ae700ae 0x218c18e86cf0a2a))) (q (q (w 0x14741c980d101be 0x99c01f80550a46 0x25b434b8b2481bf 0x17dc24880b708a6) (w 0x14f44ab831d17a2 0x37c1d9886308f6 0xe4c28a803f0832 0x34402a85230a3a)) (q (w 0xbbc477874080ab 0x21c428f885881a3 0x13f425a84b710b6 0x1a6c1f28b5f1672) (w 0x154432887310da 0x21aa06fc8f30cfe 0x20bc40f83e50fe2 0x154439886504e6)))) (q (q (q (w 0x8ac0b4809c81d7 0xd4c062802f0626 0x2c343db80eb0ae6 0x12d4259885b10e2) (w 0x1f0c275849709fa 0x1a6c4188b5f1672 0x2194439849504e6 0x15422586a707ca)) (q (w 0xee4479867f0a5e 0x154439402f90da 0x2ce40608864813b 0x21b433f869b07ca) (w 0xbc1c9410b813a 0x1f92017c86301be 0x424011822b0ab2 0x3ac15580c500da))) (q (q (w 0x216c43088710286 0x13f427784f9096a 0x9941f28b390952 0x19fc34d8b5f11e6) (w 0x21940178395013a 0x42a011c86310da 0x8e431802311e6 0x21c2017c9fd0139)) (q (w 0x57c13288611262 0x14d41f383db0952 0x8c30d802f0a72 0x1a6c35488310ffa) (w 0x1b6479867f013a 0x2192062c0cd110d 0x39a036c86300da 0x37e13988310ffa)))))))) (q (q (q (q (q (q (q (w 0x20a448386b701a1 0x34627784f904e6 0x2184429872b028d 0x994068887110b6) (w 0x186c06f83e70a62 0x9cc41887fd024a 0x8c036809d09fa 0x283442c40d191e6)) (q (w 0x9cc41887fd01a2 0x346432806d013a 0x231c132808d1159 0x34445f88770382) (w 0x23cc011861b00da 0x214c09889fa8047 0x1b6430806b01b6 0x218425a88710556))) (q (q (w 0xaac4b9887081a3 0x344036c06d04f6 0x23cc04e826510c2 0x21b2068c8650046) (w 0xf940ca8861158a 0x4a413280c10a66 0x1a6c35488310ffa 0x19fc01180d1013a)) (q (w 0x2194431802f11e6 0xbe12f81a08047 0x33c11089e50586 0x99443080d70746) (w 0xba011c0230b26 0x1564110819104b2 0x2761338022805f 0x21bc076845b1811)))) (q (q (q (w 0x12d443888730952 0x1fa427c81fa8183 0x4cc5fa828504fa 0x12ac4fd84fd002a) (w 0x3461f284710966 0x30406882c513f5 0x1a1c5cb40c190da 0xca068c86f0446)) (q (w 0x344431403383c2 0x17ec5fa40c18182 0x21ba068c4f907b6 0xb82060c0c10206) (w 0x30443240db8ba2 0x218a060c86f054e 0x17a206fc86b0b2e 0x106423e8b0f175a))) (q (q (w 0x11f45d68ae681cf 0x2192075c4a90832 0x3ae43780eb096a 0x21c2081c689056d) (w 0x30613180c101d6 0x167c10583e5065d 0x306060886881d7 0x6e2084c1b30cf1)) (q (w 0x304131810b8902 0x1c9c2af40c190de 0x12a40b680e710c2 0x7dc3e341158182) (w 0x1a1c1df82d10dda 0x216408dc7270556 0x21842548865096e 0x30643480c1022a))))) (q (q (q (q (w 0x12a4073877d161d 0x4964c18864822b 0x306060811510d2 0x19bc568818f1075) (w 0x1c616870b019e 0x2aca08ac2d50e36 0x45638d811508b6 0x240a060c0c110dd)) (q (w 0x7d20a3c3db126e 0xa5a0a5c50d0a26 0x162c1a9800b1832 0x27941238259018e) (w 0x596115815f8ab2 0x59e55d81d50a91 0x5b6060810b10dd 0x5b20bdc81d10c9))) (q (q (w 0x1052060c0c1008e 0xa942f6416d927e 0x60611680970ad6 0x5e20c8c16903b5) (w 0x1ec09e417980ae 0x1ee112869502d2 0x5fe09984fd02fd 0x1fdc2fe838f12c5)) (q (w 0xa1413e80d10cae 0x19d44f88535042e 0x4cc27e8015058a 0x40a00ac6850d42) (w 0x13bc10840d18e4e 0x44c18a87fb09f2 0x34606888608227 0x22fc1f2817f0189)))) (q (q (q (w 0x1c06088cb119a 0x27ea062c86f08fa 0x1c4358015802a 0x304062886308c6) (w 0x120443440c590de 0x344439886f018a 0x27f415440c590de 0xf94435887101a3)) (q (w 0x218c003846302ff 0x31443780c110da 0x21cc437848110d2 0x14ec0898434818b) (w 0x1c9c1ea411387ca 0x20c089826310c2 0x1a842f888650d0a 0x44e367800710d6))) (q (q (w 0xf7c15f8aff0405 0x27540a68045061a 0x1fe41008ae51236 0xf9429d8b690fea) (w 0xf5421586a10be2 0x5443087270556 0x219404181130856 0x1c435846308fa)) (q (w 0x21ac1f280d08227 0x1c089817e81a3 0x21a4436886308c6 0x30406288730902) (w 0x1c3c08140c590de 0x3344e5411390de 0x15da0a6c1eb10c2 0x193c32a862f0066)))))) (q (q (q (q (q (w 0x175448580670336 0x4d407a8293050e 0x241c4c4881f10c2 0x1fd43fd81eb127e) (w 0x44c438853b0fee 0x1c43585970182 0x1a1443683e510de 0x118c2258537029a)) (q (w 0x21a443180c510de 0x2182019c86f0902 0xcc08a806784c6 0x2ca019c86f018a) (w 0x2ce07386bd0a5a 0xcc062c1b910dd 0x98c5b1886081cf 0x1c405a80b28227))) (q (q (w 0x44c2978ae7019a 0x19e5a180668167 0x21ca059c0b30d16 0x21c434480d100ce) (w 0x21b405989bd0226 0x21bc00380c101ce 0x2fa019c8630066 0x52a033c15102ce)) (q (w 0x28a2059c51309e2 0x21bc3cb80e70066 0x2fe3cb886e8067 0xcc068c3b710c1) (w 0x26f400a40e790de 0x21cc434866710ca 0x1444003886b10c6 0x39c019886f0182)))) (q (q (q (w 0x2fc019886f16ee 0x162c308828a802b 0x156411589e50632 0xcf428289b08067) (w 0x2b1c04b8552817f 0x1fac18c82d1041a 0x3064f2823f0ab2 0x91a01ec7750079)) (q (w 0x39e4f28239032e 0x18140c5857100f9 0x1ee4449407d9532 0x200c1b387f68227) (w 0x276209ac3e50a66 0x243a0a5c3370b3e 0xf9c0a5414d8b3e 0x4ee09d80498092))) (q (q (w 0xf3401483290819 0x78c044806502c2 0x12f432684a08053 0x4cc08940658272) (w 0xa1c25a84650d0a 0x187c0c0408986f6 0x546116832502d2 0x1a0c14784bd1215)) (q (w 0x21b40a7886282c3 0x219c439800710d6 0x59e434886f002a 0x11220bfc1a310cd) (w 0x137c2f7859301b6 0x31ac24684eb0d5a 0x1a1c5a18c2d06e2 0x36e0bf86c10e1e))))) (q (q (q (q (w 0x62e00a826d10cd 0x83c020808710a9 0xf2c5b48c410402 0x17bc1eb84a902ae) (w 0x22340768aa701fe 0x1b0438784eb09ee 0x165c43083c707ca 0xf9406d818b066e)) (q (w 0x540bf886f10ce 0x1122043c86d02ce 0x148429384df078a 0x464430885b09b6) (w 0x540438139025a 0x21640b386c110de 0x3c2043c86910c6 0x219a06dc13509d6))) (q (q (w 0x7842bc40ed802a 0x1e1c0cd8989103e 0x174c3fa87fb09e6 0x4d432a86bb0baa) (w 0x5841ab836f0a76 0x21c4341828f097a 0x9bc35283370b2e 0x36a07fc3e508d6)) (q (w 0x1a0c14784bd05aa 0x4e4435887110c2 0x11ac00380ff0252 0x3b4437816710da) (w 0x21a44318859010e 0xdec1af80ae810f 0x36e076808710de 0x18207fc4f50721)))) (q (q (q (w 0xf8c50080110386 0x6b4079859507d6 0x1a0c23280a712f2 0x21b405784bd051e) (w 0x3b4043886f06be 0x1da43d6401181b6 0x149c113821b0c2a 0x3c409b885b061e)) (q (w 0x21cc430871b05aa 0x4b4436826f01fe 0x36c00881290272 0x2164437800701da) (w 0x121c0dc401190d2 0x40a043c86f00c3 0x1b8c43040af8e32 0x40a06dc01110de))) (q (q (w 0x21bc43880470e4a 0x3fe137886e81e7 0xcd414981e90f0d 0x262442087610af6) (w 0x25fc32a86b90d76 0x130414c80f90fa6 0x165c0308865014e 0x21bc07f86a5066e)) (q (w 0x186341801510ce 0x184053c9230371 0x3cc023852f10de 0x216443680db0022) (w 0x1860f588608023 0x21c40a78b8b10e5 0x4407f886910c6 0x2e44430801510ce))))))) (q (q (q (q (q (q (w 0x219c1bd886510de 0x138c08d40db802a 0x36c45b88e9119a 0x21bc433837b0022) (w 0xa415a40db802a 0x152a014c0b500c6 0xc841c484990ce2 0x202031c4890d16)) (q (w 0x174440d86250bde 0x1c3c22483030aba 0xf9423588730d82 0x138c19b8597029e) (w 0x3ce16e88628103 0x44433826f0102 0x21c400a886910de 0x6e2040c0db04c6))) (q (q (w 0x46446840db891a 0x20400a886706f6 0x1b44438408190da 0x5404088710232) (w 0x640ed408190de 0x6605a8169065a 0x14602b80510015 0xe143da834b0c05)) (q (w 0xc8404a805100c6 0x18e2448223000e 0x30c088804d0051 0x20436780110282) (w 0xb4c0a180f08053 0x256430885b009b 0x275a078c86f10e6 0x12a40208053010a)))) (q (q (q (w 0x5a4196801903b6 0x6ec0618111016a 0x13ac07880810d9e 0x216c00380df08c6) (w 0x13dc137833709ea 0xf94437801110ce 0x54434842705ae 0x21ca00cc86f0372)) (q (w 0x21ac0a7804180c2 0x4cc1e34061800e 0xf1c014808481bf 0x4d425480df10b6) (w 0x21ac03082ed050e 0x21bc003846305ae 0x20443384270d06 0x31400c801510d2))) (q (q (w 0x1b3c008886f00c6 0x25200cc0150102 0x6a014c4eb09ee 0x10940058101059a) (w 0x2a6430183930a02 0xc2c29380c90242 0x50c16d80c3009a 0x218438d868b01ca)) (q (w 0x1c435814f10e6 0x214c09880488037 0x2184003886b023a 0x12400d885a8093) (w 0x21cc430871b0052 0x5fc003886b029e 0x21a4433801110c6 0x98c4378019002a))))) (q (q (q (q (w 0x25144e440198032 0x21b400c886f06be 0x6200dc0870033 0x21ca00cc01b008e) (w 0x53c20888030052 0x218c432826f096a 0x21bc00a886910ce 0x6e00c80810022)) (q (w 0x56c42085d504ed 0xa1c0ae859512fe 0x19542f54049896a 0x9dc36c80f50baa) (w 0x1f7c3f18907101a 0x150c18a8597050e 0x200c276868307ca 0x104455084b50822))) (q (q (w 0x64431846b10ca 0x219c43480810036 0x60200dc0ff002a 0xcc4192816906ee) (w 0x32406184550016 0xd040b6404d80b2 0xaa44d8884907c6 0x2fc62b80a50152)) (q (w 0x1adc2f8809f09ea 0x16625a84650822 0x64432826f0082 0x2041af801510ce) (w 0x92c049404190de 0x2a43fb87f51312 0xa44098533014a 0x1c6c08e885307d6)))) (q (q (q (w 0x119420886830022 0x16443986a5096a 0x54433801910ca 0x21bc13785990102) (w 0xd7c434804110c2 0x6443240298036 0x12400685e28033 0x21142dc81cd0ef6)) (q (w 0x25fc3ef87f71082 0xa1c341815d03ae 0x9bc25a84650822 0x219c014801910de) (w 0x36040801510d2 0x1b3c42d817909b9 0x6c040800d0142 0x3427b8088801b))) (q (q (w 0x5443488670032 0x21b401482630052 0x21843998066801b 0x6e4378011001a) (w 0x6e00d80470019 0xbdc10286230059 0x1dfc3e28af90572 0x1de409f8597039a)) (q (w 0x24040bb83e9183e 0x1ef440d82f51212 0x13fc16c87ab1072 0x119c0e38271017e) (w 0x1a0c0748597066e 0x1a9420882870a5e 0x14bc05385f10d6e 0x6c076801904de)))))) (q (q (q (q (q (w 0x21bc0088081001a 0x3405788728023 0x34023801110de 0x13e40a3400d90da) (w 0x661728bbe8023 0x6e1c985010889 0x34437872310e1 0x21843988b8e8053)) (q (w 0x21bc00681b30a5e 0x28d2016c35f002a 0xbcc2f7822f1022 0x23e459385d110a6) (w 0x1fd44278909028a 0x1f7c3798a0b120e 0x21bc00681b308a2 0x1adc00a886709ea))) (q (q (w 0x6cc5c786a50052 0x21bc297835f001a 0x3fc00a8867066e 0x32014c02d10e6) (w 0xa2016c86f01a2 0x345bb802d04c6 0x3cc437402990de 0x32020c8650052)) (q (w 0x22ba024c02901a6 0x1d9c020804904c6 0x106006861b10de 0x21a424381090019) (w 0x104434804710de 0x1cbc081404190ca 0x34437802910d2 0xa60148869008e)))) (q (q (q (w 0x93c4a983130319 0xbd41988085107e 0x21a425a809b02de 0x218414388630d0a) (w 0x3430d80290ece 0x219c020837b10de 0xa4431878d002a 0x343b1886f001a)) (q (w 0x1d9c430826310de 0xa6437800d0c36 0x11ac020c0d310c9 0xa400688690866) (w 0x118c33c801510ce 0x21bc00681b30052 0x21a2006c02d04c6 0x594019401588ee))) (q (q (w 0x4740b987368053 0x24641b6885310b2 0x219c01189fb15ce 0x1a9c430806b1042) (w 0x1bcc434886d0cfe 0x20c43fe88271236 0x21cc1af80d71252 0x9944f2800d002a)) (q (w 0x262011c00d10d6 0x33442d891902a6 0x219c13285f11236 0x207c011814f033a) (w 0x209c418882f0ffa 0x21cc49483e50d36 0xd7c06b886d10d2 0x32011c00d002a))))) (q (q (q (q (w 0x99c011402d813a 0x1dbc3e64023801a 0xce19b800d0cfe 0x8c02a86a70079) (w 0xf6435800d06be 0x1322024c2650019 0x3c18d4059895a 0x1354165400f86d6)) (q (w 0x2ec19b80f7001e 0x1f0c3fe8059007a 0x209c41889070de6 0xf9401081851052) (w 0x35c436886910ce 0x8c08f8055084e 0xd7c006867f002a 0x263908008801f))) (q (q (w 0x21ac1af86f50051 0x21cc004811e8047 0x3c435800d0046 0x9d2004c00d003e) (w 0x1e0c57a885b1202 0x3bc0668a1f0d6e 0x15443985f1003e 0x241c436800f10ce)) (q (w 0x1aa4413891b1052 0x35c33f80090d3a 0x772011c00d06be 0x21b41af80d70cfe) (w 0xa6011800d0012 0x3c43087210065 0x19fc34e86a9104e 0x24045835f01ae)))) (q (q (q (w 0xa44398023001a 0x1e0a011c00d04ca 0x262448d8189021e 0x1b6442188390ee2) (w 0x12a41988859051e 0x1c45d581bd016a 0x106433f86950166 0x3402a88730d6e)) (q (w 0x2b9c066885b01de 0x118c00f80cf020e 0x15cc1af80d710da 0x219c0d8800f0012) (w 0x2ac006802308de 0x11bc0d8886715ce 0x99c006802308c6 0x8e40174009801a))) (q (q (w 0x89417e400f93ca 0x219c00788608047 0x34132800910d6 0x39c06c8570801f) (w 0x279403582c304c2 0x112c43082210472 0x3c1af800910d6 0x172007c00d04ca)) (q (w 0x158c0a9885903be 0xf54184885b0556 0x246c3fe806b019a 0x24a443488271062) (w 0x21c4077872b002a 0x21cc007869d0b36 0x884006886700aa 0x1b2014c00910c2))))))))) (q (q (q (q (q (q (q (w 0xb2447380a301aa 0x216c0a9808f09fa 0x21cc4d78859019a 0x20a4483886100aa) (w 0x20c43fe88271236 0x1a742cd867f0d52 0x190a017c00d001e 0x174417c83930c32)) (q (w 0x1e4423c81070952 0xa3c43281b512e6 0x1cd442c81950612 0x241c01788690096) (w 0x15cc33f86a91052 0x21cc007869d0b36 0x24110800d00aa 0x218403580cf0d9e))) (q (q (w 0x31c03d800a805f 0x33c01784630362 0x2443082210052 0x34132800d10ce) (w 0x158c305805a8053 0x8c14480190c7e 0x8840ac82250bb6 0x2df200cc0090e56)) (q (w 0x12a4126819f0142 0x5f429a865300a6 0xaac2b184fd02aa 0x27ec063800b04f6) (w 0x97406783d50612 0x1a4400c806b019a 0x1d5448d87fd0832 0x20cc4138831005a)))) (q (q (q (w 0x1cac00a892910d2 0xd7c33f887101de 0x154439800f0b36 0x2184110800d10ce) (w 0x118c03d40158012 0x26141e086a910ca 0x15ac2e88791107e 0x8940b4813d003a)) (q (w 0xa3406780c70016 0x19fc4308221002a 0x3c34e859b0012 0x34433805510e6) (w 0x5600682650052 0x21a4009873504b9 0x2d1c03585d90a12 0x614413846f0012))) (q (q (w 0x3c2cd867f002a 0xca009c861001a 0x4c439871f00d6 0x614413846f0012) (w 0x3c2cd867f002a 0x341328861001a 0x2b0c629814c8013 0x99c004400f9312)) (q (w 0x23740db4009801a 0x4e4f2823f0292 0xfc00981630b61 0x34013801e8027) (w 0x2406940158012 0x4bc429401990da 0x2d5409888590116 0x6409282910d96))))) (q (q (q (q (w 0x2184066885b09fa 0x21b403b867f0092 0x1adc367800910c6 0x21a4006805510e6) (w 0x25c4f64015802a 0xa1c43082210542 0x219c0048863002a 0x234430401590da)) (q (w 0x21c4004800d0092 0x1ac1834015802a 0x7606688668033 0x15c23f801702a1) (w 0x7c00a861b15ce 0x24431800d10ce 0x15411f815e802f 0x8a440d4023801a))) (q (q (w 0x8042e8817511e2 0x5a404b856b034a 0x21ac118822d064a 0x5c43484fd0046) (w 0x7442d8ae700ae 0x15443980150c36 0x24431800d10ce 0x15c05a8190802b)) (q (w 0x214c2c0885b09ba 0xdec0104017825e 0xe2401d80508043 0x8b419085a9043a) (w 0x218c434874d090a 0x3400a844b0012 0x21ac0f288388047 0x6413d807d0db2)))) (q (q (q (w 0x13d435b812910b2 0x21cc0b784110352 0xc401f8865024a 0x8c23686cf0cfe) (w 0x884004886300ee 0x3400a8021003e 0x6400080408033 0x6600a800d0012)) (q (w 0x218c11880130181 0x64006801f0012 0x214c026885a8027 0x12f407d8a9f0b06) (w 0x1ff437986cf10b2 0x24431822d1062 0x19fc3548021104e 0x21b4011846d0d3e))) (q (q (w 0x5400680130032 0x7c3678016804f 0x84190822d0116 0x6443680230cfe) (w 0x34009800110ca 0x60048863002a 0x442c828f004d 0x99c00680150042)) (q (w 0x260378001801a 0x8f407e822d03e1 0x2b9a006c00100e6 0x223c18440138172) (w 0x4035872b0e52 0x7c0098c7a802b 0xc433800110e2 0x5c4573400390e2)))))) (q (q (q (q (q (w 0xef2009c0010842 0x109c0a7894505ae 0x5e000800710d6 0x1cb200cc00310dd) (w 0x5c57440218002 0x8f4579860d10da 0x21c436888690006 0x21ca001c0010032)) (q (w 0x21c400c8003020a 0xe6c03440038002 0x44478c7b030e 0x8e20b85688033) (w 0x9e000824100e9 0x218c22981830019 0x1b5a006c001057a 0x196c54f83c30c96))) (q (q (w 0x14640158a6309aa 0x9ec22987cd066e 0x1cc15e886b0746 0x241c37989890e5a) (w 0xc33d8829104e 0x34237835f0d3e 0xa6000800910ce 0xa40c2872d0745)) (q (w 0x24433800d06be 0x2600080030cf6 0x3600080cb10cd 0x15842c189df0015) (w 0x38441888730ffa 0x167442c86a9097a 0x11b400f886b03fe 0x1cb411e88690c1a)))) (q (q (q (w 0x3434f8269008e 0x4001867b0012 0x60c01a81a48013 0x21ba015c00b0053) (w 0xb65c880098012 0x202407e80270055 0x6ec000823d0c1a 0x24400540278012)) (q (w 0xae00082e70186 0x2dba017c02d10c5 0x12f40ba800f09d6 0x2164130871b1736) (w 0x7fc03580e310e6 0x2184352814f07ca 0x8f4001826f10da 0x68c00380270106))) (q (q (w 0x40178009005a 0x50402f8078801f 0x216c17881cb0036 0x2b2c47c87890a82) (w 0x213c2e8855b0aca 0x1f7c50584a90c82 0x114401c83d907c2 0x95410f827b146a)) (q (w 0x16ac05b844302b2 0x17bc2fe885310b2 0x262c008813b00ca 0x2ddc43986b709ea) (w 0x167c404861b0b7a 0x11ac021833706ae 0x11c4348427017a 0x21ac3528003047a))))) (q (q (q (q (w 0x9c0068009000e 0x64c0a540038002 0xac42d84f7053a 0x21b400b83e510e6) (w 0x21ac235859f0006 0x10c0068869017a 0x11c3538007084e 0x24013823d0c1a)) (q (w 0x34400740038002 0x21a40018009001a 0x8a001c027008e 0x4f440481cf00fe) (w 0x952003c00101fa 0x440440098002 0x3e000823c801b 0xfea008c0010735))) (q (q (w 0x420740178002 0x8e00084228037 0x1172013c0010121 0x4283402d8002) (w 0xc60008104805f 0x38a019c0010159 0x415140358002 0xee00080fc8073)) (q (w 0x10a01ec00100d1 0x403940418002 0x12600082bc8087 0x5aa025c001024d) (w 0xc06d40018002 0x1460858868809b 0xfe437803f10e5 0x21b2029c00310c9)))) (q (q (q (w 0x5c0be81f1044a 0x10c01d800f10e2 0xbb400f886e80ab 0x118c0e289fa803f) (w 0x2ddc4df805110e6 0xbc11284c1003e 0x84067886d10d6 0x14602a80530092)) (q (w 0xdc43480dd007d 0x12405080030d4e 0x45c439403790ce 0xa4436802f16ee) (w 0x21bc0dc81bb08c6 0x1444338411006e 0x124050803b00a6 0x2a028c0550082))) (q (q (w 0x124007802d0066 0x10c02588608067 0x21c2028c0510097 0xec0f8817d002e) (w 0x7c0dd8043001e 0x75c1f28970802f 0x1a04434817b10c6 0x6e43cb8463002e)) (q (w 0x9ec0018053003e 0x14402480a10086 0xce06780330082 0xce019810b003d) (w 0xec00381d90491 0xd741bb40078086 0x9411a8181071a 0xb7c3df803d027a))))))) (q (q (q (q (q (w 0x10401b4007800e 0x9643780530066 0x8439d80070099 0xbb4028861b0092) (w 0x6e400b86cf0066 0x7c40be80290a52 0x3c021803b0376 0x4ac4394007804a)) (q (w 0x1240508867005e 0x118c00b80530066 0x2f5c01d80290372 0x940dd800d000e) (w 0x6c57340078096 0x11c0034017801e 0x26fc2388996804b 0x712014c46310d2))) (q (q (w 0x21cc4358869096a 0x7c029802116ee 0xa43ca887110da 0x27ec029801f0f2e) (w 0x26f44344029804a 0x21ca017c7970006 0x21aa018c01f0062 0x1c010886301d6)) (q (w 0x7c01487970082 0xbc018886909fa 0x1142e14031803e 0x1fe4485893f13aa) (w 0x17d42f982370fee 0xf945b48a130a76 0x21ac4348863096a 0xc44388681005e)))) (q (q (q (w 0x20c10580530082 0x2843cb8021000e 0x7c014861b002e 0x5e003804713f6) (w 0x284004827b0225 0x119434084b51642 0x13dc432837b0822 0x3c001800d10d2)) (q (w 0x11c00b88670082 0x9ec0044029800e 0x5c43340098142 0x21ac0f3886e802f) (w 0x1b2a017c0070042 0x13d406e84b50012 0xdec35b800f001a 0x261bd868108ca))) (q (q (w 0x14008802d0559 0x1a002c02b05ce 0x5c02980091452 0xa442d40098082) (w 0x3c00288728023 0x7c17680070042 0x2400b8053009e 0x43443840058022)) (q (w 0x21a400a859d0013 0x21ac42d886d10de 0x14003802110c2 0x22008c02500a6) (w 0x21bc43480130b32 0x84430886b10b6 0x440298005000e 0x260038867008e))))) (q (q (q (q (w 0xfa008c02f00a5 0x33400440158006 0x260088867002a 0x1d9c002c00510c1) (w 0x30ac43840118012 0x4c27e89bd025a 0x216435085f10f2e 0x9bc433885b10d2)) (q (w 0x9c00880010006 0x14c004800500d6 0x600e8007008e 0x1c433811510e5) (w 0x60008009000a 0x2164092812d0161 0xe4137885b10d2 0x1ac01383870046))) (q (q (w 0x440298433001a 0x14004801910e2 0x11c00180010896 0x4940914011800e) (w 0x64001886510d2 0x6c05080010896 0x9c00880c30016 0x24007800500d6)) (q (w 0x2c3998af08017 0x63c0f780350022 0x1c010800f04c2 0x24002806b004e) (w 0xc00686ae8017 0x202c000844b0012 0x11c00580050012 0xe)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h64 h75 h76 h91 h114 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2614022 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,Z2051,Z2837⟩,⟨⟨Z401,Z3959,Z401,Z401⟩,Z1507,Z2255,(R u57 Z2952 57)⟩,⟨Z719,Z1642,Z2395,Z3237⟩,⟨Z969,Z1866,Z2627,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1219,(R u121 Z2106 121),Z2869⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,Z1537,(R u101 Z2313 101),(R u57 Z3010 57)⟩,⟨(R u75 Z763 75),(R u114 Z1752 114),Z2424,Z3300⟩,⟨(R Z1037 u92 92),(R u37 Z1912 37),Z2664,Z3598⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,(R u121 Z1271 121),Z2165,Z2908⟩,⟨⟨(R Z511 u76 76),Z4105,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1557,Z2348,(R u121 Z3132 121)⟩,⟨Z805,Z1785,Z2470,Z3318⟩,⟨(R u21 Z1081 21),(R u37 Z1970 37),(R u114 Z2686 114),Z3654⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z3925 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2217 u123 123),(R u57 Z2929 57)⟩,⟨⟨Z660,Z4150,Z660,Z660⟩,Z1595,Z2373,Z3186⟩,⟨Z921,Z1819,(R u114 Z2580 114),Z3410⟩,⟨(R u21 Z1130 21),Z2022,Z2793,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1197,Z2056,Z2841⟩,⟨⟨Z405,Z3971,Z405,Z405⟩,Z1515,Z2263,(R u121 (R u114 Z2974 114) 121)⟩,⟨Z723,(R Z1654 u92 92),Z2401,(R Z3260 u123 123)⟩,⟨(R u91 Z979 91),Z1870,(R Z2641 u123 123),Z3519⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,Z1223,Z2122,(R Z2884 u64 64)⟩,⟨⟨Z479,Z4048,Z479,Z479⟩,Z1541,Z2329,(R Z3073 u64 64)⟩,⟨Z777,Z1756,Z2429,Z3304⟩,⟨(R Z1041 u92 92),(R u101 Z1934 101),(R u114 Z2674 114),Z3613⟩⟩,⟨⟨⟨Z160,Z3882,Z160,Z160⟩,Z1294,Z2169,(R u57 Z2914 57)⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4113,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1573,Z2358,(R u121 Z3144 121)⟩,⟨Z812,Z1797,Z2480,Z3322⟩,⟨(R u21 Z1085 21),(R u101 Z1986 101),Z2690,Z3665⟩⟩,⟨⟨⟨Z288,(R (R Z3931 u12 12) u76 76),Z288,Z288⟩,(R u28 Z1412 28),Z2226,(R u121 Z2934 121)⟩,⟨⟨Z671,Z4163,Z671,Z671⟩,Z1599,Z2379,Z3205⟩,⟨(R u114 Z925 114),Z1842,(R u114 Z2589 114),Z3443⟩,⟨(R u21 Z1142 21),Z2030,(R u114 Z2798 114),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3810,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1203,(R u57 Z2067 57),Z2851⟩,⟨⟨(R Z429 u11 11),Z4022,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1520,(R Z2273 u76 76),(R u121 Z2978 121)⟩,⟨Z740,(R Z1658 u92 92),Z2412,Z3292⟩,⟨Z989,(R u101 Z1895 101),(R Z2646 u123 123),Z3528⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1230,Z2140,Z2894⟩,⟨⟨Z495,Z4069,Z495,Z495⟩,Z1545,Z2335,(R (R Z3102 u92 92) u123 123)⟩,⟨Z786,Z1765,Z2437,Z3308⟩,⟨(R u85 Z1060 85),(R u101 Z1939 101),Z2678,Z3619⟩⟩,⟨⟨⟨Z177,Z3886,Z177,Z177⟩,(R Z1335 u92 92),(R Z2192 u11 11),(R u57 Z2921 57)⟩,⟨⟨(R (R u75 Z560 75) u76 76),Z4122,(R (R u75 Z560 75) u76 76),(R (R u75 Z560 75) u76 76)⟩,(R u91 Z1584 91),Z2365,Z3176⟩,⟨Z819,Z1801,Z2486,Z3333⟩,⟨(R u85 Z1106 85),(R u101 Z1996 101),Z2753,Z3689⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z3938 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1478 85),Z2234,(R u121 Z2942 121)⟩,⟨⟨Z694,Z4167,Z694,Z694⟩,(R u28 Z1611 28),Z2386,Z3209⟩,⟨(R u114 Z929 114),Z1848,(R u114 Z2593 114),Z3458⟩,⟨(R u85 Z1157 85),Z2043,Z2811,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1215,(R u121 Z2093 121),(R Z2858 u117 117)⟩,⟨⟨(R u65 Z441 65),Z4035,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1530,Z2299,(R u121 Z2982 121)⟩,⟨(R u75 Z751 75),(R (R Z1735 u33 33) u50 50),Z2417,Z3296⟩,⟨Z1016,(R u37 Z1907 37),Z2654,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1242 57),Z2152,Z2901⟩,⟨⟨Z505,Z4076,Z505,Z505⟩,Z1550,Z2343,(R u57 Z3111 57)⟩,⟨Z793,Z1774,(R Z2460 u64 64),Z3313⟩,⟨Z1076,Z1958,Z2682,Z3644⟩⟩,⟨⟨⟨Z186,(R (R Z3918 u12 12) u76 76),Z186,Z186⟩,Z1339,Z2201,(R u57 Z2925 57)⟩,⟨⟨(R Z643 u5 5),Z4132,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1588,Z2369,(R Z3181 u64 64)⟩,⟨Z883,(R Z1814 u97 97),(R u121 (R u114 Z2516 114) 121),Z3352⟩,⟨(R u85 Z1111 85),Z2011,(R (R Z2778 u50 50) u53 53),Z3713⟩⟩,⟨⟨⟨Z335,Z3951,Z335,Z335⟩,Z1496,Z2250,Z2946⟩,⟨Z708,Z1634,Z2390,(R Z3233 u64 64)⟩,⟨(R (R Z957 u17 17) u27 27),Z1854,Z2616,Z3475⟩,⟨(R u85 Z1168 85),Z2047,Z2815,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3769,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1189,Z2052,Z2838⟩,⟨⟨Z402,Z3960,Z402,Z402⟩,Z1510,Z2257,(R u57 Z2953 57)⟩,⟨Z720,Z1646,Z2398,Z3246⟩,⟨(R u91 Z970 91),Z1867,Z2630,Z3508⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1220,(R u121 Z2109 121),Z2875⟩,⟨⟨Z466,Z4043,Z466,Z466⟩,Z1538,(R u101 Z2317 101),(R u57 Z3011 57)⟩,⟨(R u75 Z767 75),Z1753,Z2425,Z3301⟩,⟨Z1038,(R u37 Z1913 37),Z2665,Z3599⟩⟩,⟨⟨⟨Z147,Z3879,Z147,Z147⟩,(R u121 (R u91 Z1274 91) 121),Z2166,Z2909⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4107,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1562,Z2353,(R u121 Z3137 121)⟩,⟨Z806,(R Z1788 u33 33),Z2471,Z3319⟩,⟨(R u21 Z1082 21),(R u37 Z1972 37),(R u114 Z2687 114),Z3658⟩⟩,⟨⟨⟨Z284,(R (R Z3928 u12 12) u76 76),Z284,Z284⟩,(R u28 Z1405 28),Z2223,(R u121 Z2931 121)⟩,⟨⟨(R Z665 u69 69),Z4151,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u91 Z1596 91),Z2374,Z3193⟩,⟨(R u114 Z922 114),Z1822,(R u114 Z2583 114),Z3415⟩,⟨(R u21 Z1131 21),Z2025,Z2794,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3787,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1200,Z2057,Z2842⟩,⟨⟨Z406,Z3979,Z406,Z406⟩,Z1516,Z2266,(R u121 Z2975 121)⟩,⟨Z724,(R Z1655 u92 92),Z2402,(R Z3262 u123 123)⟩,⟨(R u91 Z980 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2642 u123 123),Z3521⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,Z1225,Z2135,(R Z2885 u64 64)⟩,⟨⟨(R Z480 u12 12),Z4049,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1542,Z2330,(R Z3099 u123 123)⟩,⟨Z780,(R u114 Z1757 114),Z2430,Z3305⟩,⟨(R u21 Z1044 21),(R u101 Z1935 101),(R u114 Z2675 114),Z3614⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3883,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u28 Z1300 28),Z2170,(R u57 Z2915 57)⟩,⟨⟨(R u75 Z556 75),Z4117,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u91 Z1580 91),Z2359,(R u121 Z3150 121)⟩,⟨Z813,Z1798,Z2482,Z3327⟩,⟨Z1102,(R u101 Z1987 101),Z2691,Z3666⟩⟩,⟨⟨⟨Z290,(R (R Z3933 u12 12) u76 76),Z290,Z290⟩,(R u21 Z1449 21),Z2228,(R u121 Z2939 121)⟩,⟨⟨Z674,Z4164,Z674,Z674⟩,Z1603,Z2382,Z3206⟩,⟨Z926,Z1843,(R u114 Z2590 114),Z3447⟩,⟨(R u21 Z1144 21),Z2031,Z2799,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1205,(R u57 Z2070 57),Z2852⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4027,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1521,(R Z2274 u76 76),(R u121 Z2979 121)⟩,⟨(R Z747 u11 11),Z1712,Z2413,Z3293⟩,⟨(R u28 Z997 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2647,Z3545⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1231,Z2141,Z2895⟩,⟨⟨Z502,Z4070,Z502,Z502⟩,Z1546,Z2340,(R (R Z3103 u92 92) u123 123)⟩,⟨Z787,Z1770,(R Z2456 u64 64),Z3309⟩,⟨(R u85 Z1062 85),(R u101 Z1940 101),Z2679,Z3620⟩⟩,⟨⟨⟨Z179,(R (R Z3895 u12 12) u76 76),Z179,Z179⟩,(R Z1336 u92 92),(R Z2193 u11 11),(R u57 Z2922 57)⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,(R u91 Z1585 91),Z2366,Z3178⟩,⟨Z823,Z1808,Z2487,Z3337⟩,⟨(R u85 Z1107 85),(R u101 Z1997 101),Z2767,Z3707⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z3939 u12 12) u76 76),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1481 85),Z2235,(R u121 Z2943 121)⟩,⟨Z697,(R u28 Z1612 28),Z2387,Z3210⟩,⟨(R Z930 u81 81),Z1849,Z2594,Z3460⟩,⟨(R u85 Z1158 85),Z2044,Z2812,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1216,(R u121 Z2096 121),Z2859⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4038,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1532,(R u101 Z2304 101),(R u57 Z3000 57)⟩,⟨(R u75 Z757 75),(R (R Z1737 u33 33) u50 50),Z2418,Z3297⟩,⟨Z1022,(R u37 Z1908 37),Z2655,Z3566⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3874,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u57 Z1245 57),Z2156,Z2905⟩,⟨⟨(R Z506 u76 76),Z4077,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1551,Z2344,(R u57 Z3112 57)⟩,⟨Z797,Z1775,(R Z2461 u64 64),Z3314⟩,⟨(R u21 Z1077 21),(R u37 Z1960 37),Z2683,Z3645⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z3919 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1340 u92 92),(R u75 Z2203 75),(R u57 Z2926 57)⟩,⟨⟨Z647,Z4138,Z647,Z647⟩,Z1589,Z2370,(R Z3182 u64 64)⟩,⟨(R (R Z906 u17 17) u50 50),(R Z1815 u97 97),(R u114 Z2574 114),Z3380⟩,⟨(R u85 Z1112 85),Z2016,(R u114 Z2790 114),Z3715⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3954,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1500,Z2251,(R u57 Z2947 57)⟩,⟨Z710,Z1635,Z2391,(R Z3234 u64 64)⟩,⟨(R (R Z962 u17 17) u27 27),Z1859,Z2618,Z3491⟩,⟨(R u85 Z1170 85),Z2048,Z2823,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1191,Z2054,Z2839⟩,⟨⟨Z403,Z3966,Z403,Z403⟩,Z1511,Z2260,(R u57 Z2956 57)⟩,⟨Z721,Z1647,Z2399,(R Z3258 u123 123)⟩,⟨(R u91 Z971 91),Z1868,Z2636,Z3515⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1221,(R Z2112 u97 97),(R Z2880 u64 64)⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,Z1539,(R u101 Z2320 101),(R u57 Z3013 57)⟩,⟨(R u75 Z769 75),(R u114 Z1754 114),Z2427,Z3302⟩,⟨(R Z1039 u92 92),(R u101 Z1932 101),Z2666,Z3603⟩⟩,⟨⟨⟨Z151,Z3880,Z151,Z151⟩,(R u121 (R u91 Z1277 91) 121),Z2167,Z2910⟩,⟨⟨(R u75 Z551 75),Z4110,(R u75 Z551 75),(R u75 Z551 75)⟩,Z1563,Z2354,(R u121 Z3138 121)⟩,⟨Z807,(R Z1791 u33 33),Z2474,Z3320⟩,⟨(R u21 Z1083 21),(R u37 Z1974 37),(R u114 Z2688 114),Z3661⟩⟩,⟨⟨⟨Z285,(R (R Z3929 u12 12) u76 76),Z285,Z285⟩,(R u28 Z1407 28),Z2224,(R u121 Z2932 121)⟩,⟨⟨(R Z666 u69 69),Z4152,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u91 Z1597 91),Z2375,Z3199⟩,⟨Z923,Z1839,(R u114 Z2586 114),Z3418⟩,⟨(R u21 Z1132 21),Z2028,(R u114 Z2796 114),Z3722⟩⟩⟩,⟨⟨⟨⟨Z35,Z3789,Z35,Z35⟩,Z1201,Z2058,Z2849⟩,⟨⟨(R u1 Z411 1),Z3980,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1518,(R Z2271 u76 76),(R u121 Z2976 121)⟩,⟨Z727,Z1656,Z2409,(R Z3263 u123 123)⟩,⟨(R u91 Z982 91),(R u101 Z1889 101),(R Z2644 u123 123),Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1226,Z2138,Z2888⟩,⟨⟨Z491,Z4067,Z491,Z491⟩,Z1543,Z2332,(R (R Z3100 u92 92) u123 123)⟩,⟨Z781,(R u114 Z1758 114),Z2432,Z3306⟩,⟨(R u21 Z1050 21),(R u101 Z1936 101),(R u114 Z2676 114),Z3615⟩⟩,⟨⟨⟨Z173,Z3884,Z173,Z173⟩,Z1313,Z2175,(R u57 Z2917 57)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4120,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1582,Z2361,(R Z3155 u117 117)⟩,⟨Z817,Z1799,Z2484,Z3328⟩,⟨(R u85 Z1103 85),(R u101 Z1988 101),Z2692,Z3668⟩⟩,⟨⟨⟨Z291,(R (R Z3936 u12 12) u76 76),Z291,Z291⟩,(R u21 Z1456 21),Z2229,(R u121 Z2940 121)⟩,⟨⟨Z678,Z4165,Z678,Z678⟩,Z1606,Z2383,Z3207⟩,⟨(R u114 Z927 114),Z1844,(R u114 Z2591 114),Z3449⟩,⟨(R u21 Z1145 21),Z2035,(R Z2803 u117 117),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1213,(R u57 Z2074 57),(R Z2855 u117 117)⟩,⟨⟨(R u65 Z437 65),Z4030,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1527,(R Z2275 u76 76),(R u121 (R u114 Z2980 114) 121)⟩,⟨Z748,Z1723,Z2414,Z3294⟩,⟨(R u28 Z1009 28),Z1905,Z2652,Z3546⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3866,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1232,Z2143,Z2899⟩,⟨⟨Z503,Z4072,Z503,Z503⟩,Z1548,Z2341,Z3105⟩,⟨Z791,Z1771,(R Z2458 u64 64),Z3310⟩,⟨(R u85 Z1066 85),(R u101 Z1941 101),Z2680,Z3632⟩⟩,⟨⟨⟨Z180,Z3897,Z180,Z180⟩,(R Z1337 u92 92),(R Z2194 u11 11),(R u57 Z2923 57)⟩,⟨⟨Z630,Z4129,Z630,Z630⟩,(R u91 Z1586 91),Z2367,(R Z3179 u64 64)⟩,⟨(R Z825 u76 76),Z1811,Z2488,Z3339⟩,⟨(R u85 Z1108 85),(R u101 Z1998 101),Z2768,Z3708⟩⟩,⟨⟨⟨Z333,Z3946,Z333,Z333⟩,(R u85 Z1482 85),Z2237,(R u121 Z2944 121)⟩,⟨Z698,(R u28 Z1618 28),Z2388,Z3211⟩,⟨Z936,Z1851,Z2600,Z3467⟩,⟨(R u85 Z1159 85),Z2045,Z2813,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3828,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1217,(R u121 Z2100 121),Z2862⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4039,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1533,(R u101 Z2310 101),(R u57 Z3001 57)⟩,⟨(R u75 Z761 75),Z1749,Z2420,Z3298⟩,⟨Z1027,(R u37 Z1910 37),Z2656,Z3569⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3875,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u121 (R u91 Z1265 91) 121),Z2161,Z2906⟩,⟨⟨(R Z507 u76 76),Z4078,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1552,Z2345,(R u57 Z3117 57)⟩,⟨(R Z798 u12 12),Z1782,Z2465,Z3316⟩,⟨(R u21 Z1078 21),(R u37 Z1961 37),(R u114 Z2684 114),Z3652⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3922 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u91 (R u75 Z1381 75) 91),(R u75 Z2205 75),(R u57 Z2927 57)⟩,⟨⟨Z648,Z4139,Z648,Z648⟩,(R u91 Z1591 91),Z2371,Z3183⟩,⟨(R (R Z908 u17 17) u50 50),(R Z1817 u97 97),(R u114 Z2577 114),Z3390⟩,⟨Z1128,Z2019,(R u114 Z2791 114),Z3716⟩⟩,⟨⟨⟨Z376,Z3957,Z376,Z376⟩,Z1501,Z2252,(R u57 Z2949 57)⟩,⟨Z715,Z1640,Z2392,(R Z3235 u64 64)⟩,⟨(R u91 Z967 91),Z1862,Z2619,Z3496⟩,⟨(R u85 Z1171 85),Z2049,Z2824,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1195,Z2055,Z2840⟩,⟨⟨Z404,Z3970,Z404,Z404⟩,Z1513,Z2261,(R u121 Z2973 121)⟩,⟨Z722,(R Z1653 u92 92),Z2400,(R Z3259 u123 123)⟩,⟨Z972,Z1869,Z2639,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1222,Z2117,(R Z2881 u64 64)⟩,⟨⟨Z478,Z4047,Z478,Z478⟩,Z1540,Z2325,Z3052⟩,⟨Z774,(R u114 Z1755 114),Z2428,Z3303⟩,⟨(R Z1040 u92 92),(R u101 Z1933 101),Z2667,Z3604⟩⟩,⟨⟨⟨Z157,Z3881,Z157,Z157⟩,Z1288,Z2168,Z2911⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4112,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,Z1569,Z2356,(R u121 Z3143 121)⟩,⟨Z811,Z1796,Z2477,Z3321⟩,⟨(R u21 Z1084 21),(R u101 Z1985 101),(R u114 Z2689 114),Z3663⟩⟩,⟨⟨⟨Z287,(R (R Z3930 u12 12) u76 76),Z287,Z287⟩,(R u28 Z1409 28),Z2225,(R u121 Z2933 121)⟩,⟨⟨(R Z670 u69 69),Z4153,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u91 Z1598 91),Z2377,Z3204⟩,⟨(R u114 Z924 114),Z1840,(R u114 Z2588 114),Z3441⟩,⟨(R u21 Z1133 21),Z2029,(R u114 Z2797 114),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3791,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1202,Z2060,Z2850⟩,⟨⟨(R u1 Z414 1),Z4017,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1519,(R Z2272 u76 76),(R u121 (R u114 Z2977 114) 121)⟩,⟨Z734,(R Z1657 u92 92),Z2411,Z3291⟩,⟨(R Z985 u81 81),(R u101 Z1891 101),(R Z2645 u123 123),Z3525⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1227,Z2139,Z2889⟩,⟨⟨Z492,Z4068,Z492,Z492⟩,Z1544,Z2333,(R (R Z3101 u92 92) u123 123)⟩,⟨Z785,(R Z1760 u97 97),Z2435,Z3307⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1937 101),(R u114 Z2677 114),Z3618⟩⟩,⟨⟨⟨Z174,Z3885,Z174,Z174⟩,Z1331,Z2191,(R u57 Z2919 57)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4121,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1583,Z2362,Z3158⟩,⟨Z818,Z1800,Z2485,Z3331⟩,⟨(R u85 Z1104 85),(R u101 Z1995 101),Z2693,Z3670⟩⟩,⟨⟨⟨Z292,(R (R Z3937 u12 12) u76 76),Z292,Z292⟩,(R u85 Z1475 85),Z2231,(R u121 Z2941 121)⟩,⟨⟨Z683,Z4166,Z683,Z683⟩,Z1609,Z2385,Z3208⟩,⟨(R u114 Z928 114),Z1846,(R u114 Z2592 114),Z3454⟩,⟨(R u85 Z1156 85),Z2042,Z2806,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1214,(R u57 Z2076 57),(R Z2856 u117 117)⟩,⟨⟨(R u65 Z440 65),Z4033,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1529,(R u37 Z2278 37),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R Z749 u11 11),Z1727,Z2416,Z3295⟩,⟨Z1012,(R u37 Z1906 37),Z2653,Z3551⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1235,Z2147,Z2900⟩,⟨⟨Z504,Z4075,Z504,Z504⟩,Z1549,Z2342,(R u57 Z3106 57)⟩,⟨Z792,Z1773,(R Z2459 u64 64),Z3311⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1957,Z2681,Z3635⟩⟩,⟨⟨⟨Z183,Z3911,Z183,Z183⟩,(R Z1338 u92 92),(R Z2195 u11 11),(R u57 Z2924 57)⟩,⟨⟨(R Z639 u5 5),Z4130,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1587,Z2368,(R Z3180 u64 64)⟩,⟨(R Z826 u76 76),(R Z1813 u97 97),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3341⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),(R (R Z2776 u50 50) u53 53),Z3710⟩⟩,⟨⟨⟨Z334,Z3949,Z334,Z334⟩,(R u85 Z1488 85),Z2240,(R (R u121 Z2945 121) u123 123)⟩,⟨Z700,(R Z1630 u64 64),Z2389,(R Z3232 u64 64)⟩,⟨Z955,Z1853,Z2615,Z3471⟩,⟨(R u85 Z1166 85),Z2046,Z2814,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1218,(R u121 Z2102 121),Z2865⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4040,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1536,(R u101 Z2311 101),(R u57 Z3002 57)⟩,⟨(R u75 Z762 75),(R u114 Z1750 114),Z2421,Z3299⟩,⟨(R Z1036 u92 92),(R u37 Z1911 37),Z2657,Z3570⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1268 121),Z2164,Z2907⟩,⟨⟨(R Z508 u76 76),Z4103,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1553,Z2346,(R u57 Z3118 57)⟩,⟨(R Z799 u12 12),Z1784,Z2468,Z3317⟩,⟨(R u21 Z1080 21),(R u37 Z1969 37),(R u114 Z2685 114),Z3653⟩⟩,⟨⟨⟨Z247,(R (R Z3923 u12 12) u76 76),Z247,Z247⟩,(R u91 (R u75 Z1384 75) 91),(R u75 Z2214 75),(R u57 Z2928 57)⟩,⟨⟨Z651,Z4140,Z651,Z651⟩,(R u91 Z1592 91),Z2372,(R Z3184 u64 64)⟩,⟨Z920,Z1818,(R u114 Z2579 114),Z3399⟩,⟨Z1129,Z2020,(R u114 Z2792 114),Z3718⟩⟩,⟨⟨⟨Z400,Z3958,Z400,Z400⟩,Z1504,Z2254,(R u57 Z2950 57)⟩,⟨Z718,Z1641,Z2394,(R Z3236 u64 64)⟩,⟨Z968,Z1865,Z2620,Z3501⟩,⟨Z1180,Z2050,(R Z2829 u53 53),Z3763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
