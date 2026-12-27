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
private def s2507254 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15435874339) (lf 286725) (lf 286725)) (lf 93091568025196665124454420) (lf 136904298930389) (lf 9445872513900345131196)) (node (node (lf 3422724115) (lf 15435874371) (lf 3422724115) (lf 3422724115)) (lf 69823350956063) (lf 69825364451359) (lf 3522847)) (node (node (lf 10625612834976808796176) (lf 139654889193596) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1646665) (lf 1117024664419893416) (lf 3342685)) (node (lf 1053944579064430754) (lf 62128917192721) (lf 111830139851395718072385586) (lf 116557896908816))) (node (node (node (lf 13221666949) (lf 11274838056) (lf 13221666949) (lf 13221666949)) (lf 8120705065) (lf 9224371956933029675162) (lf 1148555359906676926)) (node (node (lf 99516339626117) (lf 13422649416) (lf 99516339626117) (lf 99516339626117)) (lf 106115691421873) (lf 12986944728738332016672) (lf 3391797)) (node (lf 1368227) (lf 1794255) (lf 139104396091565) (lf 3178861)) (node (lf 1433647) (lf 8855378520966094717072) (lf 8389566549) (lf 13087506460))) (node (node (node (lf 110510650499205) (lf 109963242962996) (lf 110510650499205) (lf 110510650499205)) (lf 35738221977645) (lf 105180088500219139439820828) (lf 141304224555201)) (node (node (lf 50029859676187) (lf 876630) (lf 50029859676187) (lf 50029859676187)) (lf 565315) (lf 1941669) (lf 3522881)) (node (lf 1368103) (lf 14027432077) (lf 140203907735759) (lf 3252619)) (node (lf 1450033) (lf 102762974726248130400632852) (lf 8523800679) (lf 12885426206))) (node (node (node (lf 95118293049477) (lf 123158187999296) (lf 95118293049477) (lf 95118293049477)) (lf 106115557138605) (lf 139103053717661) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 136354877866086) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 13490495621) (lf 1892521) (lf 3342667)) (node (lf 11879653541) (lf 14027448463) (lf 16175194321) (lf 3539325)) (node (lf 97318390276241) (lf 12618104422856315822162) (lf 17114816731) (lf 12080021539)))) (node (node (node (node (lf 1335429) (lf 1335403) (lf 1335429) (lf 1335429)) (lf 1098981675319574692) (lf 15101272265) (lf 9445872510601273245884)) (node (node (lf 29139004465157) (lf 16107044931) (lf 29139004465157) (lf 29139004465157)) (lf 140200686117051) (lf 69825364353055) (lf 3227943)) (node (lf 106113677893777) (lf 12101460469257547055112) (lf 1007723) (lf 3408225)) (node (lf 4094009381) (lf 114912858284177) (lf 2007219) (lf 15771762704))) (node (node (node (lf 4764803079) (lf 11274993704) (lf 4764803079) (lf 4764803079)) (lf 8254890043) (lf 53332555816989) (lf 141304359002305)) (node (node (lf 1319061) (lf 138551887888456) (lf 1319061) (lf 1319061)) (lf 141300197744817) (lf 141302345490649) (lf 3522869)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 9298240007368015970476) (lf 3244399)) (node (lf 7449468967) (lf 1728595) (lf 2040053) (lf 123155772080156))) (node (node (node (lf 13490069641) (lf 126455917625396) (lf 13490069641) (lf 13490069641)) (lf 68723839311901) (lf 123709890977949) (lf 141303419248833)) (node (node (lf 14631256219) (lf 16912449622) (lf 14631256219) (lf 14631256219)) (lf 1614019) (lf 1892455) (lf 3342661)) (node (lf 10847144907794593103878) (lf 1695823) (lf 140203773255855) (lf 3449251)) (node (lf 62125695672361) (lf 121510599237843) (lf 1693419988264583256) (lf 14227767326))) (node (node (node (lf 25840603766799) (lf 131954281152576) (lf 25840603766799) (lf 25840603766799)) (lf 139101174472877) (lf 9298167940976811278492) (lf 3244301)) (node (node (lf 10551960982613844549658) (lf 16108052592) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 1630279) (lf 16711999689) (lf 3391829)) (node (lf 876591) (lf 14966972559) (lf 974965) (lf 3441023)) (node (lf 132504104607913) (lf 1777753) (lf 2072701) (lf 548899)))) (node (node (node (node (lf 4630585349) (lf 16643981347) (lf 4630585349) (lf 4630585349)) (lf 1098981675319459988) (lf 1794139) (lf 14093884496544902398014)) (node (node (lf 10182836931262867980292) (lf 16912449603) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 17114325179) (lf 123160269373646) (lf 3162411)) (node (lf 15101075617) (lf 7969930299079227113608) (lf 2056427) (lf 3514795)) (node (lf 11879686309) (lf 114912724066449) (lf 1859795) (lf 139647641436176))) (node (node (node (lf 22541129293831) (lf 15771959336) (lf 22541129293831) (lf 22541129293831)) (lf 16845873339) (lf 68725987057749) (lf 141304358904033)) (node (node (lf 1777825) (lf 126458065109076) (lf 1777825) (lf 1777825)) (lf 141300197728417) (lf 8302034753247350751392) (lf 3309885)) (node (lf 95119098552453) (lf 6241755205) (lf 62129856897071) (lf 3408241)) (node (lf 12819243183) (lf 6107619411) (lf 16980549845) (lf 131951865233436))) (node (node (node (lf 1155085) (lf 136351522422836) (lf 1155085) (lf 1155085)) (lf 68723570745373) (lf 123709890928845) (lf 9482761497348356702400)) (node (node (lf 51129505521685) (lf 15772418144) (lf 51129505521685) (lf 51129505521685)) (lf 1613893) (lf 13208400242012120989734) (lf 3408201)) (node (lf 1035923583082487970) (lf 6375989319) (lf 62129856716849) (lf 3187075)) (node (lf 62125695639569) (lf 8117540287063797563540) (lf 8523849851) (lf 876574))) (node (node (node (lf 26940249612297) (lf 13422362691) (lf 26940249612297) (lf 26940249612297)) (lf 139100905971869) (lf 69825498701915) (lf 3178773)) (node (node (lf 35736342749213) (lf 16913358972) (lf 35736342749213) (lf 35736342749213)) (lf 56629748359175) (lf 1974473) (lf 3359063)) (node (lf 1417379) (lf 62127843434569) (lf 1007735) (lf 85771570872336)) (node (lf 8855234388183685070992) (lf 53332287348809) (lf 14020088513050675347516) (lf 13422362659)))) (node (node (node (node (lf 11074084997) (lf 17046683683) (lf 11074084997) (lf 11074084997)) (lf 12752142502) (lf 14967087323) (lf 1153061709118554334)) (node (node (lf 14295474325) (lf 116561655005256) (lf 14295474325) (lf 14295474325)) (lf 35738356260897) (lf 12986944728738600517712) (lf 3326251)) (node (lf 319523) (lf 1679555) (lf 62129722466349) (lf 3408231)) (node (lf 12684992677) (lf 123709085524113) (lf 2007157) (lf 92369446043676))) (node (node (node (lf 40134925950981) (lf 139649252048936) (lf 40134925950981) (lf 40134925950981)) (lf 35738222026805) (lf 68725987057693) (lf 141304224751841)) (node (node (lf 118757994430600) (lf 138552693194836) (lf 118757994430600) (lf 118757994430600)) (lf 1153027620231151776) (lf 13060772241828601151522) (lf 3408193)) (node (lf 12148121765) (lf 7315496973) (lf 69826438291503) (lf 3506545)) (node (lf 11745419407) (lf 1744981) (lf 16443416757) (lf 286750))) (node (node (node (lf 86321394720901) (lf 13087801408) (lf 86321394720901) (lf 86321394720901)) (lf 139101174472891) (lf 123709890863261) (lf 3252619)) (node (node (lf 85837127663781805736230924) (lf 139653010145376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11953868503918561476612) (lf 1071983720075411622) (lf 3162443)) (node (lf 3288670245) (lf 7449731087) (lf 1657386792661942320) (lf 3416479)) (node (lf 97318524493969) (lf 9003002018649834291348) (lf 8523833403) (lf 16912449566))) (node (node (node (lf 6493974569610265067656) (lf 704579) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9298010295745849426076) (lf 69825498701903) (lf 3522845)) (node (node (lf 53330676293663) (lf 138554572243056) (lf 53330676293663) (lf 53330676293663)) (lf 98531217785703672605851654) (lf 1646761) (lf 3490135)) (node (lf 1532079) (lf 62128917192781) (lf 1007699) (lf 98965710602256)) (node (lf 12550840499) (lf 66526963769429) (lf 14020088509751603462204) (lf 704547))))) (node (node (node (node (node (lf 155655) (lf 15436374118) (lf 155655) (lf 155655)) (lf 103915996995733) (lf 15101272277) (lf 9445872513900345000124)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 69823216705567) (lf 69825364418639) (lf 3244321)) (node (lf 10805813393) (lf 44535120453701) (lf 893035) (lf 3211615)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 2056437) (lf 9664380944))) (node (node (node (lf 13221798021) (lf 13087604776) (lf 13221798021) (lf 13221798021)) (lf 171531867521064) (lf 1810525) (lf 141304359002361)) (node (node (lf 117108525670533) (lf 15772221512) (lf 117108525670533) (lf 117108525670533)) (lf 106115691421857) (lf 12986944727638820388896) (lf 3424565)) (node (lf 1466531) (lf 1925327) (lf 16980484301) (lf 3309933)) (node (lf 3288719399) (lf 8855446076609906966672) (lf 8389566517) (lf 109961632350236))) (node (node (node (lf 11342520453) (lf 116560312827956) (lf 11342520453) (lf 11342520453)) (lf 35738221977629) (lf 105181121517887267174711324) (lf 141303956250849)) (node (node (lf 10404369013426366930962) (lf 1925206) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 581699) (lf 1613989) (lf 3547567)) (node (lf 56628003282983) (lf 14832738501) (lf 140203907735727) (lf 3375481)) (node (lf 62125695688745) (lf 102762974708232082422267924) (lf 8523800663) (lf 548894))) (node (node (node (lf 112710479093893) (lf 126456722931776) (lf 112710479093893) (lf 112710479093893)) (lf 106115557138589) (lf 139103053652125) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 138553901154406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 14295867589) (lf 16712081639) (lf 3359055)) (node (lf 11342749833) (lf 14966972615) (lf 17248952529) (lf 3359103)) (node (lf 106114751766673) (lf 12618104419557713788998) (lf 17114816699) (lf 12080930868)))) (node (node (node (node (lf 1597573) (lf 1925283) (lf 1597573) (lf 1597573)) (lf 1098981675319574676) (lf 16711950553) (lf 2089087)) (node (node (lf 46731190509573) (lf 16107724912) (lf 46731190509573) (lf 46731190509573)) (lf 12953575599) (lf 105785658228184424664121374) (lf 3260711)) (node (lf 123708011454621) (lf 12101460473106039095304) (lf 1941739) (lf 3440993)) (node (lf 7315234853) (lf 132506252353743) (lf 2056419) (lf 131951059927056))) (node (node (node (lf 2617368583) (lf 123156577386536) (lf 2617368583) (lf 2617368583)) (lf 12819341499) (lf 68725718605909) (lf 141304358969585)) (node (node (lf 1220745) (lf 139651399532616) (lf 1220745) (lf 1220745)) (lf 141300197744801) (lf 141302345474265) (lf 3211577)) (node (lf 29139809902597) (lf 5436448837) (lf 1957999) (lf 3285391)) (node (lf 7449600047) (lf 5839167571) (lf 16712114389) (lf 126454307012636))) (node (node (node (lf 110512261177481) (lf 12080472116) (lf 110512261177481) (lf 110512261177481)) (lf 33538661785629) (lf 139103053766869) (lf 9482770506747171700960)) (node (node (lf 1286173) (lf 17046683734) (lf 1286173) (lf 1286173)) (lf 1630403) (lf 13208400242012121219142) (lf 3211591)) (node (lf 11745435815) (lf 6376005711) (lf 8855513644349823500462) (lf 3473785)) (node (lf 35737416605713) (lf 121510330785941) (lf 17249018073) (lf 704542))) (node (node (node (lf 43432789811215) (lf 136352327729216) (lf 43432789811215) (lf 43432789811215)) (lf 139101174472861) (lf 9298154428528259072156) (lf 3326223)) (node (node (lf 10551960982613844549646) (lf 16643981419) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 47834058006599) (lf 16711999657) (lf 3424597)) (node (lf 876603) (lf 16040714383) (lf 1007733) (lf 3473791)) (node (lf 132503030800529) (lf 53332287348821) (lf 68727329366077) (lf 1597475)))) (node (node (node (node (lf 1409392645) (lf 16644333688) (lf 1409392645) (lf 1409392645)) (lf 1564851) (lf 6376104027) (lf 14093884496544365527102)) (node (node (lf 10182981046450943836164) (lf 16913031292) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 17114325167) (lf 139652943790286) (lf 3195179)) (node (lf 123708011454609) (lf 876623) (lf 1941613) (lf 3539297)) (node (lf 12685025453) (lf 132506252353741) (lf 1859763) (lf 10469228572))) (node (node (node (lf 40133315338247) (lf 131952670539816) (lf 40133315338247) (lf 40133315338247)) (lf 16845889723) (lf 53332555767837) (lf 141304358904001)) (node (node (lf 1777801) (lf 15772319828) (lf 1777801) (lf 1777801)) (lf 141300197630113) (lf 9445746397716005191840) (lf 3326269)) (node (lf 99517145063557) (lf 7315497029) (lf 69826572574799) (lf 3441009)) (node (lf 11879702671) (lf 5839151123) (lf 16980549813) (lf 136349911810076))) (node (node (node (lf 24740957921293) (lf 138550545711156) (lf 24740957921293) (lf 24740957921293)) (lf 95507501207548606221221916) (lf 139103322218709) (lf 3162371)) (node (node (lf 51131384602653) (lf 131956428636256) (lf 51131384602653) (lf 51131384602653)) (lf 46734412161093) (lf 16040911015) (lf 3424585)) (node (lf 1384489) (lf 7449731143) (lf 1657386792662171728) (lf 3219847)) (node (lf 62126769446929) (lf 9003002018649834406036) (lf 8389615707) (lf 1925150))) (node (node (node (lf 82209907429028706310520840) (lf 13423370312) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 139100905906333) (lf 53332690001999) (lf 3227925)) (node (node (lf 53328528793629) (lf 17046683755) (lf 53328528793629) (lf 53328528793629)) (lf 56630687948871) (lf 1974441) (lf 3408215)) (node (lf 1532077) (lf 62128917192783) (lf 974931) (lf 9663922192)) (node (lf 1466419) (lf 66526963769431) (lf 14020088513050675216444) (lf 13423108168)))) (node (node (node (node (lf 13221568645) (lf 17046986878) (lf 13221568645) (lf 13221568645)) (lf 4362510377) (lf 14832853203) (lf 1153061709118554302)) (node (node (lf 12147925125) (lf 13422477384) (lf 12147925125) (lf 12147925125)) (lf 4362592305) (lf 106389051217826615441096736) (lf 3178801)) (node (lf 417827) (lf 1794253) (lf 13429734148749316948012) (lf 3424615)) (node (lf 12684992653) (lf 132505178546321) (lf 8389599349) (lf 98966515908636))) (node (node (node (lf 40134926016521) (lf 105565196386356) (lf 40134926016521) (lf 40134926016521)) (lf 33539064504349) (lf 68725718556749) (lf 141304224751809)) (node (node (lf 1269787) (lf 139652204838996) (lf 1269787) (lf 1269787)) (lf 1153027620231053472) (lf 1892579) (lf 3440961)) (node (lf 11611185285) (lf 14027432133) (lf 110620845065368920025317422) (lf 3539313)) (node (lf 16040452263) (lf 51132995510293) (lf 8523817079) (lf 1335326))) (node (node (node (lf 95117487743109) (lf 109964048269376) (lf 95117487743109) (lf 95117487743109)) (lf 103916399665309) (lf 139103322218653) (lf 3326211)) (node (node (lf 88521223397525) (lf 15435915366) (lf 88521223397525) (lf 88521223397525)) (lf 112713432342661) (lf 1974503) (lf 3195211)) (node (lf 2751766537) (lf 100949364644900102929432590) (lf 1657386792527724592) (lf 3441021)) (node (lf 106114751783057) (lf 52232641470535) (lf 17114833147) (lf 17046683678))) (node (node (node (lf 7674566190327676371080) (lf 1597526) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1564735) (lf 69825498701855) (lf 3359007)) (node (node (lf 53328528777233) (lf 139654083887216) (lf 53328528777233) (lf 53328528777233)) (lf 127007486189767) (lf 16712081609) (lf 3539287)) (node (lf 1925295) (lf 62128917192777) (lf 1007667) (lf 105562780467216)) (node (lf 1532083) (lf 66526426865737) (lf 141304224522429) (lf 1335382))))) (node (node (node (node (node (lf 286739) (lf 876579) (lf 286739) (lf 286739)) (lf 103915996881045) (lf 14564368585) (lf 9445872513899808129212)) (node (node (lf 46731190509587) (lf 1597547) (lf 46731190509587) (lf 46731190509587)) (lf 69823216607263) (lf 52232641437727) (lf 3326241)) (node (lf 12953329821) (lf 40136939708425) (lf 909419) (lf 3318163)) (node (lf 4094042157) (lf 123709085573321) (lf 2007267) (lf 123154966773776))) (node (node (node (lf 7231862348606289805445) (lf 109962437656616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228358203) (lf 53332555817045) (lf 141304359002353)) (node (node (lf 117110136348821) (lf 131954818023496) (lf 117110136348821) (lf 117110136348821)) (lf 141300197744829) (lf 123710025212121) (lf 3473717)) (node (lf 1859747) (lf 1794243) (lf 16980484269) (lf 3342701)) (node (lf 7449485359) (lf 8855446076609906933904) (lf 7852433461) (lf 116558702215196))) (node (node (node (lf 13490004101) (lf 12080300084) (lf 13490004101) (lf 13490004101)) (lf 68723839311925) (lf 123709890978005) (lf 141303956250817)) (node (node (lf 120409073885339) (lf 16107044950) (lf 120409073885339) (lf 120409073885339)) (lf 680003) (lf 15906414757) (lf 3178821)) (node (lf 56627600613383) (lf 15906611405) (lf 132507191861423) (lf 3408249)) (node (lf 62126769446959) (lf 102762974726246480931749908) (lf 7986798679) (lf 1597470))) (node (node (node (lf 918828892453732493) (lf 12885778496) (lf 918828892453732493) (lf 918828892453732493)) (lf 139101174472885) (lf 9298167940976811344076) (lf 3547567)) (node (node (lf 34636831121435) (lf 139653412798566) (lf 34636831121435) (lf 34636831121435)) (lf 13758931077) (lf 16175128777) (lf 3211601)) (node (lf 792726454291169416) (lf 16040714439) (lf 17248952497) (lf 3383707)) (node (lf 132504104607917) (lf 12618104422856315822150) (lf 16846119099) (lf 12885426211)))) (node (node (node (node (lf 13020446852) (lf 16107044899) (lf 13020446852) (lf 13020446852)) (lf 1098977826827436180) (lf 16711885001) (lf 14093884496544902529118)) (node (node (lf 46732801187861) (lf 16643981379) (lf 46732801187861) (lf 46732801187861)) (lf 17114341567) (lf 140202833862875) (lf 3326247)) (node (lf 12953329809) (lf 12101460473106039078920) (lf 1958123) (lf 3473761)) (node (lf 4094009357) (lf 123709085573265) (lf 2056403) (lf 136349106503696))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 12685107379) (lf 68725718605853) (lf 141304358969569)) (node (node (lf 1777813) (lf 14227783764) (lf 1777813) (lf 1777813)) (lf 106115557105825) (lf 141302345474257) (lf 3178813)) (node (lf 10773132750418740527108) (lf 6241787981) (lf 69826572574823) (lf 3342703)) (node (lf 7449468943) (lf 6107603027) (lf 16712114357) (lf 10469859356))) (node (node (node (lf 13490266249) (lf 15772057652) (lf 13490266249) (lf 13490266249)) (lf 68723570810925) (lf 121510733455517) (lf 9482770506746634698944)) (node (node (lf 51129237069845) (lf 126458870415456) (lf 51129237069845) (lf 51129237069845)) (lf 1728707) (lf 13208400242012121219110) (lf 3260743)) (node (lf 15503532199) (lf 7449747535) (lf 1974385) (lf 3506553)) (node (lf 35737416572945) (lf 121510330671253) (lf 140754200461528) (lf 15033171998))) (node (node (node (lf 9961593105864873598982) (lf 138551351017536) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 103915996946589) (lf 1826911) (lf 3375377)) (node (node (lf 1318945) (lf 16644923512) (lf 1318945) (lf 1318945)) (lf 56630687899719) (lf 15503794345) (lf 3473749)) (node (lf 10994736881380318609442) (lf 1712209) (lf 958563) (lf 3506559)) (node (lf 132504104607889) (lf 48934106603593) (lf 68726792364093) (lf 1335363)))) (node (node (node (node (lf 4630683653) (lf 16912449571) (lf 4630683653) (lf 4630683653)) (lf 1466535) (lf 8255168603) (lf 14093884494345342271550)) (node (node (lf 10537312389) (lf 17046683715) (lf 10537312389) (lf 10537312389)) (lf 1144019871287689390) (lf 1843297) (lf 3244331)) (node (lf 1335331) (lf 12175328519692063703106) (lf 68727060930637) (lf 3228003)) (node (lf 11879686285) (lf 123709085556881) (lf 1728691) (lf 10469269532))) (node (node (node (lf 40134925950983) (lf 136350717116456) (lf 40134925950983) (lf 40134925950983)) (lf 9224227824150620029082) (lf 68725987057741) (lf 141304358772929)) (node (node (lf 14563942549) (lf 131955623329876) (lf 14563942549) (lf 14563942549)) (lf 869299194305052832) (lf 9445746397715736690848) (lf 3350935)) (node (lf 12148088997) (lf 5167947789) (lf 69826572574767) (lf 3457393)) (node (lf 16040468655) (lf 14698586323) (lf 2007253) (lf 138548935098396))) (node (node (node (lf 42333143965709) (lf 139650057355316) (lf 42333143965709) (lf 42333143965709)) (lf 106115557187765) (lf 123709890928797) (lf 3187075)) (node (node (lf 33537050976269) (lf 136354475212896) (lf 33537050976269) (lf 33537050976269)) (lf 46734143692805) (lf 15503777959) (lf 3457353)) (node (lf 26940786663433) (lf 5302181903) (lf 1657386792662171696) (lf 3375485)) (node (lf 91880723694654925561987088) (lf 9002984002601856041108) (lf 8389615675) (lf 16107044894))) (node (node (node (lf 82209907429036952849072136) (lf 14227767363) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7084401006900703232156) (lf 69825498701911) (lf 3293461)) (node (node (lf 35736342749201) (lf 17047576702) (lf 35736342749201) (lf 35736342749201)) (lf 56630151012359) (lf 2040009) (lf 3424599)) (node (lf 1925293) (lf 53331750395977) (lf 974899) (lf 10939924496)) (node (lf 11289668610479358230546) (lf 66526426882121) (lf 14020088513050138345532) (lf 14227767331)))) (node (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 8120705077) (lf 16846135515) (lf 1153061709118423230)) (node (node (lf 14295408773) (lf 123158724870216) (lf 14295408773) (lf 14295408773)) (lf 4362592289) (lf 12986944728738600517664) (lf 3277107)) (node (lf 811043) (lf 1925325) (lf 13429788191944845393964) (lf 3457383)) (node (lf 15906349229) (lf 132506252353681) (lf 8121131093) (lf 105563585773596))) (node (node (node (lf 9731907717) (lf 12080144436) (lf 9731907717) (lf 9731907717)) (lf 68723570860085) (lf 68725718556701) (lf 141304224686305)) (node (node (lf 17044376608787) (lf 15033172054) (lf 17044376608787) (lf 17044376608787)) (lf 1153027620096835744) (lf 1941731) (lf 3473729)) (node (lf 12148056197) (lf 14832771277) (lf 110621361574202983892762670) (lf 3359091)) (node (lf 16040583343) (lf 102762974726248130400632900) (lf 8121147495) (lf 11274616862))) (node (node (node (lf 112709673787525) (lf 116561118134336) (lf 112709673787525) (lf 112709673787525)) (lf 139100906021045) (lf 139103053717709) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 15772467302) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 14295834821) (lf 2040039) (lf 3244363)) (node (lf 10920688686960707141640) (lf 14966989007) (lf 16175194349) (lf 3473789)) (node (lf 132504104607919) (lf 103367511432038939215151174) (lf 16980599003) (lf 11274616867))) (node (node (node (lf 7674638256168252850312) (lf 15033172035) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35738356244511) (lf 69825364451415) (lf 3440927)) (node (node (lf 53330676293661) (lf 138555109113976) (lf 53330676293661) (lf 53330676293661)) (lf 113263121064130) (lf 16174882985) (lf 3391835)) (node (lf 1532067) (lf 53331750363153) (lf 811091) (lf 13087408144)) (node (lf 1482805) (lf 66526963769417) (lf 139104127525053) (lf 15033172003))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925155) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 846776247694688404) (lf 16711885013) (lf 9335178535360133824700)) (node (node (lf 46732801122323) (lf 1925315) (lf 46732801122323) (lf 46732801122323)) (lf 12953575611) (lf 69825364418591) (lf 3326245)) (node (lf 15100813469) (lf 12101460473106039095364) (lf 876643) (lf 3375457)) (node (lf 7315267629) (lf 132505178595529) (lf 2007251) (lf 126453501706256))) (node (node (node (lf 2617319431) (lf 116559507521576) (lf 2617319431) (lf 2617319431)) (lf 4094124083) (lf 68725987057755) (lf 141304359002337)) (node (node (lf 117110136283269) (lf 136352864600136) (lf 117110136283269) (lf 117110136283269)) (lf 106115691323553) (lf 123710025212113) (lf 3506485)) (node (lf 1351717) (lf 1925339) (lf 15906480301) (lf 3211631)) (node (lf 4228243495) (lf 8855446076609772716176) (lf 16980582645) (lf 10469687324))) (node (node (node (lf 11342585993) (lf 123157382692916) (lf 11342585993) (lf 11342585993)) (lf 68723839311917) (lf 139103322218715) (lf 141303956119745)) (node (node (lf 12483526811) (lf 16643981398) (lf 12483526811) (lf 12483526811)) (lf 811075) (lf 1099008066618687652) (lf 3227973)) (node (lf 10846892702916925472774) (lf 15906480269) (lf 140203773452463) (lf 3424633)) (node (lf 62125695688721) (lf 102762974726248130400518164) (lf 2039929) (lf 13422362654))) (node (node (node (lf 17043571204103) (lf 15772155968) (lf 17043571204103) (lf 17043571204103)) (lf 106115557073053) (lf 8265136760400524181660) (lf 3383707)) (node (node (lf 34636831121423) (lf 16107044971) (lf 34636831121423) (lf 34636831121423)) (lf 14295801989) (lf 16175128745) (lf 3375445)) (node (lf 385069) (lf 16040845519) (lf 9445818464107209818288) (lf 3408255)) (node (lf 106114751733905) (lf 12618104422856248672326) (lf 9372081034554964132026) (lf 12886237248)))) (node (node (node (node (lf 1089541) (lf 16107462768) (lf 1089541) (lf 1089541)) (lf 9002857884217955877012) (lf 1117015867454554312) (lf 14093884496544902529086)) (node (node (lf 46732801122309) (lf 16644595832) (lf 46732801122309) (lf 46732801122309)) (lf 140200686117039) (lf 140202833862863) (lf 3522857)) (node (lf 15100813457) (lf 14027399367) (lf 1925347) (lf 3490145)) (node (lf 7315365933) (lf 123709085556937) (lf 2056371) (lf 138548129792016))) (node (node (node (lf 1122313) (lf 11275165736) (lf 1122313) (lf 1122313)) (lf 12685107355) (lf 53332555767885) (lf 141304358969537)) (node (node (lf 1319049) (lf 123159530176596) (lf 1319049) (lf 1319049)) (lf 141300197728433) (lf 9445746397716005191888) (lf 3195197)) (node (lf 99517413531813) (lf 7315529805) (lf 62129856897103) (lf 3375473)) (node (lf 11879702695) (lf 5704933395) (lf 2072821) (lf 15771861020))) (node (node (node (lf 900812294115631236) (lf 131953475846196) (lf 900812294115631236) (lf 900812294115631236)) (lf 68723570810909) (lf 139103053766813) (lf 9482770504547611443392)) (node (node (lf 33537319477269) (lf 15033262176) (lf 33537319477269) (lf 33537319477269)) (lf 1859779) (lf 13208400238163494748198) (lf 3375433)) (node (lf 15503581351) (lf 5436465167) (lf 62129856946257) (lf 3539321)) (node (lf 62126769446953) (lf 9003002018649834406084) (lf 2056315) (lf 15435874334))) (node (node (node (lf 13825851535) (lf 139650862661696) (lf 13825851535) (lf 13825851535)) (lf 139100905971885) (lf 53332690034775) (lf 3522833)) (node (node (lf 18144022470673) (lf 16912449643) (lf 18144022470673) (lf 18144022470673)) (lf 47833655336967) (lf 2040049) (lf 3490133)) (node (lf 1433773) (lf 53331750412361) (lf 958547) (lf 3539327)) (node (lf 8855301943827497320616) (lf 66526426882133) (lf 14020088513050675347548) (lf 1597603)))) (node (node (node (node (lf 9463472261) (lf 16912769148) (lf 9463472261) (lf 9463472261)) (lf 1564839) (lf 104576584825608357357961242) (lf 115457101795695841518534718)) (node (node (lf 12147990677) (lf 17047249022) (lf 12147990677) (lf 12147990677)) (lf 1581121) (lf 53332689952801) (lf 3309867)) (node (lf 303139) (lf 1695949) (lf 68727060930605) (lf 3359079)) (node (lf 15906250925) (lf 132506252353737) (lf 1126034062429536434) (lf 10940022812))) (node (node (node (lf 40133315338245) (lf 138549740404776) (lf 40133315338245) (lf 40133315338245)) (lf 1548349) (lf 53332555702301) (lf 141304224751857)) (node (node (lf 14563942537) (lf 136353669906516) (lf 14563942537) (lf 14563942537)) (lf 1153027620231151792) (lf 9445746396616225063072) (lf 3375425)) (node (lf 11342749829) (lf 7315628109) (lf 69826438291535) (lf 3482023)) (node (lf 12819226791) (lf 119860996235458) (lf 2007221) (lf 139648446742556))) (node (node (node (lf 9887797121271134789636) (lf 12885450816) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106115557187741) (lf 139103322218701) (lf 3227907)) (node (node (lf 85837127663781805736280084) (lf 138553498501216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11953832472922519257092) (lf 131407143297191) (lf 3490121)) (node (lf 2751782921) (lf 7449862223) (lf 13577312605488510795824) (lf 3391869)) (node (lf 106114751783081) (lf 9003002017000365523092) (lf 8523833435) (lf 16643981342))) (node (node (node (lf 82209907429036952849055752) (lf 14228676692) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 9298023808194401632412) (lf 53332690001951) (lf 3326235)) (node (node (lf 53328528793617) (lf 136355548954736) (lf 53328528793617) (lf 53328528793617)) (lf 56630687883271) (lf 2039977) (lf 3473751)) (node (lf 1433763) (lf 62127843418185) (lf 1007715) (lf 92368640737296)) (node (lf 1482931) (lf 53332287332425) (lf 114852565098911132447113276) (lf 14228414548)))) (node (node (node (node (lf 11074183301) (lf 105564391079976) (lf 11074183301) (lf 11074183301)) (lf 8120606761) (lf 14967070875) (lf 1153061708313116862)) (node (node (lf 14295670933) (lf 126457259802696) (lf 14295670933) (lf 14295670933)) (lf 11806208975238779502624) (lf 12986944728738600452128) (lf 3375413)) (node (lf 1351843) (lf 1695939) (lf 16980517101) (lf 3506535)) (node (lf 15906218125) (lf 8855446076609906966728) (lf 8121131061) (lf 10469531676))) (node (node (node (lf 92918464454789) (lf 13087703092) (lf 92918464454789) (lf 92918464454789)) (lf 68723570860061) (lf 68725718491165) (lf 141304224686273)) (node (node (lf 32437673631771) (lf 15435874390) (lf 32437673631771) (lf 32437673631771)) (lf 1597507) (lf 1941701) (lf 3506497)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 140203907735783) (lf 3391859)) (node (lf 16040452239) (lf 102762089264516544363790356) (lf 8121147479) (lf 12080021534))) (node (node (node (lf 95118293082253) (lf 12885606464) (lf 95118293082253) (lf 95118293082253)) (lf 139100906021021) (lf 121510330736797) (lf 3416479)) (node (node (lf 8117414157133615939732) (lf 131956831289446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 117111478853765) (lf 1892553) (lf 3293515)) (node (lf 11879653543) (lf 16040730831) (lf 132507192107185) (lf 3506557)) (node (lf 106114751766697) (lf 12617996333166656897094) (lf 16980598971) (lf 11275624488))) (node (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 69823350956091) (lf 52232909938719) (lf 3473695)) (node (node (lf 53330676293649) (lf 139654620758136) (lf 53330676293649) (lf 53330676293649)) (lf 126457663250626) (lf 16711753897) (lf 3178845)) (node (lf 1925307) (lf 62127843385361) (lf 679987) (lf 109960827043856)) (node (lf 4094074901) (lf 123709622493385) (lf 9445872513900345131228) (lf 15033720928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240e17683f107b9 0x241645683f3115d 0x24141fc83ef1179 0x241e01e800c920b) (w 0x81e10385890421 0x1842050c0a10266 0xeac1f049098ba2 0x25404b813e9217)) (q (w 0x17bc2bc83bc921b 0xa241478180921f 0x15cc2bc86109223 0x2456022800c9227) (w 0xf7a48bc635096d 0x18121efc3e50ae6 0x82a1f2c6090b06 0x1d94378460584c6))) (q (q (w 0xf7c48cc6cf0c13 0x24763ac87569237 0x14b4307491f8e12 0x248e2c686189243) (w 0x1774492c51f0bfd 0x36c06349278b62 0x38c11780c8818f 0x15fc1f040db81ba)) (q (w 0x123419449298aea 0x161c1e8492b891e 0x176c2ff43d187b2 0xf022c3c5b107b3) (w 0x32496c3ab07da 0x1d943b1492f8136 0x1844499c7551263 0x17442e184870be6)))) (q (q (q (w 0x24de48e8730926b 0x1a2a49cc5530bde 0x188c1ec468b8e56 0x214c42a83d98b4e) (w 0x18e4430493b90a2 0x191c436493d8c76 0x226249fc93d11ae 0x22da4a0c407081a)) (q (w 0x25064a088a7080a 0x250e206840b1139 0x250c46a8409114d 0x210420288429287) (w 0x1d8c3b28742928b 0x176c3148602928f 0x252e04f83d29293 0x214442084ff1039))) (q (q (w 0x1bc43b286e6929b 0x18bc311886c929f 0x240431d886e92a3 0x1d4c36d495392a2) (w 0x255e08887cc92ab 0x256641384031055 0x25224adc5db0c05 0x1c1a4aec2650b66)) (q (w 0x25863b1895f8eca 0x1cf42c049638942 0x18d4259473d8cce 0x176c137860292cb) (w 0x101445749678c4e 0x100c44c4969913a 0x21aa4b4c9690812 0x254c47e88ff0c52))))) (q (q (q (q (w 0x1c7439b86f692d7 0xa3429f861a92db 0x1d64374496f8bb6 0x1bc24b9c70912e3) (w 0x25d624d895f92be 0x1c3a4bbc95f07b9 0x128435f870f8e22 0x169c2e64979853e)) (q (w 0x25f63a486ea92f7 0xf744bfc5790c19 0x260e4b9849a9303 0x261642d840910c1) (w 0x261e455840911b1 0x26263e384090f99 0x252a4c5c5db0c01 0x1d9435b494b8b72))) (q (q (w 0x263e313895a931b 0x1e924c8c1050f25 0x6024c9c79b013e 0x1034428499583be) (w 0x27c40e49979082 0x27c4204999904e 0x1d94397499b9132 0x16b42d38852933b)) (q (w 0x268628f83e4933f 0x268e2d385b1116d 0x22ea4d2c5b11085 0x26924d3c855013e) (w 0x27c45a49a58b66 0x1c1c25049a9909e 0x1a5c38286de9357 0x26be0b68315135b)))) (q (q (q (w 0x26c62d985a710a1 0xd561aa83591301 0x81a1acc1e9056d 0x15bc1e34981825e) (w 0x197434c43bf877e 0x170c47f43c782da 0x26ce2ef81808d33 0x264c04b80991085)) (q (w 0x26d60fb820a9327 0x6440c049b78b72 0x1a863ac86a09373 0x26ee409888f0019) (w 0x26f644d840d118d 0x6024dfc2710415 0x26343b149c18522 0x270e38886ee931b))) (q (q (w 0x271642381111075 0x271e457811110b9 0x272645e811110bd 0x272e083810510c1) (w 0x1d1a4e6c1070f99 0x25c43a249cf8e92 0x1c5e3b2871693a3 0x5b24e9c5d70c21)) (q (w 0x114c4c746978d2e 0x26743b149d58b62 0x275e2c485fe933b 0xaea4ecc9d10b91) (w 0x244c1f049db83d2 0x1c1c33386f10ec6 0x323b1c3f30942 0x26fa4eec7bb0f8a)))))) (q (q (q (q (q (w 0x1d8a4dfc1f70b66 0xfcc1ef476388ea 0x278644b800c93bf 0x278e082826b0579) (w 0x17ca4f2c7490eb5 0xb741ea49e78872 0x27ae21185f293d3 0x22ea4f6c0950019)) (q (w 0x2e24f7c85d0c5e 0x3448a89f1812a 0xc544aa872693e7 0xb4418349558a76) (w 0x27de3a486f493eb 0x1b4a4fcc3dd0ed2 0x27f638589fb8e92 0x280625089ff8616))) (q (q (w 0x5b2501c5db0c31 0x195a502c283050a 0x1c34a8a078e82 0x199c37883de9413) (w 0x195436282d89417 0x165a506c3150db2 0x9bc0c04a0f8bce 0x281c36e425d84ba)) (q (w 0x17ca503c315000e 0x17ca508c65f0eae 0x28562518a13923e 0x83250bc7410db9) (w 0x11d41ee4a1983ee 0x1b4250ec5c31437 0x82a368c6e90eb2 0x9cc0c04a1f846e)))) (q (q (q (w 0x2584308425f84be 0xa0423d84a11443 0x196e32e865a9447 0x126232ec1fb0b2d) (w 0x289e3b68a258e1e 0x1be2514c6090ea9 0x1b1416b46f98e22 0xc5436c86c58caa)) (q (w 0x9ec2e786109457 0x17cc14c8908945b 0x1c1c3aa8769093a 0x1bc437a86670cc2) (w 0x17441d585c307ba 0x17ba14cc4310b42 0x2341e046678ba2 0x17ca517c5a50866))) (q (q (w 0x247c2514a318ba2 0x28d614382b89467 0x12724bbc9770939 0x1d6c2f74a3792e6) (w 0x1bae1e086eb0cc2 0x127251cc3ab0781 0x178c0c04a3b9426 0x28fe28b85f0947b)) (q (w 0x128236bc7110dad 0x25f43ad47118702 0x17cc2bc83c09483 0x1984331875b0dde) (w 0x1a330c6a30d4e 0x198232bc6590cae 0x253c50d46598b42 0x19861d585c30782))))) (q (q (q (q (w 0x198e0db81af056d 0x146a351c3330bdd 0xc5436c86550e42 0x1bbe0fb82088cab) (w 0xc2a347c6650d1d 0x19943544a1b86f6 0x1aa6504816c8ccb 0xc1a504c13d0019)) (q (w 0x1a540b64a4386f6 0x1b7636e83148d2b 0x602522c2550301 0x1e7412dc26d04b6) (w 0x15e42f94a4790ce 0x197c3748757077a 0x1ba639b87348cbf 0x128c2ad8a498e1a))) (q (q (w 0x293623686209497 0x293e311862b11f1 0x293c480863711f5 0x29460cc820a949f) (w 0xf0a36ac7370da9 0xe043bf4a538da2 0x38a52bc37b14ab 0xe7c03f4a5980b2)) (q (w 0x29762bd861094b7 0x194e00386c50ca5 0x186a362c4330939 0x11d414c4a5f851a) (w 0x28f62888a3c8533 0x186a11ac1fb0469 0x257c2504a618bb6 0xb9c1eb4a6387be)))) (q (q (q (w 0x299e17383d094cb 0x29a641484751071 0x1efa535c3b70b2d 0x10cc3304a6d81f2) (w 0x20a410d885e94df 0x29be2d28a6e94e3 0x29ba539c03d00f5 0x11841e94a6f811a)) (q (w 0x29de32c820094eb 0x168c12780f31475 0x145c12685f094f3 0x29f61ba849894f7) (w 0x1c1a53fc95f0931 0x1645394a819416 0x2a1602680b89507 0x10344f94a87881a))) (q (q (w 0x2a2e0e9829e9513 0x1efa546c24f0f39 0x9845224a8f88ee 0x832548c20b148b) (w 0x26742aa4a93827a 0x2a5629a81c30c1a 0x2a5e24382810c21 0x24b4520ca410be5)) (q (w 0x168c127808d087a 0x6e60dc806e9533 0x185e26585770c2d 0xc9c287888714d5) (w 0x4f43774a6b8a22 0x2a762be84ca9537 0x76c5224a9f87c6 0x24b2550c2bb0572))))))) (q (q (q (q (q (q (w 0x13041044aa3887a 0x16b42e64aa58c02 0xae42928910954f 0x2aa62ed82650c02) (w 0xae415e81e31221 0x163c0c882089557 0xf02556c1970c02 0x2abe21e8a419482)) (q (w 0x1832558c5a10ba2 0x10f41e04ab38a5a 0x2ade1cc8310956b 0x30605f80c1135d) (w 0x183455cc99d0ab1 0xc544d68a049577 0x281602a8053135b 0xc4255ec5b70ddd))) (q (q (w 0x1d243b44abf870a 0x16ac20085cc9583 0x862561c6470803 0x151c0c04ac58b12) (w 0x6d40c981f0958f 0xc32564c2bb0572 0x1a3c0ae4acb8da2 0x2b3e09e89ba959b)) (q (w 0x2b4615e8191040d 0x18d42f985d111fd 0x242c4a783c095a7 0x9944788a4495ab) (w 0x2b6626e815095af 0x2b6e12b82670301 0x11b4243861d10a9 0x2b7e16884c695bb)))) (q (q (q (w 0xf8a570c37f0ef1 0xf8a571c5c505da 0x124a572c4d112da 0x26ba573c41906c6) (w 0x133a29bc5370a72 0x16a42e645398afa 0x2bae48c830895d3 0x1f02576c7490e65)) (q (w 0x1da43068aef890e 0x2bce2be83e695e3 0x216c57ac2ed0996 0x1c6c3e0848709ea) (w 0x21a429685c10dea 0x2bde316886f0c86 0x174457b874915e1 0x170424a893d10da))) (q (q (w 0x21bc32188690a5a 0x2bc6431885f0c5a 0xfb4496894f07c5 0x2bde1d585c505da) (w 0x2bc62058af115d1 0x26c05c80190419 0x2bee277886895f3 0x133a57ec1dd0575)) (q (w 0xa2c56d415782ae 0x28d257fc2bb057a 0x7940ee818115b6 0x15dc2654b0195fe) (w 0x2c1621e85f29607 0x12da583c4f51151 0x22aa584c457071e 0x2b0438d4b0b89ea))))) (q (q (q (q (w 0x2aee2e88aba9583 0x23e238ec7370e39 0xa1c10c4b0d89de 0x7740f281510302) (w 0x2c463238ae8961f 0x2c4e09081af02a1 0x1144f84b158432 0x2c6603480c0962f)) (q (w 0x2c6e127843d1269 0x2f403380690d51 0x3bc07480eb017e 0x1a62058ae880cf) (w 0x2fe57880bd8c8e 0x2bc629582e909b1 0x186c58ec4d30431 0x1bd41f04b1f851a))) (q (q (w 0x81a590c7690e92 0x137405f4b23812e 0x1b4e57686d2817f 0xaf2592c1af0575) (w 0xa3c4888a4503c6 0x602593c1131542 0xaf4143828b03ca 0x77456d4b298572)) (q (w 0x53c10c4b2b95fe 0x17cc4f28746965b 0x166c2e889e58b92 0x2cc63048742965f) (w 0xbb42e48b3387be 0x251c2e44b3587ea 0x172459883e0928f 0x2cde1f783ab1663)))) (q (q (q (w 0x86259cc2870301 0x251c4844b3b851a 0x27441e04b3d8b76 0x166c1f789d18b92) (w 0x10f44dd83ab0b76 0x224c43b887b0f42 0x26c04f892f13c2 0x7dc1058083012e)) (q (w 0x44415c86410c6a 0x165c31a85e6967f 0xc9452281af0576 0x24bc44382cd059e) (w 0x95413281110406 0xc945074203967e 0x2824507c2cd059e 0x2be2504c1f702f6))) (q (q (w 0x221c535800d0806 0x9940888a09148a 0x186a504c1f704aa 0x6bc5228a3d0a1a) (w 0x44450486350576 0x28260fb820d04c2 0x28225a0c513098d 0x1802101cb3f0406)) (q (w 0x18044784a098a3e 0x6440c085110a16 0x2cfe56b86ef057a 0x2d0e45a852d1161) (w 0x2d1646282ed1149 0x2a42101c2170405 0x86414580ad14d6 0x29ae201820303ee)))))) (q (q (q (q (q (w 0x7e44dcc1b11371 0x84615e820b0422 0x2cfa43dc87b0019 0xa2c14385e90c82) (w 0xfbc4ec8ab49523 0x344438a0e968f 0x2be459d82871522 0x2cda548c11103ee)) (q (w 0x27c1ea4b378b7e 0x2d2e2ce8b369693 0x2a460fb8a910431 0x2d362f789370ab5) (w 0x2cda535c5b714d5 0xd0c2354b37890e 0x12d425b83110832 0x164c1064b4f872e))) (q (q (w 0x6d430d4b518b0a 0x1a5a9c9110576 0x14c06040078cb6 0x14e07780d701b2) (w 0x23fa32dc5d11699 0x65c2634b4d9562 0x2d5e0ee8a4496ab 0x2d661458b250431)) (q (w 0xa5c05f82031521 0x2a462c18a5e8407 0x2d6e3e98b371185 0x2fc53585b70405) (w 0xa2c5224203852e 0x1e42535c2bd0576 0x2a4a5aec8fb03a2 0x121c3e44a938b6e)))) (q (q (q (w 0x2d8609e820696bf 0x5425b1c5c3152d 0x186c10c85430a7e 0x24d2148c2910462) (w 0xa4c4e04b658502 0x2d9e549800c9383 0x345b4c92f1525 0x2db60fb888f16d7)) (q (w 0x186c5b7c1bb0431 0x18525b8c5db0526 0x2636296829f131a 0x14b42ac86d30615) (w 0x21645b546d386fe 0x80c5b6822103ee 0x2db63a185c896d7 0x2d1e2ce83ab168d))) (q (q (w 0x1d1a528ca510419 0x17242ac8aed95da 0x121c140898c96e7 0x2dde5538b6a96eb) (w 0x2daa5a3c5bf168d 0x7343c54b79817e 0x2b6410c41cd839e 0x41c13b81790456)) (q (w 0x82c528863902a6 0x165a56cc5ad03ee 0xb341678a0f0462 0x2b6457c800d110e) (w 0x18b42d681f70416 0x16845b24a0f8c72 0x1f144498249087a 0x27c49787a110ee))))) (q (q (q (q (w 0x1f1631c8a0f012e 0x1f1444b8b6913c1 0x18b40fb820316f2 0x2a4a101cb6b16ee) (w 0x7dc43d87c58136 0x9245b242038406 0x1b0c3604897887a 0x24be3b7829f0d83)) (q (w 0xa7a507c3ed1561 0x9ec10c4ad98502 0x7dc0568b6696d3 0x2c8454b4b67911e) (w 0x2c862e185d1090e 0x123c02e81b914e5 0x17610c861d1256 0x102c5bc822116cd))) (q (q (w 0x2dc412e41b98406 0x28f430d420383ee 0x16b432385cc94e7 0x22940e8877e96cf) (w 0x1344560861496d7 0x2dde2e182ed0a5a 0xf425bcc3ed1215 0x1c6a261ca190986)) (q (w 0x2d1c3fb471b8e92 0x48c1068083013e 0x205c3cb85b7023e 0x2af43fd826504c6) (w 0x102c5b34abd823e 0x6e43f38abd1026 0x25c31c8276957b 0x102c104820d0b9a)))) (q (q (q (w 0xa5c11088130b5a 0x48c08f817d157a 0xf4a0dcc1b902e2 0x100c04e8abd88a6) (w 0x165456e8b4b1086 0x343df82190b1e 0x60414582bb035e 0x20ec320826904b2)) (q (w 0x20fc1108495138a 0x2d9e0dc821f109a 0x2dee2cd8b370f7d 0x7740c081fb0521) (w 0x6d451e42918326 0x11b456e861f16fb 0xaec0c98b4b0f7e 0x20ec5bd8855051a))) (q (q (w 0x214c1108495138a 0x2b7610f81b916ce 0x2dfe31a8b7b10a9 0x214c110883b15ba) (w 0x2b7610f81b916ce 0xf441fa8423165d 0x2e448a801b1082 0x16fc41f800d013a)) (q (w 0x2e0e42184031703 0x7c41ea859516b1 0x27405c89070036 0xaec0c98291001a) (w 0x20fc5c18855051a 0x210c2018237109a 0x18d45c08854920f 0x2b744218403120e)))))))) (q (q (q (q (q (q (q (w 0x12544e2883b02a6 0x2d9c42982370442 0x602483c21f0372 0x214a56ec26904b2) (w 0x2d6456e8b6796f6 0x88424a89c51076 0x16240dc821f109a 0x19045b34b7b920e)) (q (w 0x88410f883b16f6 0xe5402e4b678372 0x64c148800d03e2 0x18745ac82bb1256) (w 0x16242c18635051a 0x2d9c2da884296f7 0x54c4838b7b10aa 0x88424a89c51076))) (q (q (w 0x6e410f884d107e 0x241e0dc821f108a 0x173c5b3c5af0c01 0x214c3a487690c22) (w 0xfbc2e48b3d0e8e 0x2cf23a3c5bf0b3a 0x114c4298b3d8b36 0x6c42083d107ea)) (q (w 0x100c04e80b9008a 0x65c3a38843001a 0x21543df8181090e 0x9ec14682870516) (w 0x271441d82bd0572 0x213441f8221092a 0x1d1e48381b9043e 0x1d1c3208b7f10a5)))) (q (q (q (w 0x6e410f82211076 0x16d425d84c6920f 0x212432d851316f7 0xdfc59a81d10846) (w 0x6c420877907a2 0x2e400c8045007a 0x343df809d090e 0x100c2cd85bf107e)) (q (w 0x213c42a89071086 0x1904324863510a6 0x12544e2883b0e8e 0x21140dc821f0442) (w 0x23823a3c1b9043e 0xba4176890789b2 0x1bc43b286cf0616 0x229c1f68b7906fe))) (q (q (w 0x156a5bfc02f008a 0x17fc25b851306da 0x1b9c39783c10846 0x169448586f10eca) (w 0x23424385c30756 0x1dc50280669703 0x804179815b0252 0x19fc352866f07ce)) (q (w 0x104439b86c30dee 0x155c24987350e76 0x12cc25b836d06ba 0x14b426385130bfa) (w 0x182c1d585a511c2 0x3bc04684870b86 0x21ac13587b311ee 0x21443eb82370436))))) (q (q (q (q (w 0x23ac44688110372 0x111c249412991fa 0xc3c17d84b7096a 0xfb4453812909b2) (w 0x2e400f80211702 0x1ecc305800f0222 0x86c43588fd04d6 0x23dc5bf81b910a2)) (q (w 0x4a62e187d7090e 0x14409382d10049 0x1b3c03b8201061a 0x1bc43b2866d0d3e) (w 0x2b4485803b06fe 0x2dfc09483e91286 0x76c47b878d01de 0x8540e081dd036a))) (q (q (w 0x7cc2c785890b26 0xa2c5ac808d0576 0x23f41358add0f66 0x21ac08888ed092a) (w 0x1694447800d0436 0x121c2e181b910a2 0x4a611b87470fae 0x56e2d2808d1569)) (q (w 0xc3e0b7817904f1 0xeac485894f02b5 0x12d45738b4e8823 0x229c1cb8915096e) (w 0x2cac3d9841107da 0xee4088888f11da 0x1f5c24385c30c16 0x164c5bf467f8bd2)))) (q (q (q (w 0x76c5ac80b90f1a 0x2b6c4f681b5035e 0x223c00688ed15fe 0x1a963eb84870b86) (w 0xf9c0f882e9156d 0x2e437981930042 0x9ec48a87590576 0x17cc49a88a70eae)) (q (w 0x1ecc187843d1532 0x44433f88f70d4a 0x21442d2888f001a 0x1f5c24385c30756) (w 0x19fe2e885e9046e 0xc2c29682e9120d 0x164c1bf803b0c1a 0x76c5ac88f70f1a))) (q (q (w 0x1b3c3b481b5035e 0x1d2457f8adb1656 0x1bc437a87b30eca 0xfa44a1890b0822) (w 0x125409485d10cfe 0x21ac08888ed02a6 0x170c0dc88510436 0x4a63a387d7090e)) (q (w 0xb441748915157d 0xf141f383e9114e 0x1b9c37a83c1125a 0x19ec33e87650e92) (w 0x1ecc194808d00ce 0x108c22d8457088e 0x223c47688eb07ca 0xeac2d28811111a)))))) (q (q (q (q (q (w 0xfa44f988a6835f 0x19c1f08b790f66 0x1b0c3a486810dea 0x23f4484876f0ed2) (w 0x78c0cb878d035e 0xa1c14581810306 0x4a415e82b904f6 0x23b447585c3090e)) (q (w 0x21ac0888811111a 0x1f5c0dc88510436 0x1d1c447800d001e 0x6d453040678756) (w 0x163c30d412995ba 0xf165ac81b5035f 0x24aa208c28d0576 0x7ec02e861d072a))) (q (q (w 0x10440c08a3d03e2 0xae415d81930522 0x54c03388ff051a 0x86c435811111da) (w 0x223c00681b910a2 0x14cc4d6405d8e8e 0x183421d842b0a2e 0x1da456985f11212)) (q (w 0x1bd43b287490eaa 0x204444688eb0de2 0x23f42e8864911ee 0x19e31a88ff0c82) (w 0x145c28a85330181 0x3bc2ad855901ae 0x1e34398867903a2 0xdb41cc87590d86)))) (q (q (q (w 0xc443ab8761050a 0x10f40108ad3126a 0x24543d980b9011a 0xfa445382e913e6) (w 0x19c1f08b7907ce 0x444408888d11d6 0xeac2d2888f001a 0x192447b864111fa)) (q (w 0x18d447f84870b86 0x1b9c49640678fae 0x38c37884230eca 0x2e4453801716f2) (w 0x223c4f6800d13e6 0x24240738076802f 0x7441bf803b00e6 0x1d243c6866d0ed2))) (q (q (w 0x1bd402880590eca 0x12ac48580e30de2 0x27b400b83e91286 0x8dc12781ff0f66) (w 0x23fc2e1848700ce 0x192431a88fd11ee 0x12542d2805d0c82 0x214410d886b0222)) (q (w 0x1f5c447800d0372 0x6740c040178e8e 0x14615d8567050e 0x9e40fd84db161d) (w 0x12d41b380510326 0x21ac47681530716 0x6e418788510436 0x144c5bd88e080a3))))) (q (q (q (q (w 0xdfc55d865b0a5a 0x144594405d83a2 0x214410d886b11da 0x17447b86490372) (w 0x86c43585c3090e 0x6e442888fd0b46 0x64c14881f080a3 0xa3420882b90576)) (q (w 0xca402888ff0c6a 0x114c22a8451088a 0x229c3c683d10846 0x64022803d0036) (w 0x22dc201809d0172 0x54c00687d7002e 0x21ac088888f11da 0x1d1c0dc88510436))) (q (q (w 0x1461d58ad4802f 0xf5202ec5a31635 0xbb41ee40678036 0x35e2e88a988183) (w 0x5e3a38017118d 0x86c05f40e780d2 0x17444978a96817f 0x73412485c30502)) (q (w 0x1efc3cd885310aa 0x18e432180bf1076 0x43c08880e70c5a 0x5c0dc80ed020e) (w 0xa463618680839b 0x92421e8b650f7d 0x168441f8a890f36 0xfb459087be8823)))) (q (q (q (w 0x214c42a84111082 0x191c0e681b91076 0x5c07386390c5a 0x104600b80bf0756) (w 0x2e455d803d15c1 0x343df809d090e 0x212429685c3107e 0x73c27a884109ba)) (q (w 0x214c4218855109e 0x73420581b91076 0x190c31c862d0c8e 0x2fc208801701ce) (w 0x6e442240bf802e 0x2fc0a98a71017e 0x5e00b840b1622 0x1f9a05fc4bf0bfd))) (q (q (w 0x87c10d8813017a 0x5e0dc80170fc6 0x28f2073c5bf0d31 0x6e630f861d0a86) (w 0x73618a8a170d8d 0x2ca2208c5151455 0xaf232dca6b16ae 0x131a336c26103ca)) (q (w 0x19fe2ff867b8b16 0x8442c7850b0c01 0x84613282b90416 0x179a340c4871211) (w 0xb2c17f45e78a22 0x152e286854a85ff 0xeda17ec2cb05f9 0x4840a843b7859a))))))) (q (q (q (q (q (q (w 0x14a6285852882a3 0x1bba09fc11f027d 0x16b450c46998b5a 0x1bc608f89b88d4b) (w 0x1472302c0970c09 0x140c28d451d8a06 0x51e08c81468a37 0x7d20a4c1190291)) (q (w 0x47c48641f58236 0xb6616082d88deb 0xbe216bc2c105ad 0x141429e42f98586) (w 0x14ee282853a8a7b 0x4b225cc5070971 0x16cc4b3412d822e 0x1cd640d89e08e63))) (q (q (w 0x2a0a39bc7e7148d 0x16e45a4473b8206 0x1d262e289028e8f 0x19fa3abc5c11241) (w 0x168455a467f8b5e 0x240e1378aac911f 0x1a02483c5bb165d 0xfac33046818b86)) (q (w 0xa661f582988cc3 0x2cda486c635164d 0x120c1aa49158b3a 0x1d8e2df876286ab) (w 0x2b92495c43914f1 0x1684375492d8b8a 0x24be3238ad28dd7 0x185a4a7c5c51669)))) (q (q (q (w 0x17145ba46178b82 0x4a6157812892cf 0x2d6a4c6c5c11319 0x140c20849ad8b3a) (w 0x14de28285368823 0x5b24dcc5af1551 0x1a4c0b646918d22 0x7d634e81f482db)) (q (w 0xc52349c6d90629 0x1b7c18a469d8db6 0xc5637083148db3 0x105a1adc6e306b5) (w 0x1c5425c44178dfa 0x160639f85808973 0x105a1adc76506b5 0x1d642c044178eb2))) (q (q (w 0x19e636186788b03 0x1a42337c6c30cdd 0x1d4434946918ea2 0x1abe3a986ae8d27) (w 0x1a720b6c75302d9 0x1d04339469d8ea6 0x1a263a086888ce7 0x12e2361c7410d8d)) (q (w 0x1cac36644b98e82 0x19d638286748d8f 0x19aa366c7050db1 0x1ad4343466b8d6a) (w 0x19de35a86768d0f 0x1aca346c6b50d19 0x1ad434246b38d6a 0x1ad6443800c8d0b))))) (q (q (q (q (w 0x3218fc31f0019 0xb2400642cd859a 0x1b663f5800c8593 0x3236dc8850019) (w 0xb2c00642bf857e 0xb3e167800c8597 0x3218cc3190019 0x208c0064325864a)) (q (w 0x1b86439800c8dbf 0x32371c8770019 0x224c00646fd90b2 0x1c56445800c8e0b) (w 0x32395c8830019 0x20fc006473f90fe 0x1d463be800c8e83 0xca2006c7a10019))) (q (q (w 0x2c19447538fde 0xca640587528017 0x1b6235ac80b0d69 0x202436d46d9822a) (w 0xafe3f682be8db7 0x2a6a167c125059d 0x47425c47538b5a 0x1b7e3ef86de8973)) (q (w 0x1b8a370c7f30dc1 0x1f9c37e46e38fee 0x1c1640b87048dfb 0x21ea38ac80f0e29) (w 0x200c39547598ff6 0x1cfe3ff873e8e57 0x1d423a0c7e30e81 0x1e5c00647518eea)))) (q (q (q (w 0x1d962d98902801b 0xd523bac3eb14dd 0x3e451143558b86 0x4a615081288efb) (w 0x26e2208c2c10821 0x2d042fc47a18c52 0xf441ea84230b22 0x2c4dd47eb8b6a)) (q (w 0x23457b47ed91da 0x67430147ef887a 0x20fe04e86de9047 0x21661f783f51131) (w 0x21ce42082ed1091 0xf7c1d982ef0cad 0x14b4424487787c2 0x4cc106487b909e))) (q (q (w 0x220e2d981f710ff 0x22162df83ef1215 0x221e12282490f35 0x222e247838b095d) (w 0x1ac0748b1901d5 0x2bb42ad406b81d6 0x2df2449c37f0b92 0xae430e861f0326)) (q (w 0xa3c15d49038576 0x4a656e81291373 0xae40ed81e31671 0xa2c15d49e1857a) (w 0x278456e81db13db 0x281616883d693e7 0x1fa094c1290571 0x7c1044a1786da)))))) (q (q (q (q (q (w 0xebc1d68a069433 0x281e1bd830c875f 0xf9430181971365 0x288e2ed861c9367) (w 0x291e0f181db0301 0x274a535c27b0569 0xde418a49d388e2 0x11b430c4a6f86e6)) (q (w 0x14142aa4a798a56 0x109418a4a838a06 0x23b4523878c9513 0x1c8c28e4a979026) (w 0x258424e451d8d9a 0x109423889d31537 0x2aa614687da88e3 0x25c449889130781))) (q (q (w 0x2ab624e87090e0e 0x180a55ac1b50301 0x112c3f64ab7868a 0x176c4c58603068a) (w 0x2b4e00586fc957f 0x26ba56ac05900fd 0x126429985d9085e 0x2b864e986150c22)) (q (w 0x10602c804100fd 0x128a572c6291445 0xa0c3084ae786f2 0x38606480e095db) (w 0x2c3e3b7829101d1 0x140c28485f111dd 0x1ab635682529623 0x192a114c2290d22)))) (q (q (q (w 0x2c6615e82b5051a 0x8a258dc28d0c41 0x8a62fc85ef0a12 0x17ca593c5090bdd) (w 0x2cbe11f8b2b8baa 0x6e259ac6291315 0x18cc14682b704c2 0x2c9e2818b26966f)) (q (w 0x26d20c2c1850bf1 0x1bba59cc5b304ca 0x187a5a4c5b304ca 0x30c0744b4f8a7e) (w 0x2d5e1b7830a8187 0x19420c2c1870309 0x2d6e30e86210a7e 0x2b5e132881715ad))) (q (q (w 0x14ea569c86715a5 0xd0c23447298e52 0x15045014b6587aa 0x2dee38e874a96eb) (w 0x243a5bec5211315 0x14ea5bfc32b065e 0x7940dc4b818e5a 0x2cde319828d166e)) (q (w 0x2e0e461800b0eb1 0xc325c2c28b056d 0x14ea4fec4a113fa 0x2e1e30886130b82) (w 0x2e1a4ffc9ff0945 0x26bc393827f0bb2 0x15c4309427f8d3a 0x185649886138c2a))))) (q (q (q (q (w 0x6e25c3c5df0c0d 0x29ca5c4c6331222 0x18cc0f281dd1222 0x98c05289b49717) (w 0x24c43084b8d8b72 0x2e462ef8600971f 0x28ea54dca9b1211 0x1c1a5c9c47b0ba2)) (q (w 0x188c4c546158c2a 0x2e5e1b28620972b 0x7960f281dd0301 0x2e66288861911e9) (w 0x2e6e091811f0411 0x1e025ccc50d1731 0x1c2424d4b9d86fa 0x2b8629a8ae0973f))) (q (q (w 0x2e863cb82631735 0x156c5d1ca49093d 0x2e9e4b983c0974b 0x28641054ba9893a) (w 0x2eae0de854a9433 0x183255bcab71729 0x18324b0c49d12c2 0xf341074bad8ba2)) (q (w 0x2ebe1498218879b 0xb0c160830710e1 0x2ece0a582189763 0x27925dac59d00a1) (w 0x17222b9c5730af2 0x28ec3858571139e 0x9142f849e5893a 0x2ee61bd8498976f)))) (q (q (q (w 0x1d325ddc4770f79 0x25c4df4bbd8e1e 0x2f061be84a0977f 0x82a362c3f90d89) (w 0x18e44bd4bc3812e 0x2f1658b86de92f7 0x18b441b88971071 0x18b42e64bc78c72)) (q (w 0x2f2e02286de9793 0xf525e6c36305fd 0xeac4e84bcf8b56 0x2be436f49d187de) (w 0x20740fb85b315f3 0xb8436f4bd1843a 0x644300858b098e 0x2b740c082bd0a4a))) (q (q (w 0x19042d7828b050e 0x1f7c4188bd1103e 0x2f4e27a88350812 0x2e402e809d104d) (w 0x1e6436f80451052 0x207c1468839178a 0x2e202ec27b043a 0x2b425eac0450136)) (q (w 0x2b4631a891104c2 0x2f5e40e8bd50dbd 0x10245e9883700ba 0x1763de84f5106a) (w 0x2e2108c5b30421 0x2f5a5e5c4091796 0x134c58a4bd38812 0x1425ebcb3b0c36))))))))) (q (q (q (q (q (q (q (q (w 0x209c243843d07de 0x20c36f809d1052 0x2f6641c85bb0b36 0x604118822d17ae) (w 0xae415d830f0326 0x1e642f487df1062 0x18d45ec4231978a 0x207c5e287990462)) (q (w 0x10245e981fd043a 0x1743de84f5106a 0x298441c42319796 0x2744148827122a) (w 0xaec56e81b50dbe 0x2f4440f86410572 0x1745e58231106e 0x10243ef88310f7a))) (q (q (w 0x20a202ec4f5106a 0x2f24416883912ce 0x16a427d883309d2 0x25ec0e988370492) (w 0x1b7a118c4fb1066 0x7dc05489679526 0x2f2e41a821d103a 0x1e643bb881f0462)) (q (w 0x41c08781110f7a 0x176204805d01da 0x1b7a118c3b70b2d 0x25ea1dbc1f70f8a) (w 0x114c1e84bd18816 0x16bc49283a097a7 0xd74249831b0bba 0x14421184b70966)))) (q (q (q (w 0x20a441c87bd090e 0x7c2492c81d011a 0x2ca41f2828b032e 0x278c135845b0572) (w 0x1f7c088864113e6 0xa340944bd79062 0x20941fd89248253 0x16ec3cc881d0b3e)) (q (w 0x24965e888351072 0x124c18d89270741 0x114c25b84b306ba 0x20e2492c925104e) (w 0x20c43ef8129122a 0x2b740f289ec97b3 0x20a25edcb2904b2 0x4a4492895917b2))) (q (q (w 0x19044f98bd70f7a 0x20d410e881f0222 0x20c41db881d17a2 0x249602e84950fbe) (w 0x20a25ebc76d0c25 0x16845e48839112e 0x249441b840b0b52 0x207c08387990f7a)) (q (w 0x7dc4b348978222 0x207c44b8bca97b3 0x26645ec48978222 0x207c5eec21d103a) (w 0x20d25efc8970222 0x225c4138bdf0802 0x2f7e26e882c912f 0xa7c35b89310eae))))) (q (q (q (q (w 0x20cc2e8828103a6 0x190e31686431072 0x207c12488971796 0x4443de87990eee) (w 0x20dc0768107021e 0x25c4b34897924a 0xede1db881c92cf 0x7dc57c4bcb843a)) (q (w 0x102c40e85ad15f3 0x3d43218ae897c3 0x190e205803d0eee 0x1e644138bc715d1) (w 0x190c05c8095013a 0x91436f88290f7a 0x20d42058be10b46 0x225c49288371796))) (q (q (w 0x256441f80b88c87 0x2f1e44b8495104e 0x2f2e32180bd103d 0x187c0c985e31569) (w 0xa3415c82bb0c3a 0x1ef448a88390c6a 0x2d2c23687df1062 0x2f1c5e588351052)) (q (w 0x2ad6321881f112e 0x2c525c5c53f1715 0x79414482b9045a 0x207c5c58649112e) (w 0xa2641887df0c86 0x1b4a5e3c28d0575 0x2f441a46d385da 0x190c40f87bd122a)))) (q (q (q (w 0xbbc3544bcb9052 0xc2c28b80850116 0x224c5a3843d165e 0x1ddc0d0879906fe) (w 0x20c44868a4504c6 0x1f7c41788210fba 0x1d3436b8745123a 0x16841f685bf0b92)) (q (w 0x1e641e28ada8117 0xa84045881d02b6 0x7041d587df1062 0x1d144b88635178e) (w 0x16841f685bf0b92 0x22c14682b88117 0x22e41988250c6a 0xf1620585a91791))) (q (q (w 0x20d45e382890115 0x249441b805d078a 0x18d455a802f112e 0x2f2c41c8643103e) (w 0x644263408b9052 0x186425d89110b06 0x14ac289882d0c3e 0x15642ad82d105da)) (q (w 0x12d41b6830d0616 0x70431a87df1062 0xb4441f83d0878b 0xbc1b684a7061a) (w 0x114400586de894f 0x123424784a7122e 0x1ba40178831078a 0x17243a6874b0dae)))))) (q (q (q (q (q (w 0x20cc41485bf07ea 0x209431a8bc70512 0x190c40f889700ba 0x22c4ac8827156a) (w 0x249441b859b092a 0x20742dc8af88513 0x1a521e2c959104e 0xa141418907049a)) (q (w 0x121c340842310ee 0x3c00d87bd07a2 0x20843ee80ab0dbe 0x1d0c4988609105e) (w 0x166c2dd83f50b92 0x1744128829078a 0x2ad444b8925106e 0x12540458959104e))) (q (q (w 0x2b0c41a82891072 0x190c40f808b104e 0x22e31785cc80bb 0xf841d485b507a9) (w 0x108c24d87070c12 0xf4423b837d01ee 0x16fc1f988250eee 0x11401e801b0f7a)) (q (w 0x17441586df1052 0x2f7a144c83f0172 0x3dc1e2ca6305da 0x1ddc23b83f106fa) (w 0x11401e87bd104a 0x20d405c86df1052 0x174415883f0512 0x129e17683de8513)))) (q (q (q (w 0x247c24f46438c12 0x1aa65dd88288d03 0x224e02e883f9056 0x2f3a44bc57907c1) (w 0xf82486c6df05ce 0x249624e891792be 0x17144acc2ed12ed 0x1374412882d07e2)) (q (w 0xb9c1e8842309ea 0xa24076805d1056 0x24341d488930dbe 0xdf453148939052) (w 0x224c0548288921b 0x108c05483d29127 0x20e44b78836956b 0x16f42dd892b105a))) (q (q (w 0x1c2c4e785c90ae2 0x20a24b7c59f093a 0x11dc4144af987e6 0x2be455a896e9797) (w 0x3b408287991796 0x16fc414496f8f7a 0x2ad638589cf0b92 0x25bc41983810942)) (q (w 0x4343bb8bcb15f2 0x25be3de80ed0b3e 0x2cc25f0c60907c1 0x20a42df83f308ee) (w 0x167c3de896f0752 0x93c57c89e492df 0x16c45e588370872 0x93c4f24be38b3e))))) (q (q (q (q (w 0x12825f2c59f0872 0xe045f3c5c9177a 0x20e441985bb17d3 0x2f9441b86290c7e) (w 0x25bc2cf8af91796 0x4143cc80ed17c6 0x25be3de810d0eee 0x2b7415b855f1669)) (q (w 0x24aa2afca610a86 0x1d9a57cc47b0ba2 0x93c48485d11422 0x25bc40f4b358872) (w 0xa244498835043a 0x28ea144c05d1056 0x56c12788938af2 0x127438489710b4a))) (q (q (w 0x2ad424e496f8862 0x2ad621883f90b4a 0x209c02e882b0d52 0x18a40944be38512) (w 0x11ec57288388253 0x29825f5c46d0f7a 0xeac4144bed8c52 0x1b143848971145e)) (q (w 0x2fac1fc81050f32 0x16945f44bef9056 0x2f6a5f4c5bf07f2 0x2fa44198bdb8c7e) (w 0x20dc5f58bef1052 0x20ac3ef883117c6 0x2f8e144882700ba 0x2ed25f4c37b17cd)))) (q (q (q (w 0x2e43cc80830866 0x2fa44128049178a 0x2fac4f9863f1066 0x16fc1fc87df1062) (w 0x2ad25dac10d1052 0x20a45da88371776 0x1744158be30eee 0x2ad614488270b4a)) (q (w 0x2545dac03d0171 0x3cc07b87990eee 0x2f1607686df0f7a 0x2ad602e882b156a) (w 0x86458f81bb02a1 0x18bc54885830b12 0x170c49241bb8116 0x2f8e1d583eb1523))) (q (q (w 0x2f143de8bcb1052 0x20a45348be297df 0x10c45f74be39072 0x17320ddc1bb1072) (w 0x20dc5f7c5a70c76 0x20ac55a88350376 0x6ee144882700ba 0x2ab255ac3eb1051)) (q (w 0x10c42d28a3b03fe 0x209c5f8cbc50ba2 0x1ef423d827b0512 0x1744158bef106e) (w 0x2ad40dd828d1072 0xa24413805d1056 0x11ec13d8bf0956b 0xa2441383f90f7a))))))) (q (q (q (q (q (q (w 0x1744158ab5106a 0x2fc60dd828d1072 0x1e6404684331559 0x2ab62d280ed020a) (w 0x1e64030809501c5 0x2f145f184230866 0x20dc56e8aad0dbe 0x2ad441a83f917e2)) (q (w 0x60441c87bd08f6 0x9ec1458287051a 0x20ac3ef88310376 0x6ee144882700ba) (w 0x1b7a1e2c3eb0789 0x13bc4194aad807a 0x20a41e2837b156b 0x87441a8289104e))) (q (q (w 0x207c02e882b01f2 0x13d441a42898376 0x20940dd881f043a 0x1744158bcb0512) (w 0x16a404541bb8f7a 0x17cc0ff83c08513 0x2b6a1e2c7550dce 0x18125a9c26716a6)) (q (w 0x14b43094bc58b6e 0x2f8e140847b1797 0x128a0ddc1bb076d 0xae21dbc5591492) (w 0x1ef25f8c66d1222 0x108c4924bf381e6 0x26d25fbc3a917eb 0x2fee2dc8bf9813e)))) (q (q (q (w 0x2ff651d85791249 0x17e25ffc1f71525 0x2b45ec4a339466 0x10145a5882697b3) (w 0x20fc20688351052 0x14d42ec89ae907f 0xf74309861106a6 0x20fa600c6091262)) (q (w 0x184a41fc1bb00ba 0x1d34498870f15c2 0x16ec2ce85c90e86 0x1ddc07b8be895c3) (w 0x38c40e805f0b3e 0x209c2d88099136a 0x20843ee85bb15c2 0x9ac082837b105e))) (q (q (w 0xa1c0c0818304f6 0x11ec3ef828b1062 0x300e14688390f7a 0x18ec2d389b315fd) (w 0x20c41458c03106a 0x300e13581050fbe 0x6540f880590dbd 0x9ac15a80ad01c6)) (q (w 0xed41eb4c05820a 0x37c00e840f0192 0x5e405686df01c6 0x9ac15c863b180a) (w 0x16c42074c05820a 0x300c15c863b180a 0x153441283e91056 0x103a601c26b020a))))) (q (q (q (q (w 0x9ac08282b90c76 0x2b82602cc0308c2 0x17643084ae186f6 0x1aac414816d0b86) (w 0x184c29a8ae10446 0x60c24c87071262 0x1ef40c0883908f6 0x9ec1458287051a)) (q (w 0x108c2308827180a 0x20843ee88311806 0x6ec1f487df105e 0x20fc412837b052e) (w 0x2cfa0b6c05d1056 0x26c431d8b39016a 0x2b845178835103a 0x17a441788210fba))) (q (q (w 0x20c414381810306 0x1c244b887df0516 0x128438389311226 0x11ec1f4837b01e6) (w 0xa3441c827b0f7a 0x17242b586108447 0x209c20388350b76 0x1c2c49889cf0446)) (q (w 0x11ec07984a10e0e 0x9ec14687bd1072 0x2e3a111c37b07d2 0x266459c46ab8ad6) (w 0x2fcc5f44ae1903a 0x2b842cf8beb0b7e 0xee420388351052 0x103a59fc22307d2)))) (q (q (q (w 0x20ac4128b3f0b8e 0x2fae0568b38971f 0x12642368a2314d1 0x207451789710e12) (w 0x18ec41483ab17d6 0x209c2198b8f106a 0x5b43cc8223167e 0x20941bd81bb07d2)) (q (w 0x5b602e882b107e 0x1262111cbd91039 0x11dc59fc5c9177a 0x20a43de8b8f8b7e) (w 0x20ac1bd81bb07d2 0x5b441b859b00ba 0x2f6641f8825106a 0x3c17588770db9))) (q (q (w 0x20843ee86df13be 0x18245dd85bf105e 0x20a42df85c90e86 0xfa45ec8427086a) (w 0x166c02e882b0376 0x209441a816d106e 0x1d245ef4bd9907e 0x300e383860917d7)) (q (w 0x2eec1d584310932 0x2f642038829104e 0x20ac1bd816d106e 0x20940dd83e900ba) (w 0xdf45f3416d907e 0x3b4086859f0eee 0x1f7c4188bdb15c2 0xee4277883507d2)))))) (q (q (q (q (q (w 0x1e6421c8b3e95c3 0x1f7c41880b11602 0x2b8441b859b07d2 0x20e259fc4ef106a) (w 0x20743cc827b166a 0x196c58082bb178e 0xdf43bb810d03da 0x2b8441b859b167e)) (q (w 0x16fc20787df1062 0x20cc27788351052 0x6ec41f882502da 0x82a570c05d1056) (w 0x26644db4b3f8b72 0xa9459a8999903a 0x28ea4dbc3b904f6 0x26dc15a823717e6))) (q (q (w 0x20e42e8859b0872 0x43431f88370c66 0x26de1be877703da 0x2f660598ad50dbd) (w 0x4340f689b70f32 0xfa41b6837d0eee 0x18324dbc4ef106a 0x182449888770e52)) (q (w 0x1d8c38382eb050a 0x1d8e2df84a114c6 0x1ddc0f6856317b1 0x3c3de876301ee) (w 0x20843ee84c90dbe 0x1744277883507d2 0x18fc41b86331072 0x20b23b1c833020a)))) (q (q (q (w 0x20dc2cd8763129e 0x20d42df89b70c7e 0x26623b1c83309de 0x24742f98237049e) (w 0x1e6421c84990e12 0x166c2e889b70ec6 0x18fc31988371072 0x20a42df83e915c2)) (q (w 0x13bc20783b9106a 0x20fc412816d1066 0x5b602e882b0376 0x253a29cc5390e91) (w 0x8dc48347638b36 0x20ac354816c8eef 0x147c419416d80ba 0x181c26283d69333))) (q (q (w 0x1316105858f0b2a 0x18443b489f717d5 0x173c2ed88390b86 0xeac60149b78756) (w 0x12641bd899895c3 0x16cc50c86de9333 0x20d410e881d03ee 0x108c570899897b3)) (q (w 0x26662d386010c06 0x26dc41c82810f79 0x20a441389990bb6 0xfa402e882b080e) (w 0x207c41f88250376 0x5b440f8bd902da 0x26de26086009333 0x17441586a91331))))) (q (q (q (q (w 0x5b45ec881e8d53 0x182407c89aa9333 0x2f5a4d5c3e10f7a 0x2b863a4852d0df2) (w 0xeac2e1837b1355 0x209c41c8a691066 0x101c31186371052 0x17441586a91332)) (q (w 0x20fc41281bb07d2 0x1282354c16d103e 0x2faa4ccc0f908ee 0x128c38386091776) (w 0x26aa534c43301fa 0x207c0dd83e90b86 0x20fc412837b02da 0x26aa5ebc05d1056))) (q (q (w 0x186c2a3882d0b8a 0x20e42ed89c10c46 0x97c1398bbb17ae 0x1f7c4188a690f32) (w 0xee420786a907d2 0xdec0b6881f0376 0x174415883f104a 0xee4277840e8d53)) (q (w 0x20cc0dd805d107e 0x2f7441a46a98d52 0x1aa4419c827080e 0x1aa60b6881f0376) (w 0x6ec35483ab1065 0x1aa6414816d103e 0x6ec41a821d0445 0x1ef2111c16d103e)))) (q (q (q (w 0x2eec4bb47bd81f2 0x20b42e282ed0f7a 0x209c21883ab07d2 0x88c0dd8829080e) (w 0x5b440f86a9106e 0x174415883f104a 0x5b62e1890880bb 0x17611184dd00b9)) (q (w 0x2a4a0ddc1bd16dd 0x17144854223814e 0x1ef616e83d08d53 0x1df4383857917c1) (w 0x2cea412c5c30942 0x6be0a78547035e 0x173c413ca210939 0xd6a416c6010846))) (q (q (w 0x182429982eb06aa 0x25b426543559262 0x2aca419c3df06b7 0x170c028483f8b82) (w 0x18740dd8a3c92db 0x2a7a4d5c9c10c3e 0x187a534c6090e2e 0xa1c3784a9f836a)) (q (w 0x12c41b685589567 0x2ace55986ee96df 0xf8a367c6cf0615 0x44c4f94bbb8c12) (w 0x27ce25d85968227 0x2f5e1e7802107a5 0x12725ecc04313e1 0xfac23a843301fa)))))))) (q (q (q (q (q (q (q (w 0x2f9e07b871097bb 0x2fae23b80f31249 0xf424a5c4031295 0x81a5f9c0a305be) (w 0x18c06d4c03826a 0x147c2d785fe80c7 0x187a603c5db180b 0x9a43004c09891e)) (q (w 0x302e29285af0bb6 0x2fba606c2e717a5 0xd0c1ea4c0f880e 0x2d941e9434387a6) (w 0x304607c849c96cb 0x132a609c5ad0415 0x2b042654c158a56 0xb1c161852d107e))) (q (q (w 0x11441e84c178ba2 0xb0c1fb8a429833 0x121c60b4c1b8582 0x18645d5861c982f) (w 0x27a62da89e89757 0x29d62d8809914e9 0x307632081110965 0x2e423dec09f0f79)) (q (w 0x67c2944b918a3e 0x28262d78a08983f 0x108624685e10841 0x30861ae835f0c3d) (w 0xcfc1e7858d0bfd 0x12d219dc5b10676 0x91c51f4c238222 0x74c1bf8558848f)))) (q (q (q (w 0x1d2448c8bb0947f 0xb14438837b07e2 0x309661085669763 0xef23dec4050f79) (w 0xf3a613c43113b2 0x11d45d84c298b6a 0x2f44311887d112a 0x21f423b8bb09857)) (q (w 0x1f0c60b88951792 0x21e42e28c2b1122 0x13d444488810b9a 0x1f0e2d484ef09ba) (w 0x1654549821f1079 0x208415f809d13d2 0x20863e1888d09f2 0x172444acbbb0e85))) (q (q (w 0x21d42ce83ef1763 0x16fc16282c31042 0x20863e1888d10f2 0x21d441e809d17fd) (w 0x1d0c2e4859d0b3e 0x2eee1f182bf0c12 0x16fc410887107ea 0x223416282c310f2)) (q (w 0xb145dd47c38f86 0x208616183e910f2 0x21d42778c1b1111 0x1034203887d10e2) (w 0x1b54410888d0816 0xb1416183e30dee 0x1f0e43c87c307d2 0x171444684dd1101))))) (q (q (q (q (w 0x1f0e43c87c30b7e 0x176c28f86250bfd 0x50426748218b5e 0x169c31185cc90eb) (w 0x222620385cc9103 0x2dec2e44bbb8b56 0x114c2d883ce96f7 0x114c313858697ff)) (q (w 0x27c2dc820c982f 0x30ae17082c89837 0xf72616c2e70591 0x4d460d4c2f8c12) (w 0x27c59c4c3183ee 0x30d62db820c9867 0x123c5ba4c3783ee 0x30e609a8c3696eb))) (q (q (w 0x30ee459800b0dc5 0x1b8a61ec09b0dc5 0x7e41044c3f812a 0x75c4ca4c41826a) (w 0x28bc0798a36932b 0x9c43ce4a378866 0x31162e889609887 0x2e1e0c0825f170d)) (q (w 0x311e043808f000d 0x298232fc4310cbd 0x8ac0c04c499382 0x67630185ff033a) (w 0x279a625c63b0421 0x17ca4f3c5d1049e 0x101405c4c4d849a 0x3dc2504c4f809a)))) (q (q (q (w 0x149c2634c5186fa 0x162c13586008a4f 0xdac2a54c538b0a 0x163c5ac41bf837e) (w 0xae456d8b5306d7 0x15a62ac28d0c6a 0x2ddc40040578672 0x46427f84eb0fe2)) (q (w 0x10e41248a3a8673 0x7dc3e286d896ef 0x316627a87f098af 0x2eca62dc4dd1001) (w 0xbb42674c5d8516 0x317e08e81190b8a 0x102c5e44c6198b6 0x318e20387469793))) (q (q (w 0x21fa632c52d0999 0x220a053c5b9014e 0x11b4598487f8136 0x1ee2441c5bf0c42) (w 0x25fc1f04c6788ee 0x1fc427d880c92ff 0x4642668c5f0a5a 0x2dec62f4c69823a)) (q (w 0x317e2ca820c96f7 0x1fc255ec135157a 0x14fc5304c6b89f2 0x14ac236861e98db) (w 0x31c641f8c5a98df 0x46608e811918c9 0x31962e884750c19 0x310251cc4311471)))))) (q (q (q (q (q (w 0x2bf2620c5b704aa 0x2fc43368a451222 0x80412787948cdb 0x45c08d80830132) (w 0x2bf662b87e10b46 0x2bf43f8840513d1 0xf4a5f8c7f50d42 0x16ac2038c7393d6)) (q (w 0x247462b87e10b46 0x31ca63ac6a115fa 0x315c3f085a30b6a 0x31ce3508afd123a) (w 0x277a63bc28d13b5 0x17243a18c798c12 0x1a4c23982eb07ea 0x1ff421c80930ce2))) (q (q (w 0x17cc19b8c730806 0x80463a88110be2 0x1fa408b80050002 0x247435087f5100a) (w 0x16041d48bf10762 0x47462b87e10b46 0x138440040018236 0x168c3dc8477129e)) (q (w 0x2dea002cc570fc2 0x143fe409387ea 0x1b6402180b90806 0x315c3f0821f0fba) (w 0x1608286a115fa 0x2f3c05c801b0db1 0x4140028811080e 0x91412787e50f2a)))) (q (q (q (w 0x1fd43508afd0002 0x168c2c083a917e2 0x46c08e8c570fc2 0x1629585528003) (w 0x31c219bc5b507ad 0x86c3f0467188ea 0x13dc3ee47e998ae 0x18bc5dd48058fd2)) (q (w 0x20143f285d11032 0x24e0498c6a900b 0x87c3ee84e11002 0x2bf662b87e10b46) (w 0x1fd400088051022 0x313c04e86d88003 0xfd43fe87f10222 0x1f743f285c907e6))) (q (q (w 0x1f842d1821f043a 0x43a287f518ae 0x201663087f08db3 0x2044000871909ea) (w 0x174433840018db2 0x7ec10c46718ece 0x1e5423b896e8db3 0x44408287fd0f72)) (q (w 0x2dee62b87e101da 0x93c046843d14ed 0x1f842d181170236 0x13dc4084a7798ae) (w 0x2d4c15c4bcf95fa 0x173c2e88819051a 0xf125a9c807022a 0x47408d8b530e7a))))) (q (q (q (q (w 0x1e5462b87e10b46 0x160433843c594ee 0xf1431788190ba2 0xeac08e811b0862) (w 0x2bf440884ef101a 0x2dec62b87e10b46 0x5c3fe43c58002 0xf165e787dd078a)) (q (w 0x20441e283ed18b1 0x1f72000c00115fa 0xf163f284f70436 0x1f8457e88110002) (w 0x28d44ca400198ae 0x201c08a89e3020a 0x19c610e87e4822b 0x116c1e0808d0f29))) (q (q (w 0x315c3f085a50846 0x180c11b8200900f 0x17243a785af0cca 0x1f842d281170236) (w 0x440a85cf18ae 0x315c3f083ef011a 0x19c63208670946b 0x47408d873d146a)) (q (w 0x201c62b87e10b4a 0x440a83ab07de 0x1f941358114900f 0x1f8410f821d0fba) (w 0x1024542411598ae 0x1e543388114946b 0x1f840008815100e 0x319c442411598ae)))) (q (q (q (w 0x2b9a338c7fd1022 0x18243384807885e 0x172208ac811022a 0xfbc62b87e10b4a) (w 0x276440881150e86 0x1f842d2881107de 0x2f443fe411598ae 0x1a9c4e18a2f0ce3)) (q (w 0x9ac3ca808d0402 0xeac08b811b046e 0x45e62b87e10b4a 0x11dc0768aa90571) (w 0xdec24c84a308ea 0x2f4420687fd0fe2 0x20345f786030846 0x45e2d3811709de))) (q (q (w 0x206438c811918b5 0x46c2e785db0b02 0x315c3f085a5023a 0x103438b88048233) (w 0x203408c81170e0e 0x4541d58bef09de 0x1f841e28001102a 0x242a08bc11518ae)) (q (w 0x26643dc411988ea 0xdec08c86090e0e 0x1fa43ee84ff0fe2 0x1ff43f28819101a) (w 0x18e431d86230c6e 0x440a8115022e 0x4541f58670822f 0x45608b8001102a))))))) (q (q (q (q (q (q (w 0x1c7a08bc58d07ad 0xdec63484a10e1e 0x1fc4400829d07e2 0x1f7427f84eb0672) (w 0x11d462b87e10436 0x2fbc40c880d0fca 0x101c3fe888109de 0x205408a87f517a2)) (q (w 0x150c56e40018002 0x4661ae84b6822b 0x24a08dc32d0885 0x204410f87dd0b3e) (w 0x200462b87e10002 0x204410f87dd09c2 0x662b87e10002 0x164c4ef8af112fd))) (q (q (w 0x24e23a83f30432 0x16fc40885c518b5 0x2e2000c7f90002 0xb1c25c411d8086) (w 0xce61a38c1e853b 0x302a1e2c5a71729 0x189463644438c52 0x19c604f8c3c8973)) (q (w 0xcea38cc6311115 0x16bc5c8433b867a 0x1e5622589268e3f 0x279a3dcc5db156d) (w 0x16c455f47dd8b46 0x1476281851c8fc3 0x15ca3f2c5bf13a1 0x18cc33645738ade)))) (q (q (q (w 0x44e32081128cdb 0x31523f4c5c514d1 0x16943f747f1820a 0x1fd62d08b7e8fdf) (w 0xd523fcc3fd17d1 0x170c4bf43558906 0x20062cd89e48ffb 0x157a402c4751049)) (q (w 0x16fc049455f8c52 0xe9c18b83a48127 0xe9e110805c874b 0x31923dcc6230f71) (w 0x16743f2480d8b86 0x6be14981ae8fcb 0x2b823fac43b0fe9 0x168c59a481188ea))) (q (q (w 0xd561b88354902b 0xebc6238a890779 0xc241ba836f006a 0xd6000808f060e) (w 0x2066212842f0629 0x194a412cacb0779 0x189c50146538002 0x222e22d879c910b)) (q (w 0x2382493c09b0df9 0x132a4bfc5bf0b8a 0xea450249d185da 0x1d0c30483dd060e) (w 0x165a4ecc74d0dae 0xffc25749df8bb6 0xbbc1f14397872e 0x2796013814687ff))))) (q (q (q (q (w 0x279e2e48bbd0945 0x122e34e87030915 0x25c421d86a30779 0x26c5da4703923a) (w 0x100c08880b8940b 0x29de1be89e694d3 0xce2542c439120d 0xb9c263802509e6)) (q (w 0x4cc1038b5104ca 0x2a2604f85b90086 0xc94164846907ad 0x3cc3fc4ab78632) (w 0x11ec23b88ca957f 0x1f2c23a87da9597 0x165455b4acb9596 0x16e409a820d0246))) (q (q (w 0x98c1328a89013e 0x2cc2544c09f1806 0xff44004ab787e6 0x1e9c464889b0872) (w 0x1dcc07d87929003 0x3cc07b877095c3 0x14345634ae195c2 0x291c3bf4ac789b2)) (q (w 0x2b9e1bd83811146 0x2bc61f983fd1135 0x2bf61c0837d1149 0x2cc63c4800b0ea1) (w 0x280a08cc1190965 0x257c4854b358c46 0x2d4e21883eb0932 0xf041df82d5075d)))) (q (q (q (w 0xebe00085ed0a2a 0x68e0d181a90ab1 0x20fa0d4c14d1675 0x2ae4309496392c6) (w 0x175c23e860c9573 0x11f424189ae96f7 0x16441eb4b7f8002 0xcb424e45858b0a)) (q (w 0x40294b918942 0x14de000853680a7 0x195a003c001000d 0x434b46578002) (w 0x1ae000806a8d2f 0x1a521e3c001078d 0x434846958002 0x21de00088768d23))) (q (q (w 0x9fa114c0010451 0x44d7427f8002 0x2e560008c00935f 0x2972000c001188d) (w 0x13dc47b45758aea 0x2ed627788c694bb 0x101c4634a5d94ba 0x2f3e27988f6977b)) (q (w 0xe0c29d874914b9 0x26bc37287270396 0x2e442a8834d0d3a 0x6943e185050942) (w 0x72e5eb82c8834b 0x231a1c1c4fd11ed 0xe0c29dc8a707e2 0x154627088e08707)))))) (q (q (q (q (w 0x1b961c1869d97c6 0x1ae414f81a509ee 0x1a9c35086090e1e 0x184c48980f90d3e) (w 0x11ec30885d913a6 0x13dc02e41a58502 0x22d2350c21b0d3f 0x26342a846a7880e)) (q (w 0x5340b246b9979e 0x2f8c3c688e1008e 0x1ae40e08bcf03a6 0x1740d28201024e) (w 0x15ac10e86a10436 0x3e423d85750c22 0x2544dd41a58502 0x33606680e88d73))) (q (q (w 0x33408d80870185 0xc5434986770dfe 0x12742508b91069a 0xe0c1f088c68187) (w 0x244c4fb821d0d3a 0x30a066c28108f6 0x19f4385821d0dca 0x141407c87c3019a)) (q (w 0x17644e989090c26 0x694140847b0c22 0x33610d805c8187 0x22b2061c6a10186) (w 0x22fa074c5c7177a 0x170c06688c709d6 0x30e06185bb0b82 0x59208dc4f5113d)))) (q (w 0xdec47b41a5808e 0xe0e27c84f3114e 0xe0c25084f90a75 0x1c3c10e80cd0d42) (w 0x3e423d80c30eda 0x187 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(2,1657456062096048208),(3,1842008532686258180),(5,1053962173398220933),(6,10470064156),(11,1843241),(26,254448167103716380867745762744999826039796781508010005),(32,62871559003799854209179781),(40,292188911588520834529724375060),(41,3166850113202627131669033295454382120826470417),(43,9887945740058838016004),(46,1376296),(49,66498963782546637051822213),(51,73752444949314401467441285),(52,17181909217),(53,389300641935232441916208542080817074249745),(69,1148554810553467073),(73,7748727289404285895216090713956439),(80,846776247090651269),(83,959366238378991749),(94,16711950529),(95,9445872513900345000133),(96,846786653983331405525146026057),(97,4685909879624235917343),(99,102265387180181),(102,11274821685),(107,38388006850642805409619997),(109,8117549265122437005452),(112,66498963705999737239085196),(115,139654620700759),(116,136903760986196),(137,9335106467317849276561),(138,631425893486041697988612956322),(139,9261364524271848161428),(140,9445746396616225054880),(141,136904633532488),(142,972870438983204997),(148,9408979016953409847456),(150,1315079681447600132),(159,810742502202318980),(163,1324083581899038726),(164,1324114368627269638),(168,126455515512999),(171,108203214751035348977262601),(173,102763306749625409194074141),(182,14093884498192559169598),(194,14020088509750529368109),(206,5192923331761572821935160869372066),(209,1657386790648406055),(210,792726454291169425),(212,1148544911525953705),(215,1153061707843117231),(220,77380661380303427791585442),(221,16040476847),(223,131957436235919),(229,73752592536779443454648482),(230,11990861078954968186946),(242,8892384591956164354210),(250,1801471740275482642),(257,77380661434353220322762914),(259,103366241058964),(264,77380587377131808972079252),(273,117110136520837),(276,63140865388218693927560816063139905564),(280,9224471039423299616946),(282,1126004373065261210),(291,114852565098911132782436397),(301,8633927506343123763357),(302,9335106447525834768546),(303,9335106447525364908189),(319,4259615214973086965939501976721855834537443372),(324,140204444418241),(328,3547423),(332,38388006895679902000398401),(334,26643054691),(351,1081411),(356,13221773444),(357,13355991172),(358,14161297540),(359,1859716),(363,1459208065542299652),(364,1459212463857246212),(380,12027736546106405347334),(382,13826064583),(383,15436726471),(391,1135011022027219100),(394,15053020595190753755202),(396,13758644356),(399,13892862084),(402,14698168452),(404,119860593524899),(411,990909030104334484),(412,138554573168781),(413,9445872495206566863053),(417,9002984002601856114836),(426,124826276857160326758129737),(428,9445818439365111021737),(429,12654997919800834670662),(437,1153059506269577376),(449,1116985624374288465),(459,77380144799411771899814089),(466,1080987069898621072),(467,11275280449),(471,254429624301702274937451924252168560452883342262697990),(475,279807697917618074278758318112),(479,12544200349672429617172),(482,1148557009912430780),(483,1842030525603495980),(486,604181540181999570305777287332),(488,990910679573102740),(492,1148557009912430812),(495,1540282755513507910),(498,1153060608667254972),(511,103367511405016791359496199),(512,140754200305877),(520,309519165997544756919897989124),(523,126035018123768025208995866),(528,9408852908469007302810),(545,140204712665261),(568,314472436869243447634991497248),(581,2555846082366163931527589801771038),(595,12618036868861905264713),(604,1148557009375518910),(609,9003002018649834168468),(610,626471412470925673997687627924),(653,1639371844329504812),(654,37480722203628425615786028),(659,9003029034199143522468),(660,1135039063399170220),(667,314470321470415540720478142508),(668,59489889687644416874026913983208407078),(670,13503584176538181550126),(677,1080995317645164718),(680,136350784225382),(687,631425893596731169630125015202),(697,4612231004565740871740),(698,1720444882952634419),(704,126035018231867610875183154),(706,1022438075987951764),(707,9445881522748330311893),(755,1144052860663316666),(770,1098984424098644125),(772,3383639),(777,1720444884026638398),(778,1589840494832894014),(779,945894393560854486646461612094),(801,15237474527328661594185),(809,22972247214609227875139588),(810,277331515939624790701357154348),(811,1787965337157812228),(812,93394131665628081068408852),(813,77380144839928223009882272),(814,1126034062429536443),(815,1032479775975951629076266516540),(816,314471832406338143370275766292),(817,1153027620096827559),(818,3547445),(819,14020097521899197530204),(821,3350799),(822,77077913385024565716205728),(823,3547409),(824,12147925076),(825,3252501),(826,3318037),(828,3547421),(829,1130537662727880868),(831,9445872506202152796324),(832,14056855885013754445856),(834,3350817),(835,3350821),(836,3252519),(837,3285287),(838,3350823),(839,3547433),(840,1751958533056086060),(842,1783483730447679532),(843,1819512527466643500),(844,136901815607460),(847,2039848),(848,16710639669),(849,114852565098911131373248581),(850,136901345706132),(851,1121528263174127700),(852,12618036868861905264725),(853,15237582626915804233790),(854,117268165960611931365933084),(855,3219773),(857,3350845),(858,1925252),(860,136349979156600),(864,3547457),(865,3252549),(866,106389936675054051691593757),(867,3285319),(870,14942340130748496445506),(871,15200513477489243766792),(872,2793801),(873,2576145825245727513670405222178824),(874,3481929),(875,3514697),(876,12752216230),(877,1081451),(878,14610298737421724516418),(879,11275370536),(880,13422854216),(881,14228160596),(884,3481969),(885,309521886043754414385807376404),(887,134153036538020),(888,1053947328648847525),(890,774711505958707349),(892,3514711),(894,12885983296),(897,1032479776197398126353701290061),(898,16912515196),(903,3514721),(904,106389641527148872540094481),(906,16107208816),(907,3383655),(908,9408924968811891458255),(909,3449191),(910,3481959),(911,1153060609002537147),(916,14610325770565971460142),(917,15436120166),(920,9408979012007419617453),(922,17046732926),(923,7084401004151520624668),(925,936835043887792261),(926,124826092412252981700476978),(927,15033466976),(928,12080676916),(931,972894631594852533),(932,103366958043230825345597513),(936,9664757776),(937,136901815607429),(939,14093884496544566927422),(940,1081430),(945,4612231010613457510473),(946,1153060604975915181),(954,38386973832974677473402909),(955,6973441285742484226136),(958,314473646569853334957396074527),(970,1153060609002791125),(976,77078356106882334745444512),(988,9408979025203169960124),(990,120960574890165),(993,67),(994,12148162693),(1006,14020097521897922011165),(1008,633902378470284644474674446456),(1010,544986138285875220),(1012,15237506057473855512646),(1013,7707850503867137802206320746463292),(1014,1117012568181407864),(1015,37782732284096247601995805),(1016,9408893443612687483037),(1018,114860497212358231730036813),(1020,299617157098894243277373513760),(1022,115465033918161135642280023),(1024,5111662443288506612881889172095008),(1026,314466089676631058707153944607),(1027,106389641527145573804253216),(1030,14093884498193632993367),(1032,314470925933356879280844906558),(1034,314474553264218049226603929629),(1036,123314344747336099095494722),(1040,140204713058524),(1041,77380587633871627382128813),(1042,2352987321590326626501989864341512),(1043,2576168112700238546999185020272672),(1046,23386847573716867638675983199865405436332635308064),(1049,292187098531859830809100476486),(1055,14093884496544566927454),(1068,954873080286224471),(1081,8486403092793753395252),(1082,13208620922791908884550),(1083,8052963399303364421297108674953220),(1085,8855473082259450224692),(1087,139100369002629),(1088,140204713124056),(1089,5172633490888915223061776657211474),(1090,1148557009174143198),(1091,810733703222796349),(1092,140754200461525),(1093,9335065932722111774748),(1095,102763306749625409193877524),(1097,2535588431865492539137347690135584),(1098,13909376504717382402118),(1099,12618126954048994869335),(1153,77380661294719091952861344),(1154,123159530381401),(1155,4686036011202275639356),(1156,14093884498194169839678),(1157,12618104422856315822165),(1158,240188780625143527393370308625),(1159,7708157486397560813708492415868996),(1160,9408893426020367302818),(1161,1720444882952806462),(1162,572023678968700959),(1163,13023932792477925957714),(1164,2810185),(1165,1481735960357691462),(1166,3416445),(1167,3121505),(1168,115457101795695841719935038),(1169,1153061708313116883),(1170,292183169190877665041144496160),(1171,105565264191552),(1172,1540282755513507891),(1173,309521885637935051961304080413),(1174,33249260465046087939964966),(1175,7707952018577025806112528507043900),(1176,3383679),(1177,3137917),(1178,314474553190408551085338230815),(1179,3121521),(1180,309521886338996907253506474064),(1181,71334740735372763992096820),(1182,1157564209166024768),(1183,1157562001754161216),(1184,119305065365576),(1185,119305065463880),(1186,977380080823631924),(1187,1724945185656176728),(1188,9408979022452780179644),(1189,1013430876733325493),(1190,810713908456620072),(1191,4464634540025644245065),(1192,1157565308677881920),(1193,1157562001888608320),(1194,2271904730338006202848682145497134),(1195,106113677393950),(1196,19608202266205466020106811986078670880),(1197,9445881522748867182780),(1198,1148557007965921461),(1199,2892119),(1200,2576168112700718175857000131002400),(1201,2576168111189302646921681460396064),(1202,77077323035185857238147232),(1203,815249400364507176),(1204,119303454752840),(1205,1157494381789249600),(1206,314471832295657679477908611092),(1207,309514329740854972839673200669),(1208,3416405),(1209,2892117),(1210,103668968123693699798007840),(1211,2393564522011669832017055712854048),(1212,1967626490880917485956264448360480),(1213,139104932864216),(1214,3449173),(1215,136354877857879),(1216,846776247359185044),(1217,103064505213886385210654752),(1218,977386678698704960),(1219,1144033610820223048),(1220,119303454654494),(1221,9445881522748867313852),(1223,9408979022453115945148),(1224,106113676853276),(1225,81919253839900),(1226,8633945523490613698722),(1227,977380083239551028),(1228,106389051190802268360810527),(1229,900801844728102964),(1230,3137905),(1231,136905640345652),(1232,1153060609002799292),(1233,139104663568468),(1234,139104663273524),(1235,1143996227424780340),(1236,1080945831702069300),(1237,77380661348778229594685602),(1238,129201140080725),(1239,262470492037476332793191841836),(1240,139104663568436),(1241,5192923329947815094563755007525026),(1242,134153036538004),(1243,9445872513900344737957),(1244,9445881489758954578080),(1245,16644079736),(1246,119305065381960),(1247,139100368904340),(1248,1148546560659128482),(1249,3514709),(1250,810736450055700532),(1251,954851638131720256),(1252,88517129191488),(1253,88521222914112),(1254,88521222914078),(1255,3449209),(1256,108203214782563297027350601),(1258,1148557008301629628),(1259,9445872513899808129203),(1260,4204022622071227701916505867201507861409112134),(1261,9445818439365110866080),(1262,1081374),(1263,9408979022453182972082),(1264,77379886400860856299815057),(1265,1153060605781213341),(1266,1324083581899038729),(1267,299617157098822182934153920544),(1268,972894631594893460),(1269,14020520860264573075516),(1270,1153027619291521184),(1271,9482747966750613733440),(1272,972865490979455109),(1273,1126034062765080754),(1274,12101951369863938777158),(1275,3449175),(1276,115759001083088888255889478),(1277,3449161),(1278,240188780625112002195844497416),(1279,240188176162202194881391362056),(1280,240188780625112002195978715144),(1281,1153061709319880926),(1282,972877036052947077),(1283,99136086609457797950636040),(1284,1153060609606951100),(1285,1860038329056813126),(1286,262470492258846274375257702404),(1287,2576175530970856381356046513578004),(1288,15385147574505182036028),(1289,13023964333070359429180),(1290,2535603292888472287334577115463712),(1291,6493974569610130817105),(1292,1098981675319574661),(1293,99136086609457797950652424),(1294,103367843486943064869191750),(1295,1098977826827305021),(1296,13023973340269748404286),(1297,1153061709319749822),(1298,15827743316089871466576),(1299,14130642861308592717904),(1300,3121495),(1301,262470492037476336092465086468),(1302,14094442980832451674206),(1303,102762273731957281459183645),(1304,14020097521899197399100),(1305,2535588435190149223542019976560672),(1306,1013420428419661972),(1307,240188780625134525140777033757),(1308,841837009926003066741935742996),(1309,2535603292888472296343975930331168),(1310,1148555905367113890),(1311,13577312605486161862673),(1312,2535603292888287801877792377241620),(1313,99136086609457797950652484),(1314,8633945525140149616802),(1315,8633945523490613641361),(1316,3023201),(1317,279807093454708266964170965024),(1318,1148555359906414687),(1319,1157562001888608368),(1320,1098977826827509908),(1321,99438428704291852191825940),(1322,7379346209959079190600),(1323,900799097895395409),(1324,66497856775238581375606917),(1325,39881383643391652943156546327947608200),(1327,1153061709118554305),(1328,1153061709319880894),(1329,29319919509905216216023072),(1330,9003002017000365129861),(1331,990910679572709509),(1332,1013427027099943048),(1333,869298093987987519),(1334,810701263603138593),(1335,123314603042287727034376258),(1336,105564391260213),(1337,77380661366775035649687714),(1338,1139529467276443805),(1339,2454463750953551322596588447334417),(1340,1153061709117513823),(1341,114852565098911132782338093),(1342,106389051217826615441072201),(1343,12654903335411828588624),(1344,1589822351414583366),(1345,202317723689008),(1346,38388007003771790816673821),(1347,1121506819476553876),(1348,1008923427472842921),(1349,96718234826099057001496593),(1350,7084252354570109820981),(1351,810701265616691252),(1352,314466089898014509989328732192),(1353,99517748904069),(1354,314473646569925403547489656873),(1355,9150454357554480742416),(1356,37783433260371048564957213),(1357,2576175540340474259280834415018016),(1358,13208400242012121096262),(1359,9445881505702812721327),(1360,633896029395861152452834492561),(1361,841837009925958029095454613524),(1362,77380587633871624093474994),(1363,140754200232117),(1364,106115690905630),(1365,633902377769060657947357741201),(1366,92368708640808),(1367,2535603292888140214412753074626580),(1368,314474552157359355011298205716),(1369,73753108942018619788140721),(1370,136900472864808),(1371,36574359997414817386913874),(1372,38387564232372776082063408),(1373,314474553264290115618882584624),(1374,626471412655406639277560635540),(1375,2454463750954141640928243824713757),(1376,3137895),(1377,136904298897601),(1378,16443228326),(1379,631419243840446821342454792354),(1380,633897844481704544924962390160),(1381,17046446175),(1382,15975096563157124284424),(1383,136351589900408),(1384,5172593872878760172897590335242388),(1385,981897982156210240),(1386,62870636594536924620849285),(1387,869298644079460476),(1388,96718751334932020552007711),(1389,8633945525139679756445),(1390,9335106449725394895010),(1391,1099008066618425413),(1392,85771571437601),(1393,12618036865563303231561),(1394,1148557008100139198),(1395,495234353247934537439352987729),(1396,17181909208),(1397,12654862791468833603592),(1398,115457101795695840444506143),(1399,864760953819553856),(1400,109959283744857),(1401,12618104425605497544774),(1402,886468435639836381607833034825),(1403,35062649212482430412857364),(1404,38388006895680449608409117),(1405,136902083477568),(1406,1080973868241920017),(1407,77379886400854259230048413),(1408,77380144839928221734797469),(1409,13208422764408774385734),(1410,114852565098911130903347229),(1411,138555176222792),(1412,77380587521266241387438240),(1413,139654687866952),(1414,138555176222832),(1415,14130629332913497563162),(1416,1711506404651393084),(1417,126455716839591),(1418,1035932379846680744),(1419,972888031169323141),(1420,623996742056093833370596147360),(1421,1148555359906676929),(1422,131407143223474),(1423,9445881521098727104690),(1424,38388006855147505152696351),(1425,103366241058973),(1426,9445602264932722991264),(1427,1711436585663029340),(1428,77380144839928223479644320),(1429,14020088509750529458235),(1430,127006345150639),(1431,14020088509750529450013),(1432,981897982155816976),(1433,1697908742471475270),(1434,1148557009912447198),(1435,9408924967160811790498),(1436,139101174407316),(1437,140200686010534),(1438,4686036011202409857086),(1439,959370086871089300),(1440,1099002567047020653),(1441,8855473099851636269140),(1442,1080973869248733255),(1443,4612231001816760033300),(1444,139101174407332),(1445,66526762426453),(1446,42208019213274065421904328707453198356),(1447,9445881516150925017278),(1448,124806717800596),(1449,37783285731459403904360528),(1450,9003029029250066129060),(1451,99135496273110094796341256),(1452,1153027619425738912),(1453,5172638446277990141194655717916862),(1454,9372026932528314458153),(1455,954832946366963796),(1456,103366240927877),(1457,14093884496542821785631),(1458,5111771402567281864138860839272596),(1459,1153060609606910140),(1460,11946737727),(1461,8855337954475728314409),(1462,1855549574849921112),(1463,7464483874264993666006132504510512),(1464,1153061709319389359),(1465,299617157098894250423796498480),(1466,9445881522748665897167),(1467,2535603292888472296341775363342365),(1468,12618104422856248696905),(1469,14093884494345342246999),(1470,77380661434358721370620077),(1471,2576128491667288936085707345477676),(1472,15053047628335000698926),(1473,119860593524822),(1474,1153027620096835759),(1475,5132053815798301307210009802981533),(1476,77077913385040509440196770),(1477,77077913385045457242562722),(1478,117110941851805),(1479,299616551934913580621376389151),(1481,2576175539736011340464119670374431),(1482,309054892208587513470924364779992073607717573655773228),(1483,9408965499558397796542),(1484,140753260757118),(1485,134153036538019),(1486,7822068058931142991945),(1487,125731864331660682236395552),(1488,1098984424098521116),(1489,13614134027244725207072),(1490,279807093454717276362448961568),(1491,106691983639995675218427924),(1492,2352999702804366491168061698342932),(1493,77380661420845722727334094),(1494,14093884498194169970782),(1495,140199679352998),(1496,36574359997409869114785862),(1497,104465551450281),(1498,16174219350),(1499,114852565098911132446892085),(1500,106389641527148872808988745),(1501,17181909205),(1502,119311306784854),(1503,16980025501),(1504,106389051217824415410814993),(1505,1098981675319574685),(1506,106115020243101),(1507,1153061705292841120),(1508,140204444647649),(1509,14093884491596093440062),(1510,15436865735),(1512,16980582625),(1513,9335065929974743072916),(1514,972888032578633861),(1516,972870438983278725),(1517,9335137997463043195040),(1518,106390158035979087915786269),(1519,136900472782888),(1520,15237542081323072151634),(1522,309521583406480148304010412061),(1523,106389641527148872540086289),(1525,292183169117072673797705031709),(1526,1148557009173881022),(1527,139104932790465),(1529,8117540287063193264261),(1530,547205164254908450115043344416),(1531,547233272554991255436640575520),(1532,134154714316981),(1533,14295728309),(1534,20771581045703950444968155034079952928),(1535,9335065929974743187652),(1537,103366241099924),(1538,1153060609606951132),(1539,1153061709319905500),(1540,9445881514501254799550),(1542,9335065929974742679685),(1543,139104932765889),(1544,106389051217826615440973855),(1545,1121499673456427156),(1546,13208945181965079560262),(1547,1148557009039925461),(1548,8302007727800557535380),(1549,117110136520868),(1550,9335065933273747882177),(1552,1153061706366836926),(1553,9445746397715736690881),(1554,633902378027517763353822347440),(1555,2535600817613557625174141340106820),(1556,990910679573217476),(1557,13490495650),(1558,14295802018),(1559,124825944730198607066185798),(1560,14295670953),(1561,139102516682933),(1562,99517749035156),(1563,12148048020),(1564,12148088980),(1565,981901280825409620),(1567,116558769856596),(1568,106115422920873),(1569,9334917296341484306460),(1570,2576175540340953888138649525747744),(1572,77380661434355422365843618),(1573,76473745438468247414636692),(1574,114852565098911131373051949),(1575,959377232891216020),(1576,106389051217824415410806801),(1577,9445872506202622533789),(1582,106114818891945),(1583,1098994319703179412),(1585,1121513419298078901),(1591,1153061705090981983),(1595,9445881516148374446240),(1596,15237555593771624357958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507254,get4 s2507254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156229dc37b1571 0x11d4309467786f6 0x1a4e5ec89ba8cfb 0x1a76468800b0e7d) (w 0xc1a372c0070629 0x28aa37fc36f05d6 0x4545f6472786f6 0x164c2c48b40822b)) (q (w 0x274e2c789d6931b 0xf4523805b00f1 0x5bc0bc827493af 0x11cc23786dc94bb) (w 0x2e464e086209573 0x22b25e7c19f00c9 0x2f5e42c889b07f6 0x2745f1c40507a1))) (q (q (w 0x53426c4be985be 0x300610f883097e3 0x2d9e285851116cd 0x13844184c0b91e2) (w 0x307e26e88ed043e 0x108c21883e511e1 0x2b2c0b64c3d8a16 0x24c413d828d11ea)) (q (w 0x16fc1f985c90e86 0x286435a4c478b3e 0x307c42682a10b6e 0x25c5a387ae98ab) (w 0xa7436e4c578106 0x21340fb8c5498b3 0x26c5b04c1f983e 0x14442d9860096c3)))) (q (q (q (w 0x315c4594c558a16 0x12445cc4c57813e 0x1ad262dc3270646 0x31861508b6196c2) (w 0x2ba4632c21f11d9 0x23c43f788a298cf 0x24544768bef09fe 0x1ebc05c809d1166)) (q (w 0x319c4188bd90086 0xa3447a87d31186 0x213460f88dd0552 0xa9e15386b518c2) (w 0x2cf248ac5a70c01 0x204462d4c67890e 0x228c34e88c30756 0x101c206840b1166))) (q (q (w 0x9ec1938323063a 0x23d42968b7298d3 0x16f41f4837f051a 0x2dce63488ed0b3e) (w 0xc8c34e8c471815 0x10244618327063a 0x300427788ec9817 0x318442688e903d2)) (q (w 0x79c5b98b30988f 0x23b46058c011146 0x21341538c4718d2 0xc8c18e81c118c2) (w 0x237415082a9064e 0x174449042a7983e 0x142c28889148553 0x3ec21989e6922b))))) (q (q (q (q (w 0xc8c34e83f90f5e 0x22cc2ce8327063a 0x30f407689e69243 0x21325b9c59d0572) (w 0x2dcc1318c01843e 0xdf42de88b31242 0xc74191869d07fa 0x3ec4f34921864e)) (q (w 0x2e3456b87af0872 0x87c426817b17f6 0x2dce476837d07fa 0x166c4788ad70c01) (w 0x248410f884d16e6 0xc740bd85110d3a 0x16f428583270646 0x994300492191da))) (q (q (w 0x166c2cf88f1109a 0x24825b9c50b0a22 0xa9c27888a3002e 0xc8c0f68b311062) (w 0x1594277831d064e 0x24842db8c009243 0x248641884ef11da 0x2aec5fdc47b0fa5)) (q (w 0x5fc40581c115ce 0x14b42e0863b11e2 0x302e27a862f11ea 0x23b410f8b611099) (w 0xabc00b869d1816 0x20c41938323063a 0x18325b0c92111d2 0x16f429685d117f6)))) (q (q (q (w 0x302e30d88f497f7 0x24c4286851117f6 0x16f41fc85c90e86 0x307e47688b30b3a) (w 0x16bc13584670bfd 0x125460f88f116ce 0x142c193831d0a22 0x30f600b88d0983f)) (q (w 0x248447482a7183e 0x186a60fcb611062 0x3002623c50d0a22 0x2d9e4188b6704ca) (w 0x2fee3a1893117f5 0x2e0a600c0171061 0x1a745fd85c907e6 0x23d45b388f11802))) (q (q (w 0x307c2da8b73188e 0xc8c18e88ed0b7a 0x248447482a7064e 0x13d45734b6796c2) (w 0x70446184751576 0x26ba405c17f1016 0x202c5b34ae78a2e 0x2484474852d0b82)) (q (w 0x1ce2405c831187a 0x19dc1bd83f1144a 0x1ce427a88a28e73 0xc8c18e869d08ea) (w 0x5c5fdc423064e 0x144428585ff0a5a 0x202c4788b830b52 0xc9c191831d0382)))))) (q (q (q (q (q (w 0x2d8449088e91062 0x14445b08c0b16ce 0x186a405c2a70a1a 0x54410c49218c5e) (w 0x2d9e31d891496c3 0x2452600c1f716c1 0x302e0bd88f115ae 0x11460fc09d14d1)) (q (w 0x2b3601d8acc987b 0x144428684910c41 0xc9c1918c470c6a 0x16645b942a7854e) (w 0x2dce04e80b88b33 0x1ad44d680431166 0x31862e483e9188f 0x114c634c9ad1165))) (q (q (w 0x1ba42ac838111a2 0x17fc1568c610e96 0x7042cc85af0c02 0x79c598850b0a22) (w 0x170418e83270646 0x7a447488f10a5a 0xab615388f51016 0x167c4598c331099)) (q (w 0x311c1f485c90b3a 0xe042ac8733139e 0xab415986410d3a 0xc8c0f38b310382) (w 0x14b42e0831d064e 0x7a447482a711ea 0x2fea156c8f11016 0x16662d288b308a6)))) (q (q (q (w 0x1a7445184750e71 0xc8c18e845309fe 0x142c2ff8423064e 0x1ce62d388c30a22) (w 0x23427f8af71145 0x142c2ff84231166 0x1ebc605884d0a22 0x18ec4618b6704d6)) (q (w 0x23c415688ed0b4e 0x7042cc87391016 0x23a415388f50a5a 0x144428585ff03d2) (w 0x18ec4618c0b109a 0x23c415688ed0b4e 0xbb418342ad9016 0x1ce627c880a8b33))) (q (q (w 0xfa41fe8c2311a1 0x11b439989cf0b92 0xe841bf8abb0ab2 0x23b42cd87391146) (w 0x79c59881c109ee 0x170418e83270646 0x7a447482ad0a5a 0x1cce15388f51016)) (q (w 0xa9c47a8c471015 0xace1f487330566 0xe0455d84751705 0x23b439cc6470d3a) (w 0x79c59881c10566 0x170418e83270646 0x23a415388f50a5a 0x1ccc156880b03d2))))) (q (q (q (q (w 0x22cc3238a888567 0x168c2d088ed109a 0x1ce45984b678b36 0x170418e83270646) (w 0x228a39cc8e90a5a 0x1ba42ac837f09f2 0x1ce447685c90e96 0xc7419383231662)) (q (w 0x23d4474852d0b82 0x79c0e082b316ce 0xab4153880b03d2 0x137446e42a78e66) (w 0x2b5c62a42ad854e 0x92159c8f102f6 0xab4632473385ce 0xa9c46e84e11062))) (q (q (w 0x7dc3e286b4854f 0x172153c2a7109a 0x174458242ad802e 0x181a39cc23715ae) (w 0xacc32085b308ce 0xc9c18e851111e2 0x16e445942b38a16 0x14441d483ab0b2e)) (q (w 0x11dc3e9480b8a1e 0x2cc61d388ec95af 0x2fc25b3c21d1099 0x219a287c50f0a1a) (w 0x21fc35a4bf1843a 0x302e10e884d17f7 0x9da611c0f90fa5 0x3156104820d012e)))) (q (q (q (w 0x1242630c17f02ea 0x14e2191c3270646 0xc8c30c453985da 0x319624a850d0a22) (w 0x219c4768c0b0ca1 0x31942b281ef092a 0x13dc0bd82a702ea 0x5d4632856503de)) (q (w 0x17ba2b2c17b054e 0x3182632c5d30856 0x87442681f70b6e 0x5844338c0b10ce) (w 0x159446882ad054e 0x302e27b82ac8acb 0x13dc0f7c4ef03dd 0x5ec0ba856511da))) (q (q (w 0x5d40f74565854e 0x7be27b82a702f6 0x21340fb8c1b18d1 0x23b41d3821d02c2) (w 0x23d4153886703de 0x1c5c29c41618aca 0xf1c39641ef8c12 0x230c17688a2854f)) (q (w 0x14c44d745398812 0x10c41f5849c8acb 0x31ae2e885f08e5b 0x2742636c09f0415) (w 0x258c38385770e2e 0x14b42e0837b0942 0xfc4512496388ea 0x2742512c47506f6))))))) (q (q (q (q (q (q (w 0x27dc38d87490afa 0x170423a880d0ed2 0x31ce21c87ae98e3 0x119a63ac4ef11d1) (w 0x24542ff826b1776 0xc7428888f10b4e 0x13dc156850b064e 0x23d41468920863b)) (q (w 0x230a193c50d0a22 0x245627a88a318e2 0x137446e83270a5a 0x13dc15688d118ea) (w 0x2454468431d863a 0x14b431d88f10c8e 0xc7446e862f11ea 0x126218ec4dd18ea))) (q (q (w 0xdec1f8832788ea 0x24861f88962922b 0x25e24b1c4f71061 0x262c13d846d046e) (w 0x14343118a61166a 0x219c4b181cf0a16 0x13d4451837b063a 0x1eba59ac5a918ea)) (q (w 0x8dc1248c130dea 0x3004630827b12f2 0x5d410d884d03ee 0x258c0e7815302f6) (w 0x228c1bd831d10ce 0x16a426e8c7509ea 0xf420bdcb3511e2 0x1ebc176809913ea)))) (q (q (q (w 0x10c421c88c31166 0x27ec38784a30846 0x304a35dc6bb0d7e 0x21343d781f7012e) (w 0xa7c10d82370492 0x18842e5827b0d76 0x23c40bd846d1732 0x73c2868511166a)) (q (w 0xdec18e886712c6 0x182c63a84f51146 0x230a0bdc4dd11ba 0x13d4451817b07e2) (w 0x5ee18e88671846 0x228c46e89211185 0x5ec47a8c7509ea 0xc744338c2309ba))) (q (q (w 0x17044fc883e82f7 0x1aee1bb855a863b 0x1da42be871b13a1 0x14b42e0883f063a) (w 0xab446846bf85da 0x5ee4b1815302f6 0x1bd6286851114bd 0x1d8a490c01f027d)) (q (w 0x31cc483476388ea 0x5ec476823704c6 0x1c86348872092c7 0x20fa4bcc5350d29) (w 0x18d437a49f58ba2 0x297e28788dc8deb 0x2c6a59ac0831871 0x1c0a288c50d0a22))))) (q (q (q (q (w 0x315c4764b1b8756 0x6c1e84b9982f6 0x1ad405388b28037 0x7dc0bd88ed135a) (w 0x297a4d6c2ad014f 0x31a229cc2e90a72 0x311c0bd88ed0806 0x8744338111055a)) (q (w 0x5ec47689ad109a 0x41c13b49ad91a2 0x10c09980b9040e 0x22cc2ce8bb094bf) (w 0x16fc1f484030a72 0x7dc405817b11da 0x21fc04d8a5e8a73 0x5d415685390d6a))) (q (q (w 0x234437a88d102fe 0x213229cc9ad11ea 0x5ec476853917e2 0x26b447a88d10dea) (w 0x181415945399186 0x17a42d982651866 0x258c53542b383ee 0x5ec4768161167a)) (q (w 0x15dc26646f58a72 0xc2a468c52d107e 0x1b1445949ad8076 0x1ebc5f480f30d8b) (w 0xaec325826b0bf6 0x14e424a8161056a 0x1e222fdc17b11da 0x14e4076810d0e22)))) (q (q (q (w 0x1e242fd86b48f13 0x23c22fdc7d30a9a 0x228a35ac5670c7e 0x1d24474878989fa) (w 0xba428788dd1796 0x1b12287c913143a 0x1d342dc87af0e1e 0x17244da80ed020a)) (q (w 0x166c5cc89630dea 0xfcc2df82b311e2 0x14e423a817b11da 0x219c05383a68567) (w 0x23d40bd88ed0566 0x15dc4e888a2814f 0x11d441f852d0bf6 0x24c438b821d10ce))) (q (q (w 0x17243a6870f0e86 0x23d41f985bf0b3e 0x20c427088dd0a72 0x23b4053884d043e) (w 0x26462742b382f6 0x1d8c21888a31166 0x8dc13c88f1120e 0x5d415d82b50c7e)) (q (w 0x14e41f9816102fe 0x237410e886711ea 0x213410f883109c2 0x23a40bd88ed014e) (w 0x1f7435a41758566 0x41425087af06da 0xacc474817501da 0x11d40b0850b0a1a)))))) (q (q (q (q (q (w 0x1d1448e821d10ce 0x167c2e4874d0e1e 0xfcc2df80a7109a 0x5ec476853911ea) (w 0x58413d850e82c3 0x20c43a186091262 0x21342cf821f0b92 0x23b41f985bf014e)) (q (w 0x14e447a847502f6 0x219c0bd8b30814f 0x18243a4878882c3 0x139c2e488dd0e86) (w 0x2fec47886510b36 0xfcc2df81f71016 0x316c56b817b11da 0x14e424a80a70c16))) (q (q (w 0x23b44338b6702c2 0xc8c288416182f6 0x29c29c849502c2 0xd2c2ac40a79186) (w 0x14542ad416186ae 0x7d439e41758fea 0x5ae283850902d6 0x239a0bdc2651885)) (q (w 0x14310417f8aa6 0x70c0c28228800b 0x74c2ad41f58ab6 0xace00587408453) (w 0x21544278627180d 0x1b92191c84710a6 0xaf216ac2d505d6 0x1e72285c2650c82)))) (q (q (q (w 0x1eda286c86d177e 0x28b415c450f977e 0x141c39e45118c06 0x43c3b945398a12) (w 0x142e088850a8bf7 0x131a35ac5d915d9 0x87c42346c58a4a 0x1436286883a8deb)) (q (w 0x17662ec82250c21 0x1e2617582ed18b1 0x2984624828d0fcd 0x1f9c4e047af814e) (w 0x1a523e9c0a7051a 0x1b723fac1c90386 0x256a405c43b0856 0x222c43048318b5e))) (q (q (w 0x211c4ae88d6909b 0x2574287486791b2 0x222e59c88548a1f 0x1edc47d81051601) (w 0x2402451c0a71036 0x116c3d6488b9116 0xbbc16a48b3919e 0xeac1f182d585a6)) (q (w 0x237623f88c3810e 0x29bc18a83330ab5 0x23b61468ae491d3 0x862478c64111b1) (w 0x1fc447ac1230242 0x21b446b87b5051a 0x21824adc0a71202 0x21ba4aec6290c4e))))) (q (q (q (q (w 0x2b92478c95d11e2 0x18724aec7c11552 0xd441f14963851a 0x143c4ae885486a3) (w 0x11d421987d90a1a 0x87c5a5846d08ee 0x1cfc286c423074e 0x211c3e287e5002e)) (q (w 0x1f92287c017043e 0x7dc423450d8a1a 0x143410f80170a1e 0x7dc54987048a1b) (w 0x2dd4159450f90a6 0xc8c427844708ae 0x29c42388550c4e 0x20ec2ed89628567))) (q (q (w 0x2ce4430432390aa 0x5c1d388d7108e 0x25762868083043e 0xc8a516cb390f81) (w 0x28b442a883b0c52 0x11dc23a87d9074e 0x11b4286808312ba 0x842191c21f1696)) (q (w 0x206c46c886f0222 0x2b4415c450d91e2 0x156a4aec0a70222 0x173c30c4a2d839e) (w 0x1436286885494bf 0x602488c0a71221 0x29c12f4181814e 0x96e053825a84bf)))) (q (q (q (w 0x2b6a522c0a71489 0x29c3d04a93814e 0x2b5e0538afe8f43 0x1bc232dc0a70cb5) (w 0x29c4e046f1814e 0x2b6e0538b289383 0x97256ec0a715b9 0x29c101425d814e)) (q (w 0x2a860538aa08407 0x2782005c0a70015 0x29c55549e1814e 0x26ce05389b29557) (w 0x2e22523c0a7148d 0x29c5684ae5814e 0x157e053855e95a3 0x19b20f2c0a703c9))) (q (q (w 0x29c5c5466d814e 0x2bfe0538bda95db 0x2c02094c0a70251 0x29c4d54b01814e) (w 0x44e05381129357 0x1fc2559c0a71565 0x29c0ce47f1814e 0x2ca60538c48833b)) (q (w 0x2e1a4cac0a71329 0x29c5c84b31814e 0x275e05389d696cf 0xc8a053c0a70229) (w 0x23ba08ac1530bd2 0x1f4c5ad4b27964e 0x19b43ea4b5b90c6 0x213a5bac207023e)))))))) (q (q (q (q (q (q (q (w 0xae45ba8b878c66 0x60c5658b5b1552 0xbe436586af04a6 0x1254041846d07c6) (w 0x8dc23a847308ee 0x57401580728d5f 0x4040c281890062 0x19cc358868304a6)) (q (w 0x1abc00180910cea 0x175407680cf03ea 0x2c6c25185f90b9e 0xcac1698333066a) (w 0x11dc10f85c70756 0x1a3c00a83bb1696 0x1d1448e874f0cde 0x1d3438787430c12))) (q (q (w 0x16742e4874b0dd2 0x1ca001c5bf07de 0x59c0c2818d00da 0x62c096402b84a6) (w 0x7440c2851a8063 0x59c0d1851a80db 0xc4036815d0292 0x128c080802b0bf2)) (q (w 0x1cf418183050baa 0x1c042808107c6 0x1a3c23b821f0756 0x1d0c304874f0cde) (w 0x1d2c374874d0e1e 0x1a1c33580151456 0xc5434286b30d1a 0x1b343918ab9053a)))) (q (q (q (w 0x1d1448e8b270006 0x16fc1f783230b92 0x11bc2ce81150776 0x54c3e18b4b08e6) (w 0x2c9c0018a2b07fe 0x1d143a1891d0c12 0xeec00a83230b92 0xfbc2df859d0756)) (q (w 0x11bc23981150f86 0x309a001c1531696 0xc19180078b3a 0x54c1f785bf0756) (w 0x7dc3e2873e8007 0x5c018c8470057 0x2cdc30287b680db 0x87c036407383ee))) (q (q (w 0x2912001c00300db 0x4444ae82bb036a 0x16dc50f40858c6a 0x212c29c85f703e6) (w 0x24743a185030a12 0x2b8c51540918e8a 0x128c06785f8822b 0x1f0c08a832b0666)) (q (w 0x10c45a5846f08e6 0x24741d58007002a 0x1c3c3a186090e8a 0xfbc2ce85c90e9a) (w 0x1f0c08a40cf8b7e 0x16dc0394115802a 0x1f045ba881b11f6 0x17e407682370f7e))))) (q (q (q (q (w 0xcac19984a303ea 0x1c3c37480cf022a 0x1d2c048891d0c12 0x17243a287430e9a) (w 0xeac1918431000e 0x87c1f785bf0b3a 0x11dc001808308da 0x2d2c237847508e6)) (q (w 0x1ea2001c06d02a6 0x187a003c1050222 0x196a036cad1010a 0x2b8c4c240738c92) (w 0xab443040858172 0x54c5a587c108ee 0x33e21887e48123 0x7dc5a386050f51))) (q (q (w 0x24410f88470b6e 0x54c1568003019e 0x2460e082b48007 0xc8a067c00b0e81) (w 0x54c1d381530006 0x4b634886ac8007 0x96c0a4c1bb16cd 0x834103858304da)) (q (w 0x23643d481f7012e 0x21820aec7ff108e 0x270430e416790ce 0x2a405684b28313) (w 0x1cc44d5811f041a 0x62e0fb85b30c4e 0x234a025c04b0621 0x26520c6c6350c66)))) (q (q (q (w 0x7d64b182bb0bc6 0x2442129c1211675 0xaec15e829d84c2 0xc1648882b88607) (w 0xc0c0eb81df148a 0x203c14681f48607 0x279c403872683eb 0x17243a6870f0582)) (q (w 0x26342fc43238b3a 0x4d42db8237041a 0xef416883359806 0x17243a28971123a) (w 0x300c1308ae487ff 0xaf40ef89108a73 0xcc18545f78572 0x1a1400082d50202))) (q (q (w 0x1f0c0ba88e91456 0xce043808d002a 0x1f520bac00300b9 0x18740c6866b88ee) (w 0x834130858f1222 0x203c09a85b71806 0x47c61a467388da 0x144c00246758246)) (q (w 0x83426382a50b1e 0x4d42db8c0316a2 0xc8c07684970606 0x1ba41de82d1002a) (w 0x17243a2874b12e2 0x16741d5847308de 0x19d423683ef0b7e 0x44403640058106)))))) (q (q (q (q (q (w 0xffc46b406d8c6a 0x16fc2ce83ab000a 0x20c33a806d07de 0x14e4339400588da) (w 0x20c2368675000a 0x19ac0c681f4800b 0x213c04687b1020a 0x2aa415d406d88da)) (q (w 0x1efc0468793020a 0x234003418d88ee 0x6345e381f5938a 0x14036863303d2) (w 0x2aa415a406d82ea 0x24743ec80330382 0x1d2c374874d0dae 0xef400a832301da))) (q (q (w 0xeac2e4874512e2 0x6362df83ef0b3a 0x26bc34281c70201 0x6142ea8333062a) (w 0x1f0c01985f30bf2 0x1ba43a686d7123a 0xef400a83230e96 0xeac2e4874512e2)) (q (w 0x2342df83ef0b3a 0x1efc0c682370fb2 0xef400a8323092e 0x11bc2e4874512e2) (w 0x16741d5847708e6 0x5d400283ef0b7e 0x173c4b1401580da 0x1d1411b891d0be6)))) (q (q (q (w 0x211c31a85c90bee 0x16fc2ce88530fc6 0x1f32019c46d07de 0x122a080c5f70c6a) (w 0x17e420a833306a2 0x247430483bd0be6 0x17243a2874312e2 0x40411b87c30b7e)) (q (w 0x1f641d5859d07de 0x10440ff85f88203 0x247430483bd1186 0x17243a2874312e2) (w 0xfbc2df859d0756 0x256c23f8485011e 0xcc04687c30202 0x14036801503ea))) (q (q (w 0x48c129400582ea 0x1cd2002c005002b 0x145654033826e 0x215446e87da80db) (w 0x44451a88ab066a 0xef4168806d11b2 0x1d0c4b8891d0c12 0x1448085c90e8a)) (q (w 0x16fc2ce83ab0106 0x1f940ba87c307de 0x1b623b87c0800b 0x28d442d88dd0f81) (w 0x1d0c304886110ae 0x20ec046879d1396 0x25c41de82d1066a 0x17243a2891d0756))))) (q (q (q (q (w 0x21b404185bf07de 0x1b42ce8003103e 0x23b2002c7e5000a 0x2652080c00508da) (w 0x265415d418584b2 0x9a412c818d9222 0x2652129c6290bee 0xc8e15e82b9050e)) (q (w 0x96456e899513d9 0xffe08883358646 0x105656588f111b2 0xc08088391036) (w 0x122e0368101800a 0x1f9c2d982031369 0x1f4c30e44978106 0x1e74426883104e6))) (q (q (w 0x11b424b883b011a 0x23c443787e50bb6 0x16080848b000a 0x1efa080c0590049) (w 0x125e23b848b843a 0x5d229cc2450bf1 0x1f9404186739872 0x1423b848b0d07)) (q (w 0x1a1607f87908917 0x1c12343c21d10a9 0x1384424468f8016 0x4561f783ab022a) (w 0x17e451a8107110d 0x45416983331082 0x211c3df848508fe 0xeac4b883bd0d06)))) (q (q (q (w 0x1d1448e87430c12 0x16fc1f7859d0b92 0x1424587e50106 0x5d6002821d02ea) (w 0x28d43ec88dd1151 0x20c04687b5020e 0x25c430483c1077a 0x172442987450e86)) (q (w 0x20dc44888d70d06 0x16741d5848b02ea 0x5d600183ef0b7e 0x122e091811f0419) (w 0x1e4a0a4c5db0291 0x11c05c46ad939a 0x1ac612f88308d5f 0x125c10e85e90565))) (q (q (w 0xace00281750d06 0x15642aa832b0a39 0x1f0c087877903a6 0x25c41de874b0dd2) (w 0x16fc15985c90e8a 0x12141f7859d0756 0x14ac2f487bf08fe 0x288c4e08183110a)) (q (w 0x1424b88470c4e 0x1a0c3f1846d02ea 0x2104169811482eb 0x121423f8175146a) (w 0xc40e88470f7e 0x1f940418683092e 0x25c41de87430c12 0x16fc00285c90e8a))))))) (q (q (q (q (q (q (w 0x8741f7859d0756 0x143418687000a 0x4560a4825c800b 0x1f620bac1350ddd) (w 0x10c42198793177e 0xc0a159c00508ee 0x4cc39f432b8c6a 0x1bbc137811488ff)) (q (w 0x57421e88d70b66 0xc41587ff08fe 0x7dc159800508da 0xc4b38798822b) (w 0x27045d9415d83ee 0x1f9c0fb826d0e6e 0x270412d898084db 0xbb4395426f8526))) (q (q (w 0xf8c12d80a10dc2 0x9bc10c814b029a 0x182433a809703ee 0x41c51a85c90e86) (w 0x16fc2ce83ab012e 0x26c00640a187de 0x10f40ae80a11872 0x1c12050c115000a)) (q (w 0x2840c5850f0136 0x14211846d022a 0x95c133818c8143 0x1ac208ac6350bee) (w 0x284547415d8c4e 0x9be2708872831b 0x207451a881d07c6 0x182408380030756)))) (q (q (q (w 0x10f43cd85c90e86 0x16fc2ce83ef108e 0xace0508005031a 0x1e6c15980950e81) (w 0xace0508005087a 0x176c30e829302b9 0x16bc0ce415d8c4e 0x189c30e847f8526)) (q (w 0xacc42984858bb6 0x2843f1818d108e 0x286002842308da 0x272a0c6c27d135d) (w 0x13b446642b3843a 0xf8c17782f7113a 0x1cfc0078a2a892f 0x1cfa287c30110fa))) (q (q (w 0x20ac287840f17b2 0x125c00083c30f52 0x171c1d583b9062a 0x18243a2897110fa) (w 0x10ec15985c90e86 0xc41584130142 0x14218843d0f52 0xd442df83ef0b3a)) (q (w 0xeac2e487430c12 0xace2ce83ef0b7e 0x1f021a8c21d10c1 0x5409444139322) (w 0x104c3ec87c1092f 0x11dc0028433043a 0xd42209c0a10566 0x235c050846d11da))))) (q (q (q (q (w 0x452159c2b30826 0x207a08ac28d11ea 0xd463ef87990fe2 0x104e08881070f39) (w 0x214287c4e110c5 0x12541d58043012a 0xfbc3a186090dfa 0x16fc2ce81150b92)) (q (w 0x104c001835107de 0xc3c0ef8a3c810b 0xa3419189630576 0x1e5c3ce81158c6a) (w 0x2840fe85e9010a 0x104c001835108da 0x1f9c0ae40858566 0x2144ad88ed0f3a))) (q (q (w 0x1254002842308da 0x216050821d0566 0x11b443687e70909 0x14042843d0846) (w 0x28410e82b30222 0x20dc476881e86a3 0x205c08a886c890b 0x288c3f3847e822b)) (q (w 0x4542ed862711da 0x108c2368003090a 0x28406582b303fa 0xd440028085087a) (w 0x5d2042c0a1043a 0x45613180a18b6e 0x20e442a80971871 0x1421e87b70006)))) (q (q (q (w 0x2f6439a4175810a 0x138447242b3930e 0xeac1f78ae306a3 0xacc2e487430c12) (w 0xfbc2df859d0216 0x10c446c80031072 0x214002843d0f6e 0x1410e886e800b)) (q (w 0x21ba002c08502ea 0x1cd20bac81b082a 0x20e4002890110fe 0x5d434380850006) (w 0x1448080031072 0x1242002cb4b010a 0x2165118a6106ce 0x1dea0bac44f15a5))) (q (q (w 0x3b408184a10702 0x1056005800c8567 0x105a23fcc39108d 0x13843e744178ba6) (w 0xa340ef82ba890b 0x1494032451d8c6a 0x6022aac0250a46 0xbb41a845f7850e)) (q (w 0x19d6298855886a3 0x862341c14d0431 0x121c3df46878b26 0xa2c2fb46b1800a) (w 0x1ace29a860e8bef 0x2772365c5770ead 0x1424386730136 0x19ce5a586b11696)))))) (q (q (q (q (q (w 0x1212358c6491601 0x121c1d586ef95c6 0x142e487430c12 0x1c8e2df83ef0b3a) (w 0x1f1c4c48b1713b9 0x10f435687930e46 0x1c9e002848708ea 0x17243a186090ddd)) (q (w 0x307410e87c08ddf 0x1c9c3ec87231312 0x11d423686730846 0x1bba391c005090e) (w 0x1ab451a87c70b7e 0x1c8c3f28083011a 0x19cc1f7859d0756 0x1f34002848708ea))) (q (q (w 0x16002848708ea 0x172339cadd0571 0x202a002c003000a 0xef4043808f0cae) (w 0x145a546ad8786 0xbb457583dc800b 0x1eac0828afe8ddf 0x236c13d86828e47)) (q (w 0x1c5c49889d10c1e 0x14242df85c90e86 0x2a0a341c5070a0a 0x8dc05040918122) (w 0x212c28485030be2 0x1cc627088da8e4f 0x1f4239bc3e305ee 0x1d0c498860d090e)))) (q (q (q (w 0xfbc2df859d0b92 0x1f7e00285050a12 0x5040a684cd11b5 0x1cc2403c5070a0a) (w 0x141c28285bf13a2 0x1cc60018005105e 0x1b1c0a384cd05f1 0x1c9c47742f98d16)) (q (w 0x2043f284230316 0x233c39882f902d6 0x1c5c3e883e308ee 0x1d0c48e85810c12) (w 0x16741d585c90e8a 0xc4c28483ef0b7e 0x20bc283850502d2 0x212c3ef88f30006))) (q (q (w 0x1cda040c46d000a 0x172404087430c12 0xfbc2df859d0756 0x2d2c0028003105e) (w 0x239c13d80908103 0x42c47986b10c1e 0x10c443288cf1676 0x17bc3d68237048a)) (q (w 0x2024281815b0be2 0x2282048c5050a12 0x57451a88f30d06 0x202446788b3020e) (w 0x11dc3e841698f5a 0x20c046816902d7 0x1c5c403809111de 0x16040f98003105e))))) (q (q (q (q (w 0x1d2c37485070a12 0x25c448e87431262 0xfbc04085c90e8a 0x141d5859d0b7e) (w 0x1c5c398416988da 0xfbc2ce85c90e86 0x189c257418b8b7e 0x154c243836d11e6)) (q (w 0x13f420488e70fa2 0x233c23685050a06 0x5a43f2842302d6 0x1c5c403809111de) (w 0x16040f98003105e 0x1d2c37485070a12 0x25c448e87431262 0xfbc04085c90e8a))) (q (q (w 0x22841d5859d0b7e 0xe5a580050316 0x2a4a002c45b02b9 0x2061918ad703ae) (w 0x1a944094091820a 0x214a0aec11f0fc6 0x13dc428416997a2 0x15620c5c00302d7)) (q (w 0x64c4e042f99492 0x62a189c21902ca 0x2c8447e43e3966a 0xfbe4dd87d710fe) (w 0x10263c98bdd0f99 0xb6e1c782db0621 0x16b410582630f81 0x1db4308450983ee)))) (q (q (q (w 0x864485827b0df2 0x96c436814b0ba2 0x82c2e189bf04c6 0x3cc5c9458183ee) (w 0x6ac0c7812c8be3 0x1a0e07987be825b 0x32c131826d10dd 0x1a2e62e8a4484db)) (q (w 0xeac5ee8433174d 0x17441248aae8d8f 0x1cc604d89ba8e4f 0x1cd239bc0031872) (w 0xa4c38289dd1642 0x96c099814b0432 0x2efc5e1815d0d4a 0xeac2d681f7012e))) (q (q (w 0x1a3a12dc7370006 0x1b1c393869d0c72 0xc9418c831f0b9a 0xeac04d80ad001a) (w 0x1cdc1f18c390b5a 0xa5447a468f84b6 0x1a3c14ac17702fa 0x1cd2347c60b052e)) (q (w 0x7dc04d80ab0626 0x4bc4e04205840a 0x8143a986990e6a 0x1b82102c1f70432) (w 0x1c1427f843d15ee 0x26c352c00d0e56 0x8140a6814b04ba 0x96c34783e31872))))))))) (q (q (q (q (q (q (q (q (w 0x277c35247278e6e 0x1d4c39a82cf059a 0x7dc102814d0e4e 0x96c3478c390b5a) (w 0x2202102c3e30e6e 0x206c5cd8277015a 0x30e4102817102fa 0x96c39b85ad052e)) (q (w 0x45443542058d1e 0x121c2c041158006 0x574105850904da 0x45404b85ad03ee) (w 0x23fa08ac2050006 0x17cc0a585d11676 0x204c0fb8237148a 0x81c09989ba84b7))) (q (q (w 0x223c4e1875f04b6 0x1cc459c88fd087a 0xeac001886b0f66 0x9b64938c3884b7) (w 0x294452285f71765 0x14262d681f71826 0x1a922c0c1f70d15 0x1d4c0568bef09d6)) (q (w 0x96c13685090b02 0xa9405685cc84db 0x1f9c24588f51736 0x45412d85ad04da) (w 0x4560c583e3040a 0x1be438e876d11a1 0x10cc028418b8dee 0x253427b8736840b)))) (q (q (q (w 0x54c001811507da 0x2d241f7886a822b 0x2ebc47f425b826a 0x28412e814b04b6) (w 0x13dc0fb881311fa 0x96e1d580030b42 0x13dc136c4f9114d 0xc12d82a587da)) (q (w 0xf8e26e884884b7 0x96c0b543ef907e 0x249208ac003022a 0x12da12dc47701f2) (w 0x15142b3439d873a 0xd5417586ce8a13 0x16062968b028a8b 0x142e62089950a15))) (q (q (w 0x2492345c2711645 0xad2347c0b901da 0x25cc48a46a58212 0x237c21989148d9f) (w 0x1c9e47287ab119a 0x81c0fc812f0301 0xbcc531412f8416 0x18bc472420b86e6)) (q (w 0x1454573473790c6 0x1e6c135883a8ea7 0x20608580808fa3 0x1f7e246848f0fd9) (w 0x1f964698bc911f5 0x170c24182f31065 0xeac59087d6900f 0x24b2405c00311fa))))) (q (q (q (q (w 0xdc42a786ad004e 0x17cc1dd83070612 0xbb412285a5176e 0x1b54379891d12e2) (w 0x9e1d58ae30dee 0x594030819301c5 0x133c295814116ce 0xbb42e7857713a2)) (q (w 0x14bc298818c8613 0x3d40e98a3f053e 0xb4401280590f1a 0x9c21583c3031b) (w 0xc2458d8a7b0be6 0x25434984ab0952 0x1ba40ad87b3020e 0x1b044b8891d0e3a))) (q (q (w 0x4dc37d86f30dee 0xeac4dd8ae30086 0x914409888d0b4a 0x18c43eb88f7022a) (w 0x138400188e112fe 0x23fc27c8003114e 0x13dc00188fd1016 0xc261f6826c853f)) (q (w 0xa7e00182a5053d 0x1f5c12d84e712fd 0x235421883eb0756 0xa5c00188fd0ca2) (w 0x15c451d429f853e 0x12a612d80f9054b 0x11d45188a291215 0x12a623b84a88957)))) (q (q (q (w 0x26ba356c4771821 0x2464485482f835a 0x195c40c8ab90dfe 0x10bc043808f0002) (w 0xa7e27b829e8dff 0x227240cc4eb0f9d 0x20fc2a8483189fe 0x121c48586f90eda)) (q (w 0x39c47f85d10fae 0x21ac324863511ee 0x1e72419c00311aa 0x25c40ad841317b2) (w 0x121c2e1890b0de6 0x18b437e87c110de 0x104e1d586470816 0x20fc426c4eb1199))) (q (q (w 0x121c48586f90eda 0x236446985c30ba2 0x21843e6862f0c8a 0x13d444e44138826) (w 0x454209883290af 0x20ce09b81648827 0x23f2209c29f0825 0xa7c0018413127e)) (q (w 0x219e11b8a6a8827 0x24743b685f31212 0x7a407686f30df2 0x11d432589251216) (w 0xeac30585c30ba2 0x10c443584950b4a 0x79c020487d91fa 0xdb41bd878d114e)))))) (q (q (q (q (q (w 0x2d4c3d980ed01ee 0x1f5c23b8beb124a 0x23f421883ab1376 0x23fc319800311ee) (w 0x21ac08a841310fa 0x1a4a020c003053e 0x1ecc207887d820a 0x1f5c23b8a3709da)) (q (w 0x25fc24a83ab0772 0xa7c43581150082 0x146a020c4130006 0x242411e81ab0e42) (w 0x17cc2f78c4d101a 0x1be448e8b1b0eda 0x10c42d2890b0de6 0x21bc08a84750ba2))) (q (q (w 0x21b424a864d0a9a 0x216a390c413053e 0x20c076837b150e 0xeac028892516a6) (w 0x21b42d2806d0862 0x29fc3a4487f90d2 0x21fc08a488586f6 0x104390862b0826)) (q (w 0x79c56a462b853e 0x10c3d8878b0e43 0x23407680f706da 0x24945a987d50e2a) (w 0x10c42d283ab00a2 0x18bc08a88fb08ea 0x10c390487f8c8a 0x1e8c370877f0e43)))) (q (q (q (w 0xdb41bd8381150e 0x2d4c041808d01da 0xeac5658051124a 0x1baa447c4310b4a) (w 0xeac2e8880d0a9e 0x223c43f48918862 0x104315862f022a 0x224424c487f8826)) (q (w 0x1b9c4b889310e12 0x223e21883ab0782 0x41438285cb17b1 0x1bcc4b88a2f0f6a) (w 0x18ac08a83ab1216 0x21fc4b584750082 0x104e2098003053e 0x1d241adc57706b5))) (q (q (w 0x14b423a86bf05da 0x18ae23a888e8b97 0x170c2e284eb0e6d 0x10614f80410826) (w 0x1041f6800304d9 0x21fe27f885a8827 0x104c43f86471061 0xa7c02083eb07da)) (q (w 0xf0c123818c8083 0x1b044b8891d0dd2 0x1bcc37b843b0856 0x9c5718af70df6) (w 0x91444685a50756 0x9e0018a990f66 0x12940c6c06101b5 0x186c30c89c1091a))))) (q (q (q (q (w 0x25fc29589d0848f 0x9c2e78577048e 0x41c04a8bd90e3a 0x1fbc57187b30dee) (w 0x23dc09b84e111c2 0x204c08a83ab09e6 0xc4dd80430fae 0x235447e804104da)) (q (w 0x21ac001880b11fe 0x12a43eb40278006 0x45412285a50756 0x9c00188fd0862) (w 0x25b2013c00310d6 0x1ac43d9808d087a 0x1f5c24388130b4a 0x44463b800311fe))) (q (q (w 0x9b604887b2848f 0xa7e40985d11532 0x1e34517837d1305 0x3b4082810d0f66) (w 0x1f5c23b8c770827 0x2354218829f11fe 0x91e00183ab048e 0xc12384fd114d)) (q (w 0x6a4247854a848f 0x7ec4b1861b0353 0xa3428e8279147a 0x8dc0468ab111fe) (w 0x20419187b3061e 0x20647e881303fa 0x77c1508a3d0c39 0x2060888080853f)))) (q (q (q (w 0xa861e089730931 0x2061d5808111a9 0x1f5c23b8a3704d9 0x91c04088130756) (w 0xc47e8041022a 0xe4c25b4027804e 0xc18480268083 0xa7c0fd81a8804f)) (q (w 0x9a040ca3d0c36 0x2a4c15e402789ee 0x49c10041a9820a 0xbdc17986e4848f) (w 0x40c1be878c84db 0x21ac07c8693100a 0x281a14fc8a70c7e 0x2382252c08314a6))) (q (q (w 0x1be4270876d1796 0x1f5c243828116f2 0x39c47f886b11ee 0xc31386410c7a) (w 0xa5c14f864e8953 0x1ecc30583b9081e 0x23541d58475146e 0xa7c43e886a853f)) (q (w 0x11d43eb8a370f66 0x12a420788d50756 0xa7e1dc8003114e 0x1c1c30487490aa1) (w 0xdec3eb84771332 0x23fc4b5862511ee 0xeac25488d5053e 0x45400188a70bd2))))))) (q (q (q (q (q (q (w 0x6b413f429f804e 0x1db40758613069e 0xcb437d86f90522 0xeac402825b1216) (w 0xa0407c847108ea 0xe042ac427f8b86 0xd3e29187ec865b 0x2f2a14fc4f9053d)) (q (w 0x156a254c2ed13f2 0x11d446a45518dd2 0x17a4435896b0c82 0x30c120827e8c9f) (w 0xc34014830684ff 0xc4c4c540298dfe 0x270410982170a4a 0x4dc24388ff1446))) (q (q (w 0x204c4dd87d70086 0x9c14f846d0b5e 0x14b430b42138006 0x12341a743138502) (w 0x176c00285ff091e 0x13cc47b831311fe 0x1ecc4a1845b05da 0x204c041808d0172)) (q (w 0x138447088d50b5e 0xa045e540058006 0x27043ef8a228627 0x148c292831311fe) (w 0xb44279867f11ee 0xeac02883c30846 0x1db437989711026 0x1eca1a7c90b0df2)))) (q (q (q (w 0xd3c0468005020e 0x1bdc37c871d0eda 0x13844bf88e11216 0x26ec3eb8043026e) (w 0x84c00188d50b4a 0x16013829f022a 0x235400283ff10d5 0xc14f8813004e)) (q (w 0x29bc0d083c6800b 0x23dc292877d0302 0x26841f285cf0bbe 0x16bc409888d0c06) (w 0x8dc120823917ea 0x3e4061828108e2 0x4541d585c30fae 0x84c002829f004e))) (q (q (w 0x10c41942398006 0x2ca40a589bb036a 0xd3e409827304be 0x149422789c10109) (w 0x16bc1a7898b0c06 0x1eca1a7c8130bb6 0x23fc3eb834f146e 0x9c08a83ab0472)) (q (w 0x1424a8003053e 0xe0c24d42138426 0x1f5c4b884770e12 0x1ecc0768a2f0866) (w 0x204c1d58091066a 0x454002821310d6 0x1614f8003004e 0x23fa109c4231751))))) (q (q (q (q (w 0x11b4243823991da 0xd3e2fb82b6853f 0x23641c1c4870f99 0x1401386390c46) (w 0xa04254884c88b7 0xeac27f87cd113a 0x17a449f88d90b86 0x18e4311863711a6)) (q (w 0x116e22d8005004e 0x1422d86231595 0x3fc3884471804e 0x1f1c2e588188953) (w 0x1f541d584ff0cff 0x9c31b845b0b86 0x116c0ff80c3000a 0xeec0144693822a))) (q (q (w 0x2a1c42d837b122a 0x1a4c434879d0566 0x1bdc30486d50e0e 0x1431b863b1216) (w 0x1f0c238845b004e 0x45404680830b86 0x18dc13f87d48053 0x116c3e18027000a)) (q (w 0xeac33f427f822a 0xdcc41742b38b86 0x1ad412080eb0c26 0x3e40618281100a) (w 0x13fc15940eb8b86 0x1f0c002827f01d6 0x116c0288425085e 0x1be43b686fb0522)))) (q (q (q (w 0x16942e184711216 0x218a014c029022a 0x13fc42d85cb09d6 0x18ec1d5802910d2) (w 0x116c01380050c6e 0xbe425440298b86 0x298a075c38103a6 0x11c43ed80f906a2)) (q (w 0x293c27f88ab06f6 0xa422d85e912a6 0x9e00280270c46 0x12014cbd11199) (w 0xd6c1ee424189ee 0x170c29682ed063a 0x5d6231817484ff 0x26ca159c4f3101d))) (q (q (w 0x137446643518362 0xeee26e87aa86b7 0x116e3d184e90f55 0x2492231c5c317c1) (w 0x108c3bf847181ee 0x1fcc3e389b313c2 0xae40d88bef081a 0x116c13589e3020a)) (q (w 0x116e23a85c30b4e 0x12a627188030e45 0x314c26382d11049 0x1e1c29284230076) (w 0x27842fb89b306f6 0x1bc426e880311be 0xae40d884a9050e 0xeec13589e3020a)))))) (q (q (q (q (q (w 0x23422d85a70b4a 0xd6c27b8bdf0756 0x3dc109445b97a2 0x6c43bf89b30f8e) (w 0x278c08282b913c2 0x1e8a109c7f304d6 0x2fbc2068213040a 0x169c2e185a50756)) (q (w 0x137446f421388ea 0xeac36783c089c7 0x1dac289855089d7 0x13ac211851107ca) (w 0x4140e084e306f6 0xeec254826b13c6 0x12a62d384750b86 0x13ac271c4ef09c5))) (q (q (w 0x169410984a90866 0x84c26e80288427 0x29542ac421388b6 0x118c0e089e10e5e) (w 0x14b413589e3020a 0x13d445287f30f46 0x131a22dc47509de 0x17dc378852518a6)) (q (w 0x278c08282b9050e 0x13bc3d8880f04d6 0x25c436a803505a2 0x1d2455a86f30dee) (w 0x11d422d82ed0b96 0x16943e185a70756 0x23410984f70b86 0x314c56f86ee806b)))) (q (q (q (w 0x1f34292803b090e 0xa1c2fb87850de2 0x9ac4f182b913c2 0x1ffc41584a98f52) (w 0x7d45f78bd11286 0x171c1d5808d006a 0x13dc2e181fd0b4e 0xeac22d40358426)) (q (w 0x28bc23186e683eb 0x7d623a83ab03ea 0x4144d9828b0571 0x1ec4407826b13c6) (w 0x1dd4330842309de 0xeac0fa82ed0b96 0x84c2e185a50b4e 0x250c5f741f5806a))) (q (q (w 0x1c254445b8b8e 0x1552254c7ff0b86 0x1cfc15d8a470982 0x2c405681fb13a6) (w 0x50413d82190166 0x134430b842305a2 0x1c743b683c10786 0x1bcc37b86f912e2)) (q (w 0x1ffc2e183ab07ba 0x14b425480cb0706 0x20ac5f784ef11a6 0x7d422d82ed17a2) (w 0x169c1d58213006a 0x2bea01ac5a509ee 0x7d62e183ab0b96 0x7d4109c4dd10c5))))) (q (q (q (q (w 0x173420681f590b6 0x169c01a8bd110c2 0xf0e2218910806b 0x9ac182c1050609) (w 0x1fcc45587a30886 0x286a22dcbef081a 0x1e4437b803b0daa 0x2aa423b89e107ba)) (q (w 0x171417684ef11f6 0x41415c84dd11ca 0x206c3db88d904d6 0x23422d83ab1072) (w 0x151c30d44a997a2 0x1eac3cb8add1222 0x14462ed826904d6 0x13741dd88030609))) (q (q (w 0x169c288898b0a4a 0x24440918230860b 0x176c082844f0572 0x106451142319292) (w 0x8c43cb84671222 0x1ee44a48443097a 0x8c65e885a71316 0x1e641ddc03b1435)) (q (w 0x43437b87710daa 0x6d423682bb07ba 0x13bc30d8a230f62 0x1ea43cb8add1222) (w 0xbb4118826904d6 0x12a42ed83050b8a 0x116c1d583b917a2 0x227a227c4f7011a)))) (q (q (q (w 0x12a65f7840d09ba 0x106430c855d1755 0x1ee44a484670642 0x12f62ed85a71316) (w 0x186c0da80b10575 0x9a4288cadd1222 0x176c25484c9097a 0x2f4420687f31156)) (q (w 0x116c06583b917de 0x2aa423b87488953 0x108c1e086e70c12 0x41415c81b11366) (w 0x1d222a8c3ab13c6 0x28bc37386091596 0x16941d585510f6e 0x10cc57b45519036))) (q (q (w 0x23942a8826b0f6e 0x12a42d288d909ba 0x12f22a8cbd10b4e 0x15761dc855589ba) (w 0x11b415d80ed0935 0xdec30d8a23036a 0x200c46f8add1222 0x10cc4b8870909ba)) (q (w 0x176c277835b145e 0xc14065855d04d2 0x8c2182cbd10756 0x8c65e884bd0196) (w 0x5413485db0a21 0xee4264823117de 0x113c2548551060a 0xd9c511435b806a)))))))) (q (q (q (q (q (q (w 0x2704227c5db0c36 0x262c30181750a4a 0x1e742ed87e70b4e 0x151c3d744a9811a) (w 0x13440aa8556897b 0x1b5438e86e91436 0x17fc1bd86f70a26 0x11b40ba88690e92)) (q (w 0x288c227852b0a86 0xbb42e285db0c36 0x12f443189c102ab 0x9cc12f8bc910c2) (w 0x1e7427a885b0952 0x207c2d383ab011a 0x6220bac7e709ee 0x1b9c30483dd08da))) (q (q (w 0x180c29284230782 0x176c3f383ab1316 0xa4c0aa41898b8a 0xf720aac7e704be) (w 0x28bc373860900da 0x2f2443081550f3a 0x218c2e282ed0312 0x5d427a885b09ba)) (q (w 0xd41ad881f10de 0x13dc2d383ab0b4a 0x304c2c789b6806b 0x265c132806d840e) (w 0x5562d385c717de 0x99415c8ab30579 0x2fbc0aa8997016a 0x55601a85a70b8e)))) (q (q (q (w 0x213a036c5a700d9 0x5d642488470b96 0x170c27784dd00da 0x21520c4cbd10756) (w 0x21220c4c18900da 0x13bc26e884f0b96 0x99442a88470b86 0xeac5e8818904bf)) (q (w 0x5d62e181748313 0x6042ef81f91549 0x21520fccb9b0eca 0x13bc26e81f902ea) (w 0xeac15c82bd0362 0x2f4405a825f0b4e 0x5540c483ab17de 0x9942aa4155806a))) (q (q (w 0x171c22d89970196 0x6265f7840b0c16 0x7e61dc84dd0461 0xdec3a480ed12e9) (w 0x6d442788490576 0x10cc30d855f0a8e 0x1e6c56e8911151e 0x9ac13287e3108e)) (q (w 0x102c0c481f904d2 0xee40aa85db17de 0x55601a85a70756 0x6265e881f510c1) (w 0x119c19084191755 0x1ee4301806d012e 0x80c26e85db0b4e 0xee45e8818910de))))) (q (q (q (q (w 0x20ec27a84ef0fce 0x13aa01ac03502aa 0x5562d2808d0866 0x11d442d827f0425) (w 0xeac4348953127a 0x18dc31d85e909ea 0x1f1437e4035806a 0x23d4339418983ee)) (q (w 0x84e09c85f683eb 0x8c610c866316c1 0x262c15c81971221 0x65e135810513c6) (w 0x13bc46d85cb11cd 0xeac12fc5c309ba 0xa4e2e289d084e7 0x28bc3738717060a))) (q (q (w 0x10340cb88a10f5a 0x20242d383ab17de 0x219431d85070a0a 0x97c4794197806a) (w 0xeac20681971142 0x65e01a886517de 0x228413981f911e5 0x99431d8bef081a)) (q (w 0xd443281971096 0x65c03488ce832f 0xd601a88650c76 0x15d20cbc5211221) (w 0x4fa0fcc1f316d2 0x65c4c541998332 0x10643f641978972 0x2b744c58949068a)))) (q (q (q (w 0x288c5f6844f0a8e 0x16bc40984431222 0x41421987b284bf 0x137c45342738826) (w 0xc1601a800311c2 0x84608280970421 0xd6e0fb87c51375 0x245c24c440b90a2)) (q (w 0xae40d889b30846 0xdec3d9826b13c6 0x9cc26d88f702aa 0x39c2d788130756) (w 0x102c12f88ff08ea 0xd400188e1060a 0x6c400b88d48363 0xd40018005106a))) (q (q (w 0x1ecc51b87d68363 0x245c48a425f820a 0x1f5a209c5c30756 0x129222dc0350006) (w 0x131c071803b05a2 0x14940c88195152e 0x12962d7826b02e6 0x144c3c681db1661)) (q (w 0x1ba4383855b18a2 0xdec40986f70c12 0x129422d83e10382 0x1ecc2e18005106a) (w 0x238425d85af02aa 0xeac13984130846 0x190446a83050b4a 0x25ac327863f11ee)))))) (q (q (w 0xd400181b10bd2 0x1e3402f80e088b7 0x181c38385dd18a2 0x60c29287d7172a) (w 0xad413d85f7050e 0x108c217842508b6 0x1ecc13585af0826 0x1f0c1d5827302aa)) (w 0x18fc47b864f1026 0xc4b585c311aa 0x6c432083050bd2 0xe1806a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,8120885333),(2,9150346227176985780309),(3,106113677393948),(5,119860593524869),(6,10470064156),(10,17114341539),(11,1843241),(13,8117540287059636330629),(19,9482387620503757709397),(20,1139547610358268000),(21,15033868384),(24,15033172020),(25,139649319477374),(26,9335173945988599160896),(32,77380144799410672119685280),(37,65289669010057028514947217),(40,292188911588520834529724375060),(41,3166850113202627131669033295454382120826470417),(43,9887945740058838016004),(46,1376296),(49,66498963782546637051822213),(51,73752444949314401467441285),(52,17181909217),(53,389300641935232441916208542080817074249745),(54,9445872513346830770324),(57,8892344059559182352544),(64,23386869869015720042167406659651026322534943760546),(66,9445881522747524989118),(69,1148554810553467073),(72,1153027618821652637),(73,7748727289404285895216090713956439),(80,12617949353),(83,77078356138407532741238946),(94,16711950529),(95,9445872513900345000133),(96,846786653983331405525146026057),(97,4685909879624235917343),(99,102265387180181),(102,11274821685),(103,981897982156111924),(107,38388006850642805409619997),(109,8117549265122437005452),(112,5131927506619334525988077184745525),(115,139654620700759),(116,136903760986196),(117,34156213124710337094361105),(128,59243416400319521383055493),(137,1139534413736198289),(138,92914571714612),(139,9261364524271848161428),(140,9445746396616225054880),(141,136904633532488),(142,972870438983204997),(148,1148557006153728160),(150,2251617368972795316747496375877660),(151,73751411787511295856885908),(159,810742502202318980),(163,1324083581899038726),(164,77078356052830892477218978),(168,126455515512999),(171,108203214751035348977262601),(173,102763306749625409194074141),(174,89620130758708),(176,1657386791655301168),(179,67707963033333395198836788),(180,1121520014353989684),(181,98967388880948),(182,14093884498192559169598),(186,39881505382407860018914100467569598516),(189,1139514621720789020),(191,13577884562641187070032),(192,102266259734690),(194,9334921799940844101794),(196,12886384704),(197,103670075036436059306836006),(198,66498963638431448975966341),(203,5192928284428424359698477186777250),(204,851279296895164548),(206,633901773896676362166604251298),(209,1657386790648406055),(210,792726454291169425),(212,9445602257236074447005),(215,1153061707843117231),(216,5192923314529287996514625733173312),(220,77380661380303427791585442),(221,16040476847),(223,131957436235919),(229,73752592536779443454648482),(230,11990861078954968186946),(242,1085473625552068770),(247,1022574139561868918658238586918),(250,9445872482560639352992),(252,1720466325644230707),(257,9445881522745175875746),(258,2393611564639930828154768799801364),(259,103366241058964),(261,279805582297442755877427339296),(264,9445872482560035274909),(265,869299743591014562),(273,117110136520837),(276,13577312604387119996945),(280,77379738826909367880007848),(282,1126004373065261210),(284,9335169516063364726904),(288,761166617048178773),(291,93093376058321316285399060),(297,9408978994411810865312),(301,292183169117072673797705310239),(302,1139514621721690274),(303,41209982773038860835982465129790455861),(310,2150190460839210870385628521054212),(311,7379508370331318935604),(313,337592178876734347968368354343243414577205),(319,314470925933343369032054227017),(324,140204444418241),(328,3547423),(329,13208364209366475923529),(330,17047224483),(332,38388006895679902000398401),(334,9408708777335999340706),(335,76473708544946560393994271),(336,2352999702804366491168061698736148),(338,2535595865248236584062326535585824),(339,1652879341253935148),(340,115457101809206640602046526),(342,1843368),(345,11342733424),(351,1081411),(356,13221773444),(357,13355991172),(358,14161297540),(359,1859716),(362,2150158273491421285300415744196626),(363,1459208065542299652),(364,1459212463857246212),(365,68010047270111171421732997),(380,1589832798251384880),(382,13826064583),(383,15436726471),(385,77380661164108104280064160),(386,76468321622780933717950528),(388,9150346234873634283605),(391,1135011022027219100),(393,115457101755155197461012511),(394,15053020595190753755202),(396,13758644356),(398,2576168111189302633407583976308806),(399,13892862084),(401,9445602263832808669344),(402,14698168452),(403,106390158035981836896362576),(404,119860593524899),(405,77077322904560024413290656),(406,13577312605487772336145),(410,9445872482559229968544),(411,990909030104334484),(412,138554573168781),(413,9445872495206566863053),(417,9002984002601856114836),(423,9445602263833278513314),(424,633901773675207330947912835234),(426,124826276857160326758129737),(428,9445818439365111021737),(429,16644481144),(437,1153059506269577376),(449,1008876141962584151),(459,77380144799411771899814089),(462,77380144799410672119316625),(466,1080987069898621072),(467,11275280449),(471,254429624301702274937451924252168560452883342262697990),(475,279807697917618074278758318112),(477,812122821504678280811744927761),(479,12544200349672429617172),(481,1148557006153965730),(482,1148557009912430780),(483,1842030525603495980),(486,604181540181999570305777287332),(488,990910679573102740),(492,1148557009912430812),(495,1540282755513507910),(497,136901278089268),(498,1153060608667254972),(503,945861452287701431454964367412),(511,9445872500153026683042),(512,140754200305877),(516,871577493258762288747283750942),(517,16643981364),(520,309519165997544756919897989124),(521,2576145823432560167703593066602569),(522,981897982155915292),(523,126035128804232467466305562),(528,9408852908469007302810),(545,140204712665261),(551,1153061709319626942),(561,15237582613719718486098),(568,2393564522011669832017055712534545),(575,1008899235196436532),(578,11342233630),(581,134152566628500),(587,140204712665248),(595,12618036868861905264713),(597,21104030026474907640352229460342906940),(604,1148557009375518910),(609,9003002018649834168468),(610,626471412470925673997687627924),(625,16711024742),(644,77380144848943670346776751),(645,9335065917328211648674),(646,76776124264632270153318452),(647,105564458500160),(653,1639371844329504812),(654,9408852893622512984224),(659,9003029034199143522468),(660,1135039063399170220),(667,314470321470415540720478142508),(668,114852565071885135562416181),(669,314470926191611300160465256496),(670,13503584176538181550126),(674,314470925379909517224792629256),(677,1080995317645164718),(690,18777597050402363529304283675741339692),(697,4612231004565740871740),(704,108203546882511666299068486),(706,1022438075987951764),(707,9445881522748330311893),(716,99135717634043377827258436),(741,2576158207668988363876183665426505),(748,14093884494344268259387),(755,1144052860663316666),(760,2576175539736011340464119670366237),(763,106115691282594),(765,123705862897680),(770,1098984424098644125),(772,3383639),(777,1720444884026638398),(778,1589840494832894014),(789,2576175539736601658792478325252116),(801,15237474527328661594185),(807,77682819079699906169593920),(809,22972247214609227875139588),(810,277331515939624790701357154348),(811,1787965337157812228),(812,93394131665628081068408852),(813,9445818439364506828960),(814,1126034062429536443),(815,1032479775975951629076266516540),(816,314471832406338143370275766292),(818,3547445),(819,14020097521899197530204),(821,1080925489730412631),(822,9408924951217087725728),(823,3547409),(824,12147925076),(826,13577312601638340788271),(827,13577312605487772540976),(828,3547421),(829,1130537662727880868),(830,14093884489946423287870),(832,14056855885013754445856),(833,810701262730567709),(834,9371594577066536214561),(835,15235268774),(836,3252519),(837,139100368961693),(838,3350823),(839,35892158019569426592019340402042265682),(840,1751958533056086060),(842,1783483730447679532),(843,1819512527466643500),(844,136901815607460),(846,1008926177124515936),(847,2039848),(848,16710639669),(849,114852565098911131373248581),(850,7121298999746992775313),(851,1121528263174127700),(852,12618036868861905264725),(853,15237582626915804233790),(854,106389051208817217095868447),(855,972870438983205009),(856,8892344059557907267741),(857,115457101795695841719599151),(858,14093884494344268242975),(860,136349979156600),(861,13577312604386918735920),(863,314473646385412919117136715849),(864,3547457),(865,3252549),(866,9335151503864080212132),(867,2576153251072574496536709065580564),(869,14093884491596093481022),(870,14942340130748496445506),(872,2793801),(873,2576145825245727513670405222178824),(874,3481929),(875,3514697),(876,12752216230),(877,1081451),(878,14610298737421724516418),(879,11275370536),(880,13422854216),(881,14228160596),(882,262470492037476332790507159556),(884,3481969),(885,309521886043754414385807376404),(888,105015844151461),(890,1008905280698449961),(892,3514711),(894,12885983296),(897,1032479776197398126353701290061),(898,16912515196),(903,3514721),(904,106389641527148872540094481),(906,16107208816),(907,3383655),(908,9408924968811891458255),(909,3449191),(910,3481959),(911,1153060609002537147),(912,62871263824369477464760453),(915,58491184140856366288509529027968147529),(916,14610325770565971460142),(917,15436120166),(918,106390084249006641502658592),(920,136351589769336),(921,7859051647112414560389),(922,17046732926),(923,9482747976646218530880),(924,7707793551371222399728139849343005),(925,936835043887792261),(926,124826092412252981700476978),(927,15033466976),(928,12080676916),(931,972894631594852533),(932,103366958043230825345597513),(936,9664757776),(937,2535581007852476998544656895000622),(939,14093884496544566927422),(940,1081430),(945,38388007003775089955758153),(954,38386973832974677473402909),(955,6973441285742484226136),(964,262473212563341868572330221634),(970,1153060609002791125),(976,9408978994412616171680),(983,9445881522748464136256),(990,120960574890165),(993,67),(994,12148162693),(1000,9334903780586948034588),(1001,140200551743552),(1006,14020097521897922011165),(1007,9408956494009484279928),(1008,633902378470284644474674446456),(1010,9187577558966287073376),(1012,15237506057473855512646),(1013,7707850503867137802206320746463292),(1014,1117012568181407864),(1015,37782732284096247601995805),(1016,1148541612990939293),(1018,14610330271413866733609),(1020,299617157098894243277373513760),(1022,115465033918161135642280023),(1024,5111662443288506612881889172095008),(1026,314466089676631058707153944607),(1027,38387453520385335993491535),(1030,14093884498193632993367),(1032,314470925933356879280844906558),(1034,314474553264218049226603929629),(1040,140204713058524),(1041,77380587633871627382128813),(1043,2576168112700238546999185020272672),(1046,23386847573716867638675983199865405436332635308064),(1055,14093884496544566927454),(1067,136904230830152),(1068,954873080286224471),(1075,869291495843684413),(1081,8486403092793753395252),(1082,13208620922791908884550),(1083,8052963399303364421297108674953220),(1085,8855473082259450224692),(1088,140204713124056),(1089,5172633490888915223061776657211474),(1090,2292167330180651074162833566089289),(1091,810733703222796349),(1092,140754200461525),(1093,9371815265544851914804),(1097,2535588431865492539137347690135584),(1098,13909376504717382402118),(1099,12618126954048994869335),(1105,9445876986155971248156),(1128,945894393560890520941642891302),(1140,67798091991571342324599619614803509296),(1142,140204712902849),(1144,1157564200911634496),(1146,1556643),(1153,77380661294719091952861344),(1154,123159530381401),(1155,4686036011202275639356),(1156,14093884498194169839678),(1157,12618104422856315822165),(1158,240188780625143527393370308625),(1159,7708157486397560813708492415868996),(1160,1148524020670759074),(1161,1720444882952806462),(1162,106390158108042179981795401),(1163,13023932792477925957714),(1165,1481735960357691462),(1166,3416445),(1167,3121505),(1168,810742502202318997),(1169,1153061708313116883),(1170,292183169190877665041144496160),(1172,1540282755513507891),(1173,309521885637935051961304080413),(1174,33249260465046087939964966),(1175,7707952018577025806112528507043900),(1176,3383679),(1177,3137917),(1178,314474553190408551085338230815),(1179,3121521),(1180,309521886338996907253506474064),(1181,71334740735372763992096820),(1184,119305065365576),(1185,119305065463880),(1186,977380080823631924),(1187,1724945185656176728),(1188,9408979022452780179644),(1189,1013430876733325493),(1191,4464634540025644245065),(1192,1157565308677881920),(1194,2271904730338006202848682145497134),(1195,106113677393950),(1196,19608202266205466020106811986078670880),(1199,2892119),(1200,2576168112700718175857000131002400),(1201,1153061709118423233),(1202,77077323035185857238147232),(1204,119303454752840),(1205,1157494381789249600),(1206,314471832295657679477908611092),(1207,309514329740854972839673200669),(1208,3416405),(1211,2393564522011669832017055712854048),(1212,119688342123810798424244268),(1213,139104932864216),(1214,3449173),(1215,136354877857879),(1221,9445881522748867313852),(1223,9408979022453115945148),(1224,106113676853276),(1225,81919253839900),(1227,977380083239551028),(1228,106389051190802268360810527),(1229,900801844728102964),(1230,3137905),(1231,136905640345652),(1232,1153060609002799292),(1233,139104663568468),(1234,139104663273524),(1235,1143996227424780340),(1236,1080945831702069300),(1238,99135164195684672269000721),(1239,262470492037476332793191841836),(1240,139104663568436),(1242,134153036538004),(1244,9445881489758954578080),(1245,16644079736),(1246,119305065381960),(1248,140200551743650),(1249,3514709),(1250,810736450055700532),(1251,954851638131720256),(1252,88517129191488),(1253,88521222914112),(1255,3449209),(1258,1148557008301629628),(1259,477901076598071986981486837893),(1260,4204022622071227701916505867201507861409112134),(1261,9445818439365110866080),(1262,1081374),(1264,9445602263832338890897),(1265,1153060605781213341),(1266,1324083581899038729),(1267,299617157098822182934153920544),(1268,972894631594893460),(1269,14020520860264573075516),(1271,9482747966750613733440),(1272,972865490979455109),(1273,1126034062765080754),(1274,14093884498193834369118),(1275,3449175),(1277,3449161),(1278,240188780625112002195844497416),(1279,240188176162202194881391362056),(1280,240188780625112002195978715144),(1281,1153061709319880926),(1282,972877036052947077),(1284,1153060609606951100),(1285,1860038329056813126),(1286,262470492258846274375257702404),(1287,2576175530970856381356046513578004),(1288,15385147574505182036028),(1289,13023964333070359429180),(1290,2535603292888472287334577115463712),(1291,6493974569610130817105),(1292,1098981675319574661),(1293,99136086609457797950652424),(1294,103367843486943064869191750),(1296,13023973340269748404286),(1298,129661980135623791594889289),(1299,14130642861308592717904),(1302,13577312604387119996969),(1303,102762273731957281459183645),(1305,2535588435190149223542019976560672),(1306,1013420428419661972),(1307,240188780625134525140777033757),(1308,841837009926003066741935742996),(1309,2535603292888472296343975930331168),(1310,1148555905367113890),(1311,13577312605486161862673),(1312,2535603292888287801877792377241620),(1313,99136086609457797950652484),(1314,869298644079460514),(1315,869296994543485073),(1317,279807093454708266964170965024),(1318,1148555359906414687),(1323,900799097895395409),(1324,66497856775238581375606917),(1325,39881383643391652943156546327947608200),(1326,864795044384989340),(1327,1153061708313116795),(1328,1153061709319880894),(1329,29319919509905216216023072),(1330,9003002017000365129861),(1331,990910679572709509),(1332,1013427027099943048),(1334,810701263603138593),(1335,123314603042287727034376258),(1336,105564391260213),(1337,77380661366775035649687714),(1338,1139529467276443805),(1339,2454463750953551322596588447334417),(1340,1153061709117513823),(1341,114852565098911132782338093),(1342,106389051217826615441072201),(1344,1589822351414583366),(1346,38388007003771790816673821),(1348,1008923427472842921),(1349,96718234826099057001496593),(1350,7084252354570109820981),(1351,810701265616691252),(1352,314466089898014509989328732192),(1353,869298643609600157),(1354,314473646569925403547489656873),(1355,9150454357554480742416),(1356,37783433260371048564957213),(1357,2576175540340474259280834415018016),(1358,13208400242012121096262),(1359,9445881505702812721327),(1360,77378373754332164943773841),(1361,841837009925958029095454613524),(1363,140754200232117),(1365,77380661164111952100982929),(1366,92368708640808),(1368,314474552157359355011298205716),(1371,36574359997414817386913874),(1372,119687567288493311217205314),(1373,314474553264290115618882584624),(1374,626471412655406639277560635540),(1375,2454463750954141640928243824713757),(1376,3137895),(1377,136904298897601),(1378,16443228326),(1379,631419243840446821342454792354),(1380,633897844481704544924962390160),(1381,17046446175),(1382,130868913414113694409064465),(1383,136351589900408),(1385,981897982156210240),(1387,9445602257235269124253),(1388,96718751334932020552007711),(1389,9445818439364976591008),(1390,1139516821281816738),(1392,85771571437601),(1393,12618036865563303231561),(1396,17181909208),(1398,9408924972108614082722),(1399,864760953819553856),(1400,109959283744857),(1401,12618104425605497544774),(1402,886468435639836381607833034825),(1403,35062649212482430412857364),(1404,38388006895680449608409117),(1406,1080973868241920017),(1407,1139543209829220512),(1408,9445818439363231744157),(1410,114852565098911130903347229),(1411,138555176222792),(1412,77380587521266241387438240),(1413,139654687866952),(1414,138555176222832),(1415,14130629332913497563162),(1416,1711506404651393084),(1417,126455716839591),(1418,1035932379846680744),(1419,972888031169323141),(1420,623996742056093833370596147360),(1422,131407143223474),(1423,9445881521098727104690),(1426,9445602264932722991264),(1428,9445881522748464136354),(1429,14020088509750529458235),(1430,127006345150639),(1431,14020088509750529450013),(1433,1697908742471475270),(1436,139101174407316),(1437,140200686010534),(1438,4686036011202409857086),(1439,959370086871089300),(1440,1099002567047020653),(1441,8855473099851636269140),(1442,1080973869248733255),(1444,139101174407332),(1446,42208019213274065421904328707453198356),(1447,9445881516150925017278),(1448,124806717800596),(1450,9003029029250066129060),(1451,99135496273110094796341256),(1452,1153027619425738912),(1454,9372026932528314458153),(1455,954832946366963796),(1456,1035932379846656168),(1457,14093884496542821785631),(1458,5111771402567281864138860839272596),(1459,9408965508355497230498),(1460,11946737727),(1461,8855337954475728314409),(1462,1855549574849921112),(1463,7464483874264993666006132504510512),(1464,1153061709319389359),(1465,972894628238917765),(1467,2535603292888472296341775363342365),(1469,14093884494345342246999),(1470,77380661434358721370620077),(1471,2576128491667288936085707345477676),(1472,15053047628335000698926),(1473,119860593524822),(1474,1153027620096835759),(1475,9482774977906641600564),(1478,117110941851805),(1479,299616551934913580621376389151),(1483,9408965499558397796542),(1485,134153036538019),(1486,7822068058931142991945),(1487,125731864331660682236395552),(1488,1098984424098521116),(1489,13614134027244725207072),(1490,279807093454717276362448961568),(1493,77380661420845722727334094),(1494,14093884498194169970782),(1498,16174219350),(1500,106389641527148872808988745),(1501,17181909205),(1502,119311306784854),(1503,16980025501),(1504,106389051217824415410814993),(1506,106115020243101),(1508,140204444647649),(1509,14093884491596093440062),(1510,15436865735),(1511,1067465272343003277),(1512,16980582625),(1513,9335065929974743072916),(1514,972888032578633861),(1515,116561655308377),(1518,106390158035979087915786269),(1521,990909029500354708),(1522,309521583406480148304010412061),(1523,106389641527148872540086289),(1524,120960574890117),(1525,292183169117072673797705031709),(1526,1148557009173881022),(1527,139104932790465),(1529,8117540287063193264261),(1531,547233272554991255436640575520),(1532,134154714316981),(1534,20771581045703950444968155034079952928),(1535,9335065929974743187652),(1537,103366241099924),(1538,1153060609606951132),(1540,9445881514501254799550),(1541,2040033),(1542,9335065929974742679685),(1543,139104932765889),(1545,1121499673456427156),(1546,13208945181965079560262),(1547,1148557009039925461),(1548,8302007727800557535380),(1549,117110136520868),(1550,9335065933273747882177),(1551,1013427027099844741),(1552,1153061706366836926),(1554,633902378027517763353822347440),(1556,990910679573217476),(1557,13490495650),(1558,14295802018),(1559,124825944730198607066185798),(1560,14295670953),(1561,139102516682933),(1563,12148048020),(1564,12148088980),(1565,981901280825409620),(1566,1013427027637182597),(1567,116558769856596),(1570,2576175540340953888138649525747744),(1573,76473745438468247414636692),(1574,114852565098911131373051949),(1575,959377232891216020),(1576,106389051217824415410806801),(1578,623995531359215644281723519140),(1583,1098994319703179412),(1585,1121513419298078901),(1586,14020088509751603454037),(1587,38388007003766842947256351),(1589,14020097521899197530172),(1590,1098995419684708530),(1591,1153061705090981983),(1595,9445881516148374446240),(1596,15237555593771624357958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10cc3d98acf0d15 0x38442880030826 0x193c47b88d5060a 0x6c431f864112d6) (w 0x38601a85e90006 0x2e7a0aac2ad11a9 0x6c623b89710702 0x792182c21f00b9)) (q (w 0x151c5f644138e3e 0x23aa212c3c315ba 0x38601a80e10006 0x1e32217c4f1114d) (w 0x278439781c1065a 0xeac12f8463057a 0x131a22dc52d1026 0x1494300858b1856))) (q (q (w 0xaf414385f70de2 0x235408884a58572 0x229c40985af08b6 0x1f5c14f842f11ee) (w 0x2fb40da854a853f 0x23fc14682b7089e 0xa7e21784c9053e 0x2a7a217c7311671)) (q (w 0xadc23381f10832 0x214222dc111021a 0x38414f842f885e 0x4474429f806a) (w 0x108c0e0896d077a 0x15dc07182b5100e 0x25402c814504f6 0x23445e58b7b0c1a)))) (q (q (q (w 0x1be438e876d1376 0x14b42e2890b0dee 0x16944758005106a 0x28bc3d9872f04be) (w 0x1e341d584630dce 0x118c38387d717ce 0x190446a87c30756 0x234212fc63f11ee)) (q (w 0x10ba233c7171262 0xa7c4b5864f04be 0xc07080350bd2 0x121c51b815484bf) (w 0x23ac00283ab0fae 0x44410288d4853f 0x23fc476812908da 0x204c07085c5053e))) (q (q (w 0x169413587b3011a 0xd412f826510a2 0x36402a8052840b 0x156001820480a7) (w 0x9ca06cc81315b5 0xeac08888d508ea 0x23dc4088154840b 0x81415c80d904f6)) (q (w 0x9ca06cc1530756 0x44446a87d708ee 0xf0c15c42058756 0x81440980d911fe) (w 0x97e002883481b3 0x23ac02a80e101b2 0x84c10440d9806a 0x28240f2858f056e))))) (q (q (q (q (w 0x552104c8130e3e 0xeac10488f70b96 0x116a104c1530b8a 0x110c1e18a09068a) (w 0x176c4c589490f42 0xee40a9820911fe 0x20d2104c8130422 0x26c44288209022a)) (q (w 0xd402a80e101b2 0xbb43ba815481b3 0x4a447f420982a6 0x214410288130412) (w 0x9ac13287b304be 0x23ac02a80e101b2 0x172c46a40d9806a 0x18fc320896b11ee))) (q (q (w 0xd42f483ab01b2 0xc02a80e10b8a 0x3662fb821880ab 0x21aa070c00b0dc1) (w 0xd601a80550006 0x26ea02ac5210301 0x86c4284205808a 0x82602e803509de)) (q (w 0x846428821b1069 0x1cd2109c54b14c1 0x33401a425f962e 0x169c4cb85cc84e7) (w 0x2c5c3a0429f84e6 0x1c1c5ee879b0206 0x21ec07584630ef2 0x215423a84e9132e)))) (q (q (q (w 0xa7c31c8623108e 0xeac1398841109e 0xf12075c209006a 0x113c109429f8a4a) (w 0x3062e280c08427 0x28b21a2c22b04e9 0x108c374893b0a26 0xdec1ee88850dee)) (q (w 0x21242e2830110e6 0xeac26e85e9151e 0xab4423442f806a 0x2074427842f0887) (w 0x10be10480eb04e6 0xeac24a84dd02e9 0x3ac139842f0886 0x14bc2b240eb8412))) (q (q (w 0x82604a8a5882eb 0x84607582110069 0x2f3a064c41f0191 0x26461f4273868e) (w 0x107e0fb87c4868f 0x199a217c5bb1759 0x168c62644438b36 0xb06160865288b7)) (q (w 0xaa2254c59b0b91 0x168c53d42a98b82 0x42e08586b0897b 0x14e2264c63318ed) (w 0x11ec5f344eb8b46 0x4be5cd812e8a23 0x197a29cc0f91009 0x168438145518b42)))))) (q (q (q (q (q (w 0x7be2e281ee8aab 0xb522abc00913ad 0xb1c3c442d58586 0x15761f586c6858f) (w 0x1d4a0a4c16f0291 0xb0c136455f8a06 0x62e2e0818a84db 0x5d2233c5c108cd)) (q (w 0x16fc55b41758a0a 0x15d61f888848acb 0x1aa1b8c3710a89 0x17ac1d7406b81de) (w 0x16cc23084c4875f 0x29613880a5040e 0x155a138c6390801 0x141c1634401821a))) (q (q (w 0x5260bb8148858f 0x5721d7c503075d 0xa7c4e040ad815a 0x2dc45b080ad0406) (w 0x7dc0fe86231102 0xa7e20f8734815b 0x131626e80eb015a 0x1e8c231870717b9)) (q (w 0xeac23a84f5177e 0x25ec42b4507806a 0x131407585071286 0x151608180b88a0f) (w 0x11d407e843312b1 0xeac46987b111be 0xe437245578b86 0xd45df85568073)))) (q (q (q (w 0x1c1c355855c8aaf 0xa45df87270f56 0x182c2e183ab04fe 0xe0a014c557006a) (w 0xa043e7455d88ea 0x155c2ae827f0052 0xeac15684ef09ba 0x3ac2628507006a)) (q (w 0xf942ef80548053 0x13dc01440558c06 0xc4e24383128053 0xf961f583ed10ad) (w 0xa627b8029055a 0xa447580050421 0x10cc07e8924898b 0x141e1d58bbf0f66))) (q (q (w 0xd6a153c2a70a79 0x1292262c4c50052 0xfac0aa44a58b5e 0x91a0aac029098a) (w 0x13e40aa41f983f2 0xa426283ed114e 0x1e8c1bd87b08053 0x1c1c5ee84091332)) (q (w 0xa7c2e183e10c12 0x2efc1d58acb09de 0x13d4075802b006a 0xfac1f6889c8057) (w 0xae27a802b01d7 0x141a0aac3eb0421 0x5541f5803508ea 0xac46a88ff01ce))))) (q (q (q (q (w 0x122c101806c8057 0x8442d980290106 0xd6c015862307d6 0x2b2014c3eb0422) (w 0xa446a821109ba 0xa446a83e50056 0x12340674029855a 0x13dc014402b891e)) (q (w 0x1b612e812e806b 0xd447580050051 0xc01480350612 0xd62d9806c8053) (w 0x113a036c2f90941 0x10944a440ad851a 0x7e00f83d0825f 0x16c42ed88230b0d))) (q (q (w 0x8460a7818082ab 0x91e02c80a301c5 0x97615c83510579 0xaf6225845d0fd9) (w 0x8ee11d824b0d2d 0x14ac13d868709b1 0xf7c3fe891305d2 0x92e304893107c2)) (q (w 0xb9c17183290591 0x21dc1a9872885f3 0xc262e183df0ffa 0x1ff41f081ab1225) (w 0x182449885c30612 0x8be11782748613 0xd4623e83b107c1 0x156c2ac851912f1)))) (q (q (q (w 0xf9636e87f506ee 0x11b460e8aef10dd 0x122e27082ac8813 0x1f34243824b16d9) (w 0x23642cf8305029a 0x1316073848b11aa 0x100c3a0809d1819 0x972262c4c5108e)) (q (w 0xb245ff45078c82 0x2c28cc329059a 0x4643ca83930a7b 0x18f42018453096e) (w 0x15761e38b808aaf 0x13122e5c4e70609 0x87442144c589ba 0x177e01484c5116e))) (q (q (w 0x190401487f70669 0x22bc2ef885d060a 0xa42628843116e 0x177c10e89c68bbf) (w 0xa42628843116e 0xa426288af17a2 0x112c1da83ce898b 0x10940cb45df8b62)) (q (w 0x17f46128490832f 0x150c410861f0896 0x1f8c56e891103ca 0x1254132826904b2) (w 0x131a248c5db1412 0x244405343cd879a 0x64c2b340a784d2 0x155a2a1c35d0a42))))))) (q (q (q (q (q (q (w 0xfd444e45578222 0x211c18288d48acf 0x131c49083d68bd7 0x2b740f285088bff) (w 0x150c501425984b2 0x31b2284c5411652 0x16c41328a090b1e 0x15656e80548a87)) (q (w 0x1806225845d0d39 0x59a306c28f1811 0x2b42f48601060a 0xf5a0b3c86111b2) (w 0xed42d885df016a 0x1a7412984bf0c2f 0x1ffc30085870a46 0x59e0b3886111b2))) (q (q (w 0x2182129cc6f0fd1 0x14f225fc8d9015a 0x114c2018c1d091a 0x8ba29ecc170a46) (w 0xed4210894b14ea 0x100c2d88453131e 0x100c0888118845f 0x18362a4860c8c03)) (q (w 0x3084491894b0689 0x464257810706be 0x180208cc48f0806 0x72c2ef434588a6) (w 0x12dc19d87ed076a 0x16c420181110c02 0xaea0e5c81308a6 0x155c431463983ce)))) (q (q (q (w 0x177405f85de8aaf 0xca416640bf8b62 0x159e1f985668653 0x2b4a2eec10d15fd) (w 0x12444c587e70a12 0x602248c1fd0b62 0x104c5a48b850272 0x21bc40d82650e3e)) (q (w 0x33a248c51f0922 0x96613287e304b2 0x17fc2efc7e31859 0x17fe2d8826904ca) (w 0x17fc31ec1891075 0x30144d0858b0b1a 0xec4ff45ff8a3e 0x3b43bc884110e6))) (q (q (w 0x33c57f85dd070e 0x9941b687e309b6 0xc141f9851f04b2 0x124442a425980ba) (w 0x127413d8a208923 0x2bfc0f280ed056e 0x7941a7464f8fc6 0x193c1e68b9b0272)) (q (w 0x163c2e7849108ea 0x282438f898b0b16 0x147c2df85b104b2 0x1174225842307e6) (w 0xc1431e83050bfe 0x150c2f54259874e 0x21821a7c2590b8e 0x9641a783cd874e))))) (q (q (q (q (w 0x24442a4861e84b3 0xf721a7c26915ba 0x113a161c2c3058a 0x5ec3e842c58fa6) (w 0x33c2ef861682f7 0x99400a80ad0252 0x20ea094c5870a46 0x4a4227c7e70406)) (q (w 0x21bc4d3888a8253 0x17a418281290923 0xd3c06741298052 0x1eba1a7c2650fc6) (w 0x9941a780cf06ce 0xc14248844f04d2 0x17a4094844b08ba 0xf0c04241298052))) (q (q (w 0x176c301844b002a 0x2b4a042c1290b62 0x148c2928085058a 0x176c301844b1316) (w 0x1242042c1290b62 0x21401485e9060a 0x4a608682ba810b 0x53c04942c583b6)) (q (w 0x1b4304893110f6 0x1c441c081d10e0e 0x17dc56e82c50ef2 0xfcc182884f0fc6) (w 0x994134805d08ea 0x2b7416287788127 0x5ec3f185f701f6 0x9a41328093060a)))) (q (q (q (w 0x118a049c259010a 0x18f2134c83f0af2 0xea41f042c5860a 0x1afc2bc827e869f) (w 0x24e04982c484ff 0x245a162cc33109d 0x113e3fc84a10ade 0x11d41f985bf06f6)) (q (w 0x1b426f887a88c7 0x4343bc838103a2 0x1f8c2318841094a 0x30cc162847507e6) (w 0x21412c830500ba 0x118457040858126 0x3b42d8825d13c2 0x9765cd87e284b3))) (q (q (w 0x21418285b104b2 0x2fe441d40858126 0x16c40498085060a 0x27c1eb4085874e) (w 0x211c61988608127 0x21441583050442 0x10141a783d2810b 0x164426342598132)) (q (w 0xd3e16e8be2858b 0x18f2231c3a914c9 0xe9c24a80850c7e 0x30cc42444a5860a) (w 0x15265f487408a87 0x1f022c3c49d0846 0x11d423b84910c52 0x113a2c5c0290bd2)))))) (q (q (q (q (q (w 0xe9c2c583f30b7e 0x213c1bd8495010a 0x1de2227c4a5060a 0x1d043df805901ee) (w 0x1e6c4c9846101c6 0x113c076868302f6 0x113e0148305074e 0x15ac41f84df0a85)) (q (w 0x1c2c49889cf0b92 0x2dca2a1c5bf0e0e 0x161c0768741008a 0x113c42089450a86) (w 0x20ec42786290922 0x12941f980290bd2 0x21418283a70b16 0x30cc0c44085892a))) (q (q (w 0x1f6a042c3a7010a 0x184a0c4c7b701e6 0x3b419a444f850a 0x129604e87148923) (w 0x150e273894f10c5 0x216c627809d0df9 0x1f1c12c87928b0f 0x162e16483d084b3)) (q (w 0x20ea248c63f0921 0x190c3a145df9862 0x1eaa2f5c4e111be 0x125c3db827f09c2) (w 0x200c2fb45ff8f3a 0x1e1c0f3805f056a 0x184e07680f709c2 0x1e8a12cc5b104b1)))) (q (q (q (w 0x18f6230861789f2 0x118e370846307c1 0x16c4231809d0dc1 0x13e43e3446389f2) (w 0x164370464f81e6 0x9ac1a780e30efe 0x96407b86170132 0x3b42c3864f0c7a)) (q (w 0x4840d2875084b3 0x12440f48009023e 0x5340fc8164834b 0x11c0f3827f0f9e) (w 0x1efa0fcc7730fb6 0x13cc04240a5814a 0x167c2f585c88b0f 0xfcc2df884f0bd7))) (q (q (w 0x1c1c1378c2e8c2f 0xdec2b7859f0942 0x16fc54486170ff2 0xc0404283f3092a) (w 0x1fe42cf85de8c2f 0x16fc2c3861710d2 0x26a461c4587810a 0x87413745df909e)) (q (w 0x185e04f8c3684df 0x18241ee8c3104dd 0xdec2b784a10e0e 0x87427985df0ff2) (w 0xfcc2df80290b0e 0x1d02137c301010a 0x1e6c3bc8461048e 0x3dc4c9817b1806))))) (q (q (q (q (w 0x1efc0bdc0ed01e6 0x6942a145878052 0x3e40bd859f01ee 0x696014808504de) (w 0x9bc07c85eb02f5 0x16fc1f98029010a 0x184c07141a5834a 0x2764176850f04d6)) (q (w 0xdec2ff84610132 0x5ec2cf85c9034a 0x16c401480f901e6 0x3b404283f30b7e) (w 0x12443ea417b84de 0x125c0fc41a58566 0x3b407d80d301a2 0x3461bd84991262))) (q (q (w 0x2644ec82ed0909 0x126421180d10bfe 0x1c3c3e081a506f6 0x1d3c3a1874d0cca) (w 0x16fc2d8859f0b92 0x9bc076808507e6 0x30c42c340d182f6 0x346137808501a2)) (q (w 0x3f410e80a50f25 0x296137817b01a2 0x3464208a8910b5 0x294042849509f2) (w 0x1274211846282f7 0x1d0c3a686090e1e 0x16fc0bd859f0b92 0x5ee052808507e6)))) (q (q (q (w 0x13e4420899b1871 0x214014817b043a 0x3cc4ee417b814a 0x313c04e8099001a) (w 0x3e43e341a581da 0x1d0c304825883f3 0x7e4068859f0b92 0x16fc052817b034a)) (q (w 0x29604283f3092a 0x346281850502fd 0x1efc3dd809f0069 0xc1c00882d8806b) (w 0x23b43e0417b8616 0xd40fb814882ff 0x2140bf821d0f7e 0x2b2c052847708da))) (q (q (w 0x24c41344035814a 0xb32052c743010b 0x15e406041498016 0x24c43048b63090e) (w 0xd437a882a82ff 0xe9c01a88611866 0xb441d48bfe834b 0xdb423683070182)) (q (w 0x44420184b70966 0x2b4a0fcc2ed08a6 0x5542918119045e 0x114c2d88c17131e) (w 0xcec08983a084b3 0x4443008403096e 0x692089c80308a6 0x1ef43a041a5855a)))))))) (q (q (q (q (q (q (q (w 0x12fc0b3426997d2 0x14f20b3c03511e2 0xaea12cc259068a 0x44440d8507030a) (w 0x59c229825910de 0x59e01a88f10b62 0x1ffc43083c311b1 0x307405f8492830b)) (q (w 0x96443784030c02 0x23c40b3818508a6 0xbe45e940bf806a 0x189c2018119045e) (w 0x149422985b1131e 0x27428c4167982e 0x100c0b38119045e 0x114c2d8898f0c4e))) (q (q (w 0x46660b85250a46 0x2fe0d2821d017d 0x234c0b3c52d0fd1 0x2274176856709e6) (w 0x159c2e48743006a 0x167c0d285bf09f2 0x19040fc4185817e 0x21a4204808483f3)) (q (w 0x100c229860b03f2 0x121c04241f98c12 0x1b5c0fc88a50f8e 0x16fc2e487430e9a) (w 0x1fcc32083fe810b 0x13e404283f510b6 0x1722042c1a509e6 0x212052c5bf014a)))) (q (q (q (w 0x2160c280bf0b3e 0x2fe29682ed0fd1 0xa4a042c21d0109 0x27c23f41858d96) (w 0xd40d28085108e 0x9644d3850c83f3 0x8be01a802911e2 0x203c427850b10d1)) (q (w 0x9be560829284b3 0x21043f9850b10b5 0xfd4204827e8567 0x8bc30582590566) (w 0x100c2798453010a 0x8be0d284f903f2 0x16c44d38abd10a9 0x317c4a542598806))) (q (q (w 0xace420899b026a 0x2dba05fc3f5017d 0x1cbc51f85fb0536 0x121c236852d017e) (w 0x61205fc3f504fe 0x61629687171262 0x15ac2b6826f0ead 0x2fc0c287430b92)) (q (w 0xacc1fa85df0a5a 0x8bc14b811904b2 0x16c4014840309f2 0x13cc22980850b7e) (w 0x44a042c1a503f2 0x218c2ab864109f2 0x21401a88cd034a 0x165460d40bf843a))))) (q (q (q (q (w 0x2fc42481351296 0x2144668453034a 0xa1c11a4035806a 0x4f417384c6810b) (w 0x6942708034817f 0x18dc31f886a806b 0x23541f888a68227 0x696348869a8233)) (q (w 0x3420fcc9930171 0xf12068c8e706f6 0x80e10186990982 0x1282117c24f1475) (w 0x9540f2423581fe 0x6de0db8b2484b3 0x9be09181250b2d 0xa1e42180291089))) (q (q (w 0x1b8a14dc48d12c5 0xab2159c0350052 0x19043fd82d9866a 0x72c45b43358222) (w 0xcd40148bd10c82 0xd43fb82d88397 0x44419a80290396 0x16ec46541cb8c82)) (q (w 0x1364090821085b3 0xa461d42118976 0x13c05c43359706 0x17d42b585f8809f) (w 0xd1620f86e08677 0xf441ea841b08d1 0x12442043c38b72 0x16541a143c58ef2)))) (q (q (q (w 0x3ec5f243ff8b12 0x106e001885e8813 0x9fa231c41f0dc5 0x90c061447f88ea) (w 0x28f41168b1e890b 0xaec15c81930302 0x2c020d7c28d035e 0x91406144918c8a)) (q (w 0x124608284908927 0x157a0f2c1fb03c9 0x2cbc2f984bf8ba6 0x175425f44c18872) (w 0x54405881b6897f 0x27bc2d484f70b9a 0x137445883f108fe 0x22b442e84ef116a))) (q (q (w 0x6dc27a8898836f 0xaec0af8b14836f 0x6dc45789c70c8e 0x217426e8217042a) (w 0x6de05e885c82bf 0x2c423f84971175 0x171c5f783e91282 0x13bc45a84dd1162)) (q (w 0x6dc457885d115a 0xaec0fd8a46842b 0x3dc1468b3b0f02 0xdec23f8a631176) (w 0x1fdc4a080b105da 0xfa445687c908ee 0x137445885c715d2 0x57c42e84ef116a)))))) (q (q (q (q (q (w 0x2c5a0afc1b7115e 0x11fa283c8991282 0x414283850b87e2 0x1d9c48e87dd0f4a) (w 0x57c4f78b43101a 0x6dc45782151172 0x118c42185c710ba 0x13bc45a84dd1162)) (q (w 0x1a840afc6e3115a 0xf7a0dbc4631086 0x85630487e914f2 0x302231cac50b99) (w 0x22ba283c3b108fa 0xa1a286c029006a 0x1a3a287c845006a 0x14661d484230796))) (q (q (w 0x48c0b885ad18a9 0x19c2291c17d023e 0x16b410685230052 0x148e3fd811f0246) (w 0xa5229ec4ef1025 0x90406642958c16 0x1fdc27a86e107da 0x90640480091776)) (q (w 0xbb41bd83f114c5 0x155e27a87f28a87 0x1ffc07c84770a86 0x1cd44ee82410c5a) (w 0x1d043fd86fd052a 0x203c00488130a46 0x137440142418a7a 0x9064098241052b)))) (q (q (q (w 0x48c10e8c1b0fc5 0x1fec00186e3023e 0x200a291c0090dfa 0x13e41d3453d89be) (w 0x90629182408ad7 0x148e08f81231835 0x47c2d7851f098d 0x3ec5e0451f824a)) (q (w 0x16be127800c8b0f 0xfb43ff8ac30dc5 0x9022efc00907e2 0x13bc38a45eb817a) (w 0x177c2f587ff08fe 0x155c12087fb0012 0x155e12080151036 0x26ec2efc4f90609))) (q (q (w 0x27722f5c0090aae 0x17ac370894f090e 0x1fec2ab89bb0b3e 0x90400480151036) (w 0x17ae00187588aaf 0x48c08f8c1b0fee 0x17d62ab80090fc6 0x1f8c13285b304b9)) (q (w 0x17d427a88128b67 0x17e450786e08bf3 0x2f2440d87fb0756 0x306c3fb8ba10012) (w 0x48c1068083102e 0x16b412e8237023e 0x1f8c2d985f51026 0x179a2fcc2410aae))))) (q (q (q (q (w 0x9bc27785290636 0xf0416883a9098e 0x1ce43ad897d077e 0x49408f81710c16) (w 0x16b42d0817d02ee 0xfdc0418817087a 0x5439a41258fee 0x2e8412e8009024a)) (q (w 0x204c2d6820d1836 0x48c12085b30bea 0x1ffc08f85570fc6 0x20343ac41258bf2) (w 0x14b439c87551262 0x13ec045880f1036 0x1ffc09287f3081a 0x16b45d0825d0bf2))) (q (q (w 0x205c2fa85a11026 0x1f8c60d87f70b66 0x47c00481230aae 0x10ba08fc24102ee) (w 0xa5c1204125928e 0x205c159875882ef 0x206c23d827b167a 0x23d44ee81710fa6)) (q (w 0xa52106c00902ee 0x83440987fb04fe 0x1f4c40d89dd08f6 0x5dc004817111ea) (w 0x5de0d281d482e3 0x6961698515121d 0x240b883f10eb1 0x83608f853c82e3)))) (q (q (q (w 0x1fca12ecb410bdd 0x16ca0b8c171041a 0x11541e8426f83fa 0x5c460587fe852b) (w 0x27741fa8c66877f 0x13b410c86e104f6 0x48c156811f1006 0x206c15988170242)) (q (w 0x26ec0b887ff0012 0x12da090c009077e 0x48e31a81110806 0x5612080150241) (w 0x1d62090c28d0c3d 0x17ca004c009002a 0xe6402540158856 0x5c621d81a48097))) (q (q (w 0x1fb20d2c529098d 0x87c4dd439989ea 0xc7c19280e109ea 0x3821dfc0090632) (w 0xc7c1df86df09f2 0xefe00483250632 0x1b8c16682c90e8d 0x1014070443b8006)) (q (w 0x2418c831f064a 0x1b8c1df87410876 0xc6418f8b830006 0x1d1a1dfc009064a) (w 0xefc1cc443b87d2 0xc6418f832501c2 0x318c37140e18012 0xb2416681fd022a))))))) (q (q (q (q (q (q (w 0xc9418c831f1706 0x6ec10843998012 0xb341648c628423 0x11dc4ee43bf8012) (w 0xeac218857509f7 0xc6418f8b8301c2 0x2d8229ec009064a 0x179a119c1790466)) (q (w 0x14f434e82331792 0x1c1437183990e56 0xc6419283bf066a 0xb340fb8597063e) (w 0x13742d682cf0012 0x4fe09f81a48467 0x1cd20c8c19116a9 0x18bc13d869d1022))) (q (q (w 0x4140d482b50c8e 0xc9418c831f1706 0x5bc13380e10012 0x69406686fc834b) (w 0x25c40ad84150322 0x1cac09f8ae30de6 0x15342d484dd09ee 0x1d041d582c9059e)) (q (w 0x1c1407083ed0466 0xc6418f8b830052 0x1caa09fc009064a 0xfc439a847f09ba) (w 0xc7c605869d1706 0x38400483250632 0x2b4c31788888323 0x1b7c0c885ab0436)))) (q (q (q (w 0x1d0409f86e309ee 0xc9418c831f0466 0x14b4149413f8012 0x100c1a383d08323) (w 0x109c216869d082a 0x16bc3a041a58846 0x100c1e7874708aa 0xdec23784988467)) (q (w 0x16d4119869d04cf 0xb242e981a50be6 0xc371859b059a 0x1d343878745123a) (w 0x16fc15987050952 0xc6418f8b8307ea 0x4fc4dd8009064a 0xc143a041a581c2))) (q (q (w 0x178c0d081810272 0x7cc11385970abe 0xb1c395873d09c2 0x1b0c0bd82ed07b6) (w 0x11cc55c85b5098e 0x126428985150e6a 0xb3c2f985ef122a 0xb3416482bf0db6)) (q (w 0x1d0c00186e30b36 0x1c3c36b8745123a 0xacc38284a90e9a 0xc7c5c183f50b7e) (w 0x26ec00483250632 0x3841bd81a5027e 0x10541a38336834b 0xb240d284230872))))) (q (q (q (q (w 0x1c1400186e3059a 0xc6418f8b830566 0x4fc4dd8009064a 0x1a742018c28834b) (w 0xc37182cd034a 0xc7c5c1813f1376 0x2416483250632 0x11542d785f283e7)) (q (w 0x1d1c3a081f30846 0xb240d2869d0806 0xc371859b059a 0x1c142548745123a) (w 0x2e0c1fa85bf0566 0x241928319063e 0x696070813f1376 0x58c1eb8a6908d1))) (q (q (w 0x874182808315a6 0x16d426381270402 0x34127833b0a26 0x166c16682c9059e) (w 0x1d3c33280030dc6 0x1c142548745123a 0x2e0c1fa85bf0566 0x241928319063e)) (q (w 0x15ec070813f1376 0x13ec24c4163834a 0x1d3438781f386f6 0x3841fa85bf0952) (w 0x4fc4dd82b30e0a 0xc9418c831f1706 0x100c14a42278012 0xd1c113869d0467)))) (q (q (q (w 0xc37182c902c6 0xc7c5c1813f1376 0x58e00483250632 0x1d1c20181f30d39) (w 0xb3416481630e82 0x1d3438780030dc6 0x3841fa85bf0952 0x4fc4dd82b30e0a)) (q (w 0xc9418c831f1706 0x16e404941638012 0x58c21183368127 0x4fc4dd80030dc6) (w 0xc9418c831f1706 0x7ce00482c9059a 0x48c31a86390741 0x2b4c146869d0222))) (q (q (w 0x34182821d0872 0x24c3a081f30132 0x174439a81630846 0x1c1400186e3034a) (w 0xc0409f89bb0566 0xc641668b8301c2 0x153419282c9063e 0x4444b2400d8012)) (q (w 0xa42d088fc81c3 0xef436885988247 0x9da09fc3ab07da 0x58e115816f051e) (w 0x21120d2c09d07a9 0x7ce1d3821d1872 0x7cc113c09b0eb1 0x2cfa0f9c21d108a)))))) (q (q (q (q (q (w 0x10c3ac422b813e 0x15ec2bf8a4084ef 0xa3e2d086590402 0xa56495857917d5) (w 0xace01484311201 0xafe42a813d0e69 0xb1e1ba84350945 0x1e200fc023003d)) (q (w 0xcd6084807f06c2 0x2c2a1a3c1db1525 0x50424f8713159a 0x23ec5ae82190702) (w 0x2b2c3c886450556 0x1654076810d1776 0x7c1ea80b90846 0x1cd404e80190046))) (q (q (w 0x16ac0938ac311b2 0xe8a011c4071072 0x3344374127867a 0x150a011c8ff0046) (w 0x13dc01142ab88ee 0xdbc531402391fe 0x8c15f439988e6 0xcd400540239176)) (q (w 0x10215fc45f089a 0x145c19d404188a2 0x10e453b433584a2 0x21521d0c0fb0b36) (w 0x8c0198305053e 0xce16f81a48047 0x8ca080c2e70201 0xc8423441a58132)))) (q (q (q (w 0xcf40674233862e 0x306214fc41906ba 0xe3406742e385c6 0x1164031438d872a) (w 0x2b2430d40638636 0xe76087839c872b 0x101c2d5808b1075 0x188c4cf88888747)) (q (w 0xa1e429828710a6 0xf8a1dfc4f51081 0x13bc42783db88fe 0xefc1f8828710aa) (w 0xe4c0674287908a 0x5a4423438b8716 0x30f43a04169850e 0x212423f8844850f))) (q (q (w 0x1c1c49883ee8727 0xa5c1d143e38ba2 0x1c1c32188448747 0xfa41bd846d0932) (w 0x13bc42785a90116 0x210c21884dd1092 0x5a405e88470746 0x542090c62f0242)) (q (w 0x163c59d81bb09a6 0x21121d1c62f12c6 0x6d415d80ed0a86 0x11b442788490a96) (w 0xa3431784dd06ce 0x211c27781210746 0xe4c4274121817a 0x17341f484ef09ba))))) (q (q (q (q (w 0x215405e88470b52 0xfc41ed41b58242 0x48442a80bd108e 0x21140da8645109e) (w 0x5a2090c85102d6 0x1a0c4c9416b87c6 0x214409083be836b 0xd9e50984988243)) (q (w 0xada1c9c5a10862 0x26e40d443a383ca 0xdec2a941a9820a 0x7260e4855a87b7) (w 0xd1e56b834713c1 0x7760ee8add0825 0x28421d0c3fd0741 0x5c42343e38ae2))) (q (q (w 0x2114001884287df 0x21ca20ac4030827 0xdb407c89ff09ba 0x2144090883b0846) (w 0x1efc423884107e2 0x2e3c3df442d805e 0xe1442383f308ff 0xcf4211836d019e)) (q (w 0x211428788530b36 0x25140da89e889a7 0x111442383f313ce 0x21142df84d3076a) (w 0x166c211836d0772 0x6d6180850f10a6 0x104a269c0031089 0xdb423f41b5836a)))) (q (q (q (w 0x166c24588470846 0x13ee422850f10a6 0x13ec29ec3f51089 0x21120dac1b51082) (w 0x14f442044fb87e6 0xcf422280cf070a 0x104e20984fb108e 0x214c2cd842308fd)) (q (w 0x111461080ce88ff 0xa3423f8847095a 0x104c287833d06da 0x20ec42280031086) (w 0x17cc1af8a5e8a7b 0x11542228887019e 0xcf414f8423095a 0x247442280031086))) (q (q (w 0x166c20985c90e8a 0x21242de850f10a6 0x211a29ec53d036a 0x143c1b6853d08fe) (w 0xe2a23fc8450826 0x71c5bf453d888a 0x1de441f85150ab2 0xe34427887b165e)) (q (w 0x1154222853d0f36 0x110c0c78327108e 0x2474498870f0dd2 0x1d143a1874d0e96) (w 0x21542e889070b92 0x2114001884308fe 0x6d442485bd0826 0x20f428788530b36))))))))) (q (q (q (q (q (q (q (q (w 0x6d6211836d1096 0x211c2568069108d 0x2eaa0e3c1b510a2 0x18642b0839f09d2) (w 0x71c24a833d053e 0x107419081b510a2 0xe36277884e853f 0x11d424f847502d6)) (q (w 0xa7c42a8a6d108a 0x21440e3842306da 0x5ae0da81211076 0x12540b58bbb08c9) (w 0x5a42f4833d038e 0xe920b5c1b510a2 0x264203842d0a8a 0xc8423285630466))) (q (q (w 0x17a419e81c7092a 0x5ac0da885102d2 0xa7e0da885109ea 0x125419e84f5073d) (w 0x158c0da8851038e 0x5ae422816b053e 0x7720dac3e30e11 0x11416641c78c7e)) (q (w 0x11e41b7849883bb 0x17bc096842e853f 0x1d0c112891d1262 0x172459e89070e8a) (w 0x12ca096c5bb0ba2 0x19a112c4b502d6 0x27400d4067813a 0xe961d3883a8037)))) (q (q (q (w 0x8921f1c1050171 0x7b403f44138c6a 0x88441d441d821a 0x16ec23d8abe885b) (w 0x114622880ce88ab 0x31aa23cc4a910a5 0x18cc5a7447f8b36 0x6740de8a02895b)) (q (w 0x11420cec5db0c3a 0x168c11741bd888a 0x18a117c5d10872 0x862031c107012a) (w 0xb62228c6210b1e 0x3f45bb42d981ce 0xbf41b18b968967 0x2426d880e89d3))) (q (q (w 0x155e00687148a7b 0x131a004c009101d 0xb962db813d05ca 0x136c004841f0595) (w 0x15ee27083a68ac3 0x155a2bfc45d0c0d 0x165e26d81f70446 0x95452282610421)) (q (w 0x16dc0fb85571432 0x8462b084db0012 0x165c12ac41b10b9 0xd6a108c57b0422) (w 0x1b12108c21109ba 0x21aa09cc5b70272 0xa3415a435b819a 0x15864e086d88837))))) (q (q (q (q (w 0x214220ac41510a1 0x15ee42184d389a6 0x165e45b8029118d 0xeb61d6842b082d) (w 0x27ca20bc09d063d 0x189c0ce442b8b6a 0x15dc60a86208b5f 0x6ac5d645b38b9e)) (q (w 0x147c00445cd82da 0x48e2ce81228a3f 0x2b216cc5c705b1 0x18d430645e78c52) (w 0x4662b381188beb 0x1002137c26f1895 0x40c104440182e6 0x2fe2db80be8413))) (q (q (w 0xa6a2fcc62516f9 0x16c42bf429b8bc2 0x105660584148aff 0x65a2d8c5a118c9) (w 0x18fc02a41978c52 0x1426312850880ab 0x402101c6230405 0x14142ae41018146)) (q (w 0xe6617583988abb 0x14a161c2c310ed 0x170c125405381de 0x1ec0d9806e81df) (w 0xd14420407b80fe 0x92e2998bac8367 0x179454980c50109 0x3164e081b8810b)))) (q (q (q (w 0x15720dcc00b0aad 0x14dc0d5854f069a 0xd1659e842f0932 0x14ce01480351161) (w 0xd2e1a6834b085d 0x69e0d381ab09a1 0x1aba1a6c4f7106d 0x54459d442f821e)) (q (w 0xd32268c1af16b2 0x26643ec434d802e 0xd3446b837b07e2 0x153e00188fc8a6f) (w 0x107c38245e5869a 0x2c426845fb90a6 0x28ba2ffcaa703ee 0x1f643c784330362))) (q (q (w 0x3b4082810d0f6a 0x179446b83eb0756 0xe541b581f08363 0xa3415d82b90326) (w 0x291c0fd84d086d7 0x6c41cac2bb06d6 0x153c40b85ff10a6 0x21b44a8828d11f2)) (q (w 0xc6c52d44d18a9e 0x38c06d82af0642 0x103445489150846 0xf402c83470172) (w 0x1ed428880950f1e 0x1f643048a370e0e 0xeac40b87051216 0x11d42e1854f07d6)))))) (q (q (q (q (q (w 0x179446b88f91202 0x10cc5f587d8855f 0x267c0fb86050f6a 0x153c1f583ab02d2) (w 0x179446b89010b86 0x17fc0d882ae8bff 0x13bc43688f909a2 0x13bc2a741b18a9e)) (q (w 0x6c410d8836855f 0x1824383853689a3 0x6c415788f90a9e 0x235c1f583ab15c6) (w 0x6c62a78b070bca 0x5a40d8821111c5 0x22a20d8c54f09a2 0x153a157c8e30a16))) (q (q (w 0x252a0d8c1b109ee 0x31e2222c3b5088a 0xf82268c2ed08ea 0x14de2b7856908ea) (w 0x13dc04580b10729 0xe56317828d0b52 0x2e22a7c211117d 0x3cc09645698132)) (q (w 0x11d42e6412d893a 0x179607b84a28b53 0x17fe42485bd0b91 0x18c4020802b0449) (w 0x221c2e785f28057 0x27142118619123a 0x1c642a08745020e 0x105431884790056)))) (q (q (q (w 0x302c42888530b36 0x5d41494041908e 0x174c149c515044b 0x11e62f9833b0aee) (w 0x211c41d89c50825 0x180627c82ac8827 0xe5a302c841108e 0x50c26643978c62)) (q (w 0xbac5ab41438a62 0x3e423d8826899b 0xc84232460d8502 0x13dc40e4613862e) (w 0x212454785748c3b 0x2104277884f09ba 0x5a421884f50c3f 0x21141d58c0b108e))) (q (q (w 0x1e6c4c985448c5b 0x28542b681568a8b 0x14c429784bf0e2e 0x128c1db8a4b0e0e) (w 0x151407e82490872 0x137442488730b8a 0xfc40178169107a 0x211c1bd862d108a)) (q (w 0x48441d81cf1816 0x210401d87790b8e 0x13bc427861d09ea 0x1c344cc87be82af) (w 0x20ec1bd830b0daa 0xfc40ab85c70242 0x13744398c0b108e 0xe341df8301108a))))) (q (q (q (q (w 0x11dc54086ac8243 0x9262bc8a1082af 0x211c0b484310c3d 0x101c42183ab1816) (w 0x28020b4c121108a 0x25da1b7c36f05d6 0x16c21c6c46f0762 0xefe39283150a36)) (q (w 0x5a228dc531076d 0x15ec090c121081a 0xf5c211812c82d3 0x15943a683a90e1e) (w 0x13ec2dd884b0b92 0x484428859b08ea 0x214c42285b505ce 0x27409088510a1e))) (q (q (w 0xfbc14b87410f7e 0x2144216816910aa 0x138440e412d8242 0x149c067412d825a) (w 0x1972067c5b505f2 0x11420b4c181147a 0xbf409684d506c6 0x4ec06742f989be)) (q (w 0x1f8c2f08a3d019f 0x5a41d4888285fb 0x143c429859b019e 0x16d4422884107ea) (w 0x53c3a082fd0fc6 0x137c2bd82f909b2 0x4b425d812110a2 0xed420c83d6819f)))) (q (q (q (w 0xb9c17e8621019e 0x16d40968741013a 0x13640a781210af6 0x1e6a067c4bb05f2) (w 0x1fe43bc80f30e76 0x123c3df884718a2 0x2144236835d06d2 0x108c12e42fd8242)) (q (w 0x173c51e83d70276 0xb9c17e86210b1a 0x24742da859b0fc6 0x12a43a6870f0e8a) (w 0x105c3a0812110a2 0xbe426c814f019e 0x4b43f184db109e 0x12ec28788530b7e))) (q (q (w 0x15ec422884107ea 0x33e090885109be 0x53e06785951639 0x131c423851307b5) (w 0x5a41ea813b082a 0x1d0404e82e7029e 0x213c254874b0dd2 0x33c29585470a7e)) (q (w 0x21041fa857b0b6a 0x16fc42984bb09be 0x21443f188450a1e 0x2142067c12d0242) (w 0x33c1468121074a 0x134a067c12d09c2 0x27a4420412d8242 0x1efc04e8487129e))))))) (q (q (q (q (q (q (w 0x33c42484030e82 0x143c429859b108a 0x484428812d1086 0x2fcc211860c829f) (w 0x1e6c42089450f7e 0x11d4259894f0e82 0x17440a7884709f6 0x211428788530b36)) (q (w 0x214406788490b7a 0x53e09688430242 0x5ac18882e902ad 0xb7c5f480450846) (w 0x11dc4a78841128a 0x33c42487410f7e 0x214c2cd884509f6 0x214409688430a1e))) (q (q (w 0x16ba0abc8470242 0x21ca12ec9a508a6 0x15ac42842f989f2 0x2743a042fd8242) (w 0x214420183a7085e 0x221c4f543698242 0x16d425f81a5079e 0x156c0b0853105a2)) (q (w 0xdfc0e98a3f060e 0x1b5c37482fd1082 0x1d143a6874b123a 0x212441e884f0bfe) (w 0x211417c84030b36 0x214c0908851074e 0x53c42a846d04ba 0xda43bc80cf0fc6)))) (q (q (q (w 0x586096884302ae 0x108416880c707a1 0x21041b6838b060e 0x1d341cb84af0dae) (w 0x3142e481bd02e6 0x58431880410056 0xe9c201884505f2 0x125406788490b7a)) (q (w 0x11b412e88530b36 0x210c0a7885502ae 0x48442887e3025a 0x10624a86048057) (w 0xac42280c587ea 0xae0ab812110a2 0x21141fa804102ad 0x17fa020c12110a2))) (q (q (w 0x166c1d382f91666 0x104422850f10a6 0x48442880cf0056 0x16f444a85fe8057) (w 0x166c42283a91092 0x33c015850f10a6 0x2114062812110a2 0xc42020c12110a2)) (q (w 0x1d045f482df02d6 0x104174887303ba 0xac42280cf0fc6 0x55c09688430806) (w 0x126419785ee8057 0xf140fc4041886a 0x3b407b80f3128a 0x48442884fb093a))))) (q (q (q (q (w 0x253c42040c588ee 0x108c21888430a92 0x214c2cd80cf1092 0x31e09088510a1e) (w 0x1d8c1bd8b8710a9 0xac41d80cf1092 0x484428850f10a6 0x53c00180c4829f)) (q (w 0x3cc3bc879b068e 0x126424e80ed01ee 0xac41d87e3018e 0x11dc090885109f6) (w 0x1c2c4e785fe818b 0x143c429859b018a 0x48442884fb019e 0x1b0c0bd40c5908a))) (q (q (w 0x31606287be818f 0x31442384f30559 0x55e1e383be829f 0xc3c0c9854b14e5) (w 0x104c15c82bb091e 0x1f8c14686350fe2 0x53c42381cb019e 0x31401589c51076)) (q (w 0x5840b3885482c3 0x21cc1fa85c90e86 0x21242de8403108a 0x211c0e588530b36) (w 0x213c015883b018a 0x48442880cf029e 0x33e090857b1082 0x20ea090c34706d5)))) (q (q (q (w 0x314423802b050e 0xae0968843019e 0x5da062c5170391 0x33e2a98559030e) (w 0x191415c82590575 0x53e20f8758825b 0x58646385bd0a9d 0xab20b3c66d0055)) (q (w 0x79458a416b93b6 0x291401541738576 0x111c22b8b8282ef 0x6f6132802a834b) (w 0x2e0a0e4c3310d45 0x22e20f2c48d091e 0x1acc32a41f98866 0x24243078357135e))) (q (q (w 0x26bc0e2865484b3 0x3540098056838b 0xd444d4013831e 0xfd42e44057914e) (w 0x844015425d8b7e 0xa1e2c0883e84cb 0xbe632280b10cb5 0x304a17ec4ef1149)) (q (w 0x2a9c0fb82b10152 0xbf627a82fc865f 0xcc646481b11171 0x2a421abc4310781) (w 0xda621883ab08ea 0xdae01a80291169 0x1ef4202851913d1 0x11dc00188b51352)))))) (q (q (q (q (q (w 0x84446f85bd07e6 0x23dc0a780af0056 0x234c45282fd0056 0xbf418288f6815f) (w 0x2be45284f9015e 0x1294079896f1169 0x11458b80b90f62 0xdb439083048423)) (q (w 0x1c1c07b84990f16 0x2fac30489250f62 0x22d41d5890b0862 0xfcc2ab8211080a) (w 0xdac23b85bf11f2 0x229417e88f7118a 0x155a057c0af11a6 0x1f54057802b083e))) (q (q (w 0x22d461e8556815f 0x229405788c50006 0x8c2057c2fd11ee 0x16f445f42118746) (w 0xc45d42318b7e 0x1e921c5c8cb06d7 0xab21cbc7a70006 0x22c21d1c0af09fa)) (q (w 0x1dfa1d2c8bf0006 0x10fc148839d00d6 0x242449a876f0846 0x60c3e388ab090e) (w 0x21c413d85f7051a 0x72c454859b1142 0x12541dc89690b7e 0x2b6c11b810b0f46)))) (q (q (q (w 0x4440b586490fe6 0xe8c05786491136 0x5ae001889a80d7 0x1ae1d1806b1132) (w 0xeb20c1c3590421 0x1274020834501ca 0x174423d8b3d0bb2 0x1d3438787431262)) (q (w 0x1d1448e8443031e 0xfe42dd859d0b92 0xc1401540e58862 0x8462e580ae831f) (w 0x1f1c11b84390be1 0x7dc5c6822b0f46 0x227457882110056 0x166c0b5889900d6))) (q (q (w 0x2bc3f98aff1152 0x84605786331156 0x139c108865b031d 0x2be20c7c7f3015e) (w 0x1f1c02b88a915e2 0x1022108c1050f46 0x12b4454846d15e2 0x844455828d0972)) (q (w 0x4343bf81050f46 0x29141518b2c8423 0xaa148c1f70456 0xbf40c782910422) (w 0x1ac44e87f3015e 0xa520c7c16b1132 0x16f444d8af108ee 0x15c4548439113e))))) (q (q (q (q (w 0x4143d187c7113a 0x2a1202bc8990366 0x2bc445587a3046e 0x7dc3368b8d0456) (w 0x22a444c889d0056 0x9b20d9c7f315fe 0x2b2c1ef83e10766 0x2284370800f1136)) (q (w 0x15c18281b28423 0x1ac0b5818f05fa 0x18cc15d41b3815e 0x1824108422b851a) (w 0x241c3a18435084e 0x22ac2cd85bd0b92 0x227c15a8af1046e 0x2bfc45484c903d2))) (q (q (w 0x2bc42e442118fe6 0x11ec3088769139e 0x1744108827b0f8e 0x166c0d984c91156) (w 0x16f402b8aff1152 0xbf40b5818f113e 0x1ac44e87f3015e 0x5ae14289ae80af)) (q (w 0x7c166418f8506 0x241a00fc5b907a6 0x1e920d9cb3d10ce 0x2ba108c4310872) (w 0x22fa02bc05709e2 0x143445e426d8a66 0xa561af839e8523 0x2182151c34d11ad)))) (q (q (q (w 0xd0414a43458436 0xd0654a89ae852b 0x4821acc28b1659 0xf400641218c5e) (w 0x101c081839d8172 0x168431543a38132 0xdbe1f8836e875b 0xd5a1dfc1ab0ab9)) (q (w 0x6c42d083ab07d6 0x174c1b343578052 0xa745504367884e 0x188c0ce429d9556) (w 0xe3c1c28148833b 0xca600583288293 0xf0622c84490371 0xf1642e802910bd))) (q (q (w 0x13321e9cafd0f15 0xf6e23982eb1236 0x6e21f7c6150939 0x2b620dcc44b08ba) (w 0x10c41de440983a6 0x6c21dec3ab07d6 0x2fca209c0291546 0x98c015441588c2)) (q (w 0x106651389f484c7 0x12620bdc51502f5 0x17921b9c37308e6 0x160c08b442186fa) (w 0x10c40728906822f 0x109c1c640e587f2 0x25e04b802a871b 0x130a1fcc89312ed)))))))) (q (q (q (q (q (q (w 0x24cc3ee442d8b56 0x160c33d442f93ea 0x7241bb830c887f 0x986130802a861b) (w 0xaa04fc09f0055 0x81c015420f841e 0xdde2db802a840f 0xaa04dc09b0055)) (q (w 0x16e401544438b5a 0x4ce099802a888f 0x9e20fbc1f70055 0x7f413a427983fa) (w 0x4d609a802a84eb 0xaa09ec13d0055 0x2d4401544499542 0xc3e0fe830e8897))) (q (q (w 0xaa22bc9b50055 0x252c015445997aa 0x9be137802a88bb 0xaa246c6710055) (w 0x30dc015449d9872 0x12be544802a894b 0xaa25dca050055 0x7f452e441f883e)) (q (w 0x13365e2802a8987 0xaa050c0a10055 0xc0c015432b8656 0x1ce039802a8607) (w 0xaa262c1fd0989 0x80c01540bf817e 0x134e291802a8407 0xaa1e1c3c30055)))) (q (q (q (w 0x10ec01540938126 0x1356631802a8877 0xaa0ccc1fd0331 0x88c01541fd85ca) (w 0x4e609c802a8447 0xaa172c4450055 0x185c015414f829e 0x89e113802a888b)) (q (w 0xaa0b0c1610055 0x4b4015432f865e 0x7e00f802a825b 0xaa17cc2f90055) (w 0x10b4015429d853a 0x10b651a82ac8057 0x13665eb8111044e 0x152c02284d705b5))) (q (q (w 0x8b430d87591676 0x64c1878279147a 0x2c2414682bb0572 0x4441c784b70782) (w 0x1fec24781e50c6a 0x64e26c8bd707d2 0xf040d2829b08d5 0x38425a8385071e)) (q (w 0x2f5c1f486350326 0x14c3c140e18222 0xaa40258489050a 0x22fc17f8021107e) (w 0x28d427687590f96 0x1d5433c8931055a 0x93c04685f30ec2 0x167443c88c1087a))))) (q (q (q (q (w 0x1d62025c5d10222 0x2f5c1f48111162e 0x12c417d8bcc80a7 0xc841c2846b0622) (w 0x72c198804b062e 0xe5c05587590042 0x3841c5842d00a6 0x2f5c08888c509b2)) (q (w 0x1aa010c8ad07d2 0x22b41fd80210a9a 0x12e3bb80a08043 0x10f41cb82630141) (w 0x1fec195838b0096 0x72c1988021115a 0x63a025c2ad0222 0xaa43e584890902))) (q (q (w 0x5c427088bf13ea 0x230425e86011136 0xe2c2e882ad10f2 0x24744b881cb0662) (w 0x17243a189310e8a 0x167416c80210096 0x13cc4624021915a 0x9e2010c2ad0042)) (q (w 0xc8c15d830f0102 0x1fc428e828d0992 0x1fec02580210c6a 0x8615681110396) (w 0x100c04e811d0559 0x22f414b89c90042 0x2f4463404b8eb2 0x492025c8bd0096)))) (q (q (q (w 0x19bc03a40538b76 0xf5419c82c480eb 0x11d42334081804a 0x10e434087dc8157) (w 0x2740cc84c681c3 0x4961e783d10b22 0x12ca0c7c09d14cd 0x1920c9c56f0af2)) (q (w 0x434130827303fa 0x81c012844b020a 0x4f422c804505c2 0x1960868166808b) (w 0x9fa0ccc0290361 0x93c58241a587da 0x11c55641b18b42 0x7960ff8392808f))) (q (q (w 0x1647583ed0009 0x195c1b386690025 0xbbc16a8ba500ee 0xbc1dd80f703a2) (w 0x4141ce80b90f1a 0x23c04383bd0f66 0x19bc4b889fb146e 0x1c24385808304ca)) (q (w 0x126415088e10e26 0xeac47b837b0aea 0x2234475812307da 0x125420781990862) (w 0x1441a83010772 0x136c470400588ee 0xddc22b4005800a 0x314401e878c8027)))))) (q (q (q (q (q (w 0x1ecc08280b91376 0x28e4041840b011a 0x1bcc30489710e0e 0x11dc20780050182) (w 0xeac18083b9092a 0x1609183ed0332 0x121c13f848b11c1 0x42c3f888f711fe)) (q (w 0x1446a881307da 0xeac0468b4c8217 0x23840d78199049e 0x182408888130182) (w 0x270c3af892f0dce 0x10f41d583ed02b6 0x93c091800511aa 0x7f60cc810b0f66))) (q (q (w 0x121c47f828d1205 0x1d7c49781fd08da 0x10f40ad824f1386 0x6641d5810b0f66) (w 0x444409812307da 0xc205800511aa 0x9dc5344005918e 0x2e0a085c09f095e)) (q (w 0xb9420182e30bea 0x30b41e14123813e 0x5dc0918263037a 0xb320fec09f0ff6) (w 0x7f41ff83430446 0x7f604f87fb0b6a 0xdec2a38a4d0931 0x1942e788c50a02)))) (q (q (q (w 0x247438787830be6 0x226c3a2874d0742 0x1fec1f484050b92 0x7f421c859b0b8e) (w 0x8dc2e381610216 0x232413187a702c6 0x5dc09188bd037a 0x1960fe8bbd0ff6)) (q (w 0x48e0ed810d0569 0x27c2da806508ad 0x27241d087a680cb 0x115a0b0c85f020a) (w 0x22f20b1c09f0b6a 0x7f6211843908ba 0x241c57882ad1179 0x12ec3ac42079196))) (q (q (w 0xac4027422d821a 0x13545dd822d05ce 0x7f410388c7177a 0x8dc032810b013e) (w 0x6f446482630f4e 0x16541118758809f 0x13e42f8163009e 0x13c20280450eb1)) (q (w 0x2322022c85f013e 0x303c4658acb01c2 0x1e9c3c1837d0116 0x3b408289c9021a) (w 0x13e2da885f008a 0x1e0a032c04b10bd 0x3b408684a306fa 0x8c427083048217))))) (q (q (q (q (w 0x4343c1837d13ce 0x2bc444d859f01da 0x58c08e830482c7 0x12c2ef818f0846) (w 0x4763ac804510be 0x2e42898019098d 0x168c45e837b1272 0x23142e8852d009e)) (q (w 0x232c44d88c90c8e 0x303c5dd84ef117e 0x231c26e808b09ea 0x108c1ea8591023a) (w 0x217c3ac818f05ce 0x231a027c0450b6a 0x13d444d411d9816 0x7f627b88c682c7))) (q (q (w 0xc8418d839f00f5 0x40c04a805901b6 0x58a103c75901b7 0x217c14081cf0a76) (w 0x14b40fe882908f6 0x22f446384dd117e 0x7440364163823a 0x1e0c1f489bd06fa)) (q (w 0x14b40b1810d17de 0x22fc23d8bb5118a 0x47445e88c709ba 0x58e07681fd1052) (w 0x88e46380b117dd 0x232c3fd8a710405 0x58c11181fd118e 0x3541d741639192)))) (q (q (q (w 0x247426082f100ee 0x14bc4ff866f12e2 0xec38987090a62 0x26f425183b71496) (w 0x7441c085a107d2 0x13bc462828900ef 0x1e9c3c188ad0422 0x414086862f1776)) (q (w 0x22f426e88bf10f2 0x3b40fe8829023a 0x7f40b18a71118e 0x13bc46240d5829e) (w 0x1e0c07083810407 0x217c082810d0f4e 0x3b40fe88c7019a 0x35456588cb02c6))) (q (w 0xcba06ac11d117a 0x3540a7416385f2 0x7f406640d58f96 0x22b4074802a8447) (w 0x108c21c84311326 0xae463811d117a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089819494550180372486),(1,8120885333),(2,9150454321264422625311),(3,106113677393948),(4,1966243),(5,119860593524869),(6,1081457),(9,12617678900),(10,114852565098911131306205244),(11,1843241),(13,990910679572619397),(15,66498890031601888347193396),(16,1013426477343907926),(17,139649050722388),(19,9482387620503757709397),(20,16979255381),(21,563015930360807476),(24,15033172020),(25,9002984002601856082053),(26,139102516093015),(28,17614096554156082378927494518110494726),(32,7708187196958725059795520710180941),(34,117103760244788),(35,9731907624),(37,12952797270),(39,972894627433201728),(40,292188911588520834529724375060),(41,38388007003782237653811288),(42,76473561187221734990135458),(43,106110993170504),(46,1376296),(49,123708816728197),(50,6443155520),(51,9002984002601855557765),(52,17181909217),(53,1013416027151532104),(54,279807697917627081478013059104),(57,8892344059557907267636),(58,130869171668525777130995720),(59,162390097233752822160614385888802391801481182163738641),(61,7674773364157073948808),(64,41875631369444649714490858552278712453),(66,8080543201828881580189),(69,1148554810553467073),(72,1153027618821652637),(73,990909030104334388),(75,10537312308),(77,10000310324),(79,14295408692),(80,12617850932),(82,314473344264683520846579040343),(83,9408979020801700765858),(85,124826276857168573766492198),(86,1153061709319626945),(87,131954348261448),(94,16711950529),(95,1062973771168653364),(96,103366958029716727928602697),(97,4685909879624235917343),(98,13577366650331427348521),(99,983023526356805641189376729158),(100,14966800539),(102,11274821685),(103,61146779990770190921103793021832724496),(104,1657456611449118793),(106,10805510230),(107,38388006850642805409619997),(108,869292596161462434),(109,594278926820349149864434663557),(112,314474552489441279634735104029),(114,38388007003771790615396383),(115,139654620700759),(116,136903760986196),(117,1008916273667170389),(119,124830114018639879542079575),(128,7859051652060552429701),(133,871568124267992610868434747465),(137,1157564208629350464),(138,92914571714612),(139,1130524467044843668),(140,1117015866312695895),(141,136904633532488),(142,15100477526),(143,1335399),(144,631424684523121393343195775133),(145,869299194305044625),(146,4949492317488440314551814289948725),(147,8855446083207178076304),(148,1153027620231053457),(150,75264524470953386689429556),(151,77078356151939224357576866),(153,92919806599220),(154,11342749748),(156,1139534963693428788),(158,11074052148),(159,287233222348656069942597722180),(161,108203214796074095909134377),(163,1324083581899038726),(164,8302016733900569125026),(167,704564),(168,126455515512999),(170,9445881522747256512685),(171,517249969179152948364710814578203429290028),(173,102763306749625409194074141),(174,89620130758708),(175,136903425425472),(176,398654476046398943556868243473),(177,9187564022331298029620),(179,9408924951215812640820),(180,77078024029469556333707426),(181,21103644591356310488466181659103166495),(182,14093884498192559169598),(184,7708157486397560836224291328073801),(185,633898146381118055255484154016),(186,279808000370424893023302664236),(187,869298643609600052),(189,54504919637412299927809201400625832006),(191,1022576859644922515328005054495),(192,102266259734690),(193,77380144821913825104593058),(194,124826276857168573095288894),(196,1144000075715584033),(197,12655038453846748413990),(198,66498963638431448975966341),(199,120960776315013),(200,108203546837467422681391177),(201,37782510954694210417598493),(203,77078356151944722653913250),(204,8322211925),(206,77078356174464369454448802),(209,1657386790648406055),(210,38387564200847579160420425),(211,13208400238161615642671),(212,9445881489758954471581),(215,9445881510650816250016),(216,14020088513048594522141),(217,3914940856760319666274953388064856),(218,13023964331421091987516),(219,16711843924),(220,1139542661952872654),(221,16040476847),(222,139101174472756),(223,131957436235919),(226,18112881600840249774432616872984059948),(227,1139543209829343394),(228,14020088513050675093573),(229,16980385985),(230,11990861078954968186946),(238,116011966939273),(242,2535603287145963945684598501318677),(247,124825391341390493196558374),(249,8120877121),(250,9445872482560639352992),(251,1466420),(252,9298113844446847803421),(254,11342381142),(257,16711024726),(258,136352931848312),(259,594278926820349149864434663510),(260,990895282651799685),(261,279805582297442755877427339296),(262,1646755),(263,9002857882567748780084),(264,954848891298914397),(265,77380661434356521609183406),(266,1022615853111144877463326875718),(273,65976469561397),(274,487303126865555194244120209429155826581548),(275,9999925300),(276,13577312604387119996945),(277,1148550409084076192),(279,314474552489441284032781615133),(280,15436030071),(281,1135030266232430748),(282,106389051217824415880847377),(284,9335169516063364726904),(285,14905446626656480772125),(288,1573027),(291,66498779238544706290983045),(292,15385147571205036466236),(293,115457101809206640601972815),(297,8377269068684285226894576977633350),(298,116561118437440),(300,34894767858756870447681650797276955995298635137068),(301,292183169117072673797705310239),(302,1693419988130127945),(303,9371918877475621544062),(304,106115557072948),(305,106115556941876),(306,1892404),(307,871543943390394558302225358921),(308,120960574890036),(310,139103656943718),(311,9335174003717859082292),(312,139104932864213),(314,7084401006900166230069),(319,38387564200847579227545673),(323,945894393560890520941642891334),(327,309512818362206001125912772628),(328,139103254290528),(329,3992003550497998489720630091124939186430754860),(330,8855513638850856026253),(332,38388006895679902000398401),(334,77380661164097658315481140),(335,106390158035981836896297033),(337,138555176222816),(338,2535595865248236584062326535585824),(339,311994441502579288907440308268),(340,14093884498193834369086),(341,34155954870289455863037983),(342,1843368),(343,623991300413729154540505931863),(345,9371513496330056687701),(350,9335169515514951745656),(351,4482939943200919493154118489407621),(352,2804229396311381688324),(353,983027758704023977209119711236),(355,106390084249003342296588320),(356,13221773444),(357,13355991172),(358,14161297540),(359,1859716),(363,1459208065542299652),(382,16711024712),(383,15436726471),(385,77380661164101506740518964),(386,11275280437),(388,68623971425745345577512485867504549892),(390,63144982739655388049826785218536218632),(393,115457101755155196991250463),(394,15053020595190753755202),(396,13758644356),(398,2576168111189302633407583976308806),(399,13892862084),(402,14698168452),(403,106390158035981836896362576),(404,119860929085644),(406,13577312605487772336145),(408,16913170556),(410,14020088508101261893661),(411,990909030104334484),(412,138554573168781),(413,1711436585126035516),(416,95043827731687071777910846469768328030484640278347817),(418,1008911876090142761),(419,9445602249538553487505),(421,14093884498194371059791),(422,138555177050236),(423,120960574890132),(424,12618144968447303024727),(426,124826276857160326758129737),(427,1531277205459083284),(428,127006546477231),(429,1116998271979421749),(435,309520072249205631669158674492),(436,38388006895680451890552864),(437,1144030862041358423),(439,29319919505397218072068104),(440,38387564133289735922196488),(441,106389641527147773028917327),(449,1008876141962584151),(454,309520676712101926535529283616),(457,309521885637935051963451965500),(458,1148554810284843170),(460,3579064714900919623712),(462,972865490375549041),(464,37783396506501086663909393),(465,1121513415740891249),(466,126458065264742),(467,11275280449),(470,314474553079750605192651513876),(478,102763306875732796166021188),(479,33854018585804027585839148),(482,139102449565760),(483,1842030525603495980),(486,1008911880922538080),(489,8855337954478413062225),(492,1148557009912430812),(493,3579064714900919623688),(495,1540282755513507910),(497,972883632921411720),(498,539068416266718458408634578121970246172713),(503,314470019017617731374748778528),(508,170160791926406762045179126039183645704224),(512,869289845570257029),(516,792320012706673068033370742801),(517,16643981364),(520,309519165997544756919897989124),(521,102762974703728482190598164),(522,9335025395928023670917),(523,117111881220245),(524,2576175538829538359203331123642448),(525,1148524020469465248),(526,8892267498363100954760),(527,1089588),(528,106389051208817216156065809),(530,9408979015304142626978),(533,1126026914731540658),(535,314474553079777631738687561757),(541,959382182504898612),(543,138004548583588),(545,16712114228),(546,14295531572),(547,16443416628),(548,77378373754321719448969268),(551,14093884489946221633567),(552,1148548761762906278),(554,314473344264683517546634403869),(555,134153036267572),(557,14020088513049064284205),(561,1153058408301576358),(563,15237582624166085640230),(568,2393564522011669832017055712534545),(572,34714655890159940847455291351662394338821943017516),(575,14020097521899533074492),(578,4685909879623765975069),(582,9999908916),(584,1121528811319738525),(585,4686035998006323879967),(587,140204712665248),(590,11342610484),(594,11007066164),(595,12618036868861905264713),(596,1693422187489181784),(597,21104030026474907640352229460342906940),(598,9408924972110560370878),(604,1148557009375518910),(606,14020088513050473570349),(607,37783470270965980770877486),(608,517249969260299925194123394567616422330397),(609,864795044049289269),(610,76776124638414546013970485),(612,1148550409084018848),(614,106114818744372),(616,124826276893197370785456201),(617,14295523380),(625,16711024742),(628,1148555357356351678),(629,14020088505352482988085),(643,103367843513966311968006217),(644,9408979020802640289954),(645,4685981958111478079561),(648,106390158108042179712901137),(653,2292167330180577269167739554357280),(655,16980148387),(660,1135039063399170220),(667,12618144967897949864023),(668,38386973837479377283588127),(669,314470926191611300160465256496),(670,1892515),(673,34155954870293305093595168),(680,126035128817741066922393660),(682,126035128930331057606770765),(683,1966212),(687,309519165997544756919495245870),(688,1148520720860758178),(691,1008916275814670423),(692,972894628239089800),(697,4612231004565740871740),(698,279805582297442758076450619465),(703,9335178530960543686844),(706,1022438075987951764),(707,106389051217824415410790417),(709,8117540287060575944836),(715,139104865648760),(716,99135717634043377827258436),(724,115457101809206639528173615),(729,886442145340542829721786572870),(742,115457101809206639326847023),(748,14093884494344268259387),(750,1139543209829220497),(755,140204712779969),(757,8859361365),(763,106115691282594),(764,9408979022454189424813),(765,16912449588),(772,3383639),(777,1135030266232471759),(801,15237474527328661594185),(810,277331515939624790701357154348),(816,314471832406338143370275766292),(818,3547445),(821,1080925489730412631),(826,13577312601638340788271),(827,13577312605487772540976),(830,14093884489946423287870),(834,9371594577066536214561),(836,3252519),(838,3350823),(840,1751958533056086060),(842,1783483730447679532),(847,2039848),(848,16710639669),(850,7121298999746992775313),(851,1121528263174127700),(852,12618036868861905264725),(854,106389051208817217095868447),(858,14093884494344268242975),(860,136349979156600),(861,13577312604386918735920),(864,3547457),(870,14942340130748496445506),(873,2576145825245727513670405222178824),(874,3481929),(875,3514697),(878,14610298737421724516418),(881,14228160596),(884,3481969),(885,309521886043754414385807376404),(892,3514711),(894,12885983296),(898,16912515196),(903,3514721),(907,3383655),(909,3449191),(910,3481959),(911,1153060609002537147),(917,15436120166),(918,106390084249006641502658592),(921,7859051647112414560389),(923,9482747976646218530880),(927,15033466976),(932,103366958043230825345597513),(940,1081430),(945,38388007003775089955758153),(993,67),(1006,14020097521897922011165),(1007,9408956494009484279928),(1008,633902378470284644474674446456),(1010,9187577558966287073376),(1012,15237506057473855512646),(1013,7707850503867137802206320746463292),(1014,1117012568181407864),(1015,37782732284096247601995805),(1020,299617157098894243277373513760),(1022,115465033918161135642280023),(1024,5111662443288506612881889172095008),(1030,14093884498193632993367),(1034,314474553264218049226603929629),(1040,140204713058524),(1043,2576168112700238546999185020272672),(1046,23386847573716867638675983199865405436332635308064),(1055,14093884496544566927454),(1067,136904230830152),(1068,954873080286224471),(1082,13208620922791908884550),(1088,140204713124056),(1089,5172633490888915223061776657211474),(1099,12618126954048994869335),(1105,9445876986155971248156),(1142,140204712902849),(1154,123159530381401),(1155,4686036011202275639356),(1158,240188780625143527393370308625),(1160,1148524020670759074),(1162,106390158108042179981795401),(1163,13023932792477925957714),(1166,3416445),(1167,3121505),(1172,1540282755513507891),(1173,309521885637935051961304080413),(1174,33249260465046087939964966),(1176,3383679),(1179,3121521),(1184,119305065365576),(1191,4464634540025644245065),(1192,1157565308677881920),(1194,2271904730338006202848682145497134),(1195,106113677393950),(1199,2892119),(1200,2576168112700718175857000131002400),(1205,1157494381789249600),(1208,3416405),(1211,2393564522011669832017055712854048),(1215,136354877857879),(1224,106113676853276),(1228,106389051190802268360810527),(1230,3137905),(1233,139104663568468),(1238,99135164195684672269000721),(1239,262470492037476332793191841836),(1245,16644079736),(1246,119305065381960),(1248,140200551743650),(1249,3514709),(1253,88521222914112),(1258,1148557008301629628),(1260,4204022622071227701916505867201507861409112134),(1262,1081374),(1265,1153060605781213341),(1266,1324083581899038729),(1267,299617157098822182934153920544),(1272,972865490979455109),(1274,14093884498193834369118),(1275,3449175),(1277,3449161),(1278,240188780625112002195844497416),(1280,240188780625112002195978715144),(1285,1860038329056813126),(1286,262470492258846274375257702404),(1290,2535603292888472287334577115463712),(1291,6493974569610130817105),(1293,99136086609457797950652424),(1294,103367843486943064869191750),(1298,129661980135623791594889289),(1303,102762273731957281459183645),(1305,2535588435190149223542019976560672),(1310,1148555905367113890),(1311,13577312605486161862673),(1313,99136086609457797950652484),(1315,869296994543485073),(1323,900799097895395409),(1329,29319919509905216216023072),(1335,123314603042287727034376258),(1342,106389051217826615441072201),(1349,96718234826099057001496593),(1350,7084252354570109820981),(1353,869298643609600157),(1355,9150454357554480742416),(1356,37783433260371048564957213),(1357,2576175540340474259280834415018016),(1358,13208400242012121096262),(1365,77380661164111952100982929),(1368,314474552157359355011298205716),(1373,314474553264290115618882584624),(1377,136904298897601),(1378,16443228326),(1379,631419243840446821342454792354),(1381,17046446175),(1387,9445602257235269124253),(1392,85771571437601),(1393,12618036865563303231561),(1398,9408924972108614082722),(1400,109959283744857),(1401,12618104425605497544774),(1402,886468435639836381607833034825),(1403,35062649212482430412857364),(1404,38388006895680449608409117),(1407,1139543209829220512),(1408,9445818439363231744157),(1414,138555176222832),(1415,14130629332913497563162),(1416,1711506404651393084),(1417,126455716839591),(1419,972888031169323141),(1420,623996742056093833370596147360),(1428,9445881522748464136354),(1429,14020088509750529458235),(1431,14020088509750529450013),(1437,140200686010534),(1438,4686036011202409857086),(1442,1080973869248733255),(1455,954832946366963796),(1458,5111771402567281864138860839272596),(1459,9408965508355497230498),(1460,11946737727),(1461,8855337954475728314409),(1462,1855549574849921112),(1465,972894628238917765),(1471,2576128491667288936085707345477676),(1474,1153027620096835759),(1486,7822068058931142991945),(1489,13614134027244725207072),(1500,106389641527148872808988745),(1501,17181909205),(1515,116561655308377),(1522,309521583406480148304010412061),(1523,106389641527148872540086289),(1524,120960574890117),(1527,139104932790465),(1531,547233272554991255436640575520),(1534,20771581045703950444968155034079952928),(1543,139104932765889),(1547,1148557009039925461),(1551,1013427027099844741),(1566,1013427027637182597),(1570,2576175540340953888138649525747744),(1576,106389051217824415410806801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2507254 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ba111c223029d 0x88c42f80d5044e 0x110c22b422d918e 0x1562113c8c7044e) (w 0x174429685f3126e 0xe0403b808b1196 0x23140e0878301f6 0xa2c09682bb0892)) (q (w 0x21e45dd88ad0b42 0x47445e84dd117e 0x110c06a81fd1052 0x8b4464802b118e) (w 0x89c3fd8177046e 0x27d203bc22310be 0x17cc3aa89311596 0x1744015811d117a))) (q (q (w 0x22fc465822d1192 0x22b2015c8c709ba 0x231401585a1008a 0x8dc03b862f0c8a) (w 0x231c11688c9044e 0x1d62015c22310be 0x22b4074804f013a 0x2fba03bc8c70446)) (q (w 0x20541f788c907d2 0x232c07985c10a5a 0x9ec14687cb1596 0x1b2074c4dd117e) (w 0x76c565837b15c2 0x7d41f489bd0382 0x35431d8bef0576 0x22f4305822310be)))) (q (q (q (w 0x137445f852d023a 0x56414741db918e 0x13d444d83f70cee 0x93c3ee875d0dd2) (w 0x22fc29681db1192 0x32c0fe882909ba 0x1dc21980e9011a 0x22f4111885f0056)) (q (w 0x232a015c8c7023a 0x1fec2a6802b072a 0x80c463822310be 0x1244462402b918e) (w 0x231c111885f0ff6 0x1062074c02b0f4e 0x226c1bd83f71596 0x137445f860b09ea))) (q (q (w 0x22f421880e9118e 0x4844658077023a 0xac3d380e90a9a 0x7f406a822310be) (w 0x14ea03bc8c70ff6 0x7044de8acb04f6 0x9ac4f18bef0572 0x14b403b88c90c76)) (q (w 0x22f43fd81211196 0x88c42f80d5023a 0x3a42a6802b0f4e 0x231c26e88bf03fa) (w 0x1de2fe85288057 0x35601581f30089 0x41415b82371001 0x12e423684e501da))))) (q (q (q (q (w 0x1fec25681af15da 0xa34025802b0c66 0x584278889a81d3 0x8c43fd80a71192) (w 0x1e0c01588c501d2 0x3a40c1885f021a 0x217c4628633051a 0x13240b9411d8ff6)) (q (w 0x1fec14680e9023a 0x3a6462885f0c66 0x4ec263819f0049 0x4860c583e6823b) (w 0x13e427a830506b5 0x1f5c24381208277 0x8cc01a88e111fe 0x8644bf81050282))) (q (q (w 0x17dc02780b9187a 0x2d9c09d8297015e 0xea42ca858d0602 0xba426f84f109ea) (w 0x4741a7836306ca 0x101418884170596 0xb742c8820d03ba 0x1dc107404f8b6a)) (q (w 0x474027813d017e 0xc5c20b82cb069e 0xc442c885950b6a 0x8340ee840509e2) (w 0xc4426f82ff05ba 0x8340ee840505ba 0x1de19e8468809f 0x1dc5f484f51375)))) (q (q (q (w 0x8341da804f0292 0x3341f1886a817f 0x101405f809909ea 0x2fe27c820d03ba) (w 0x2fa066c1c30ce9 0x4942bf40bf860a 0x16d419481b9067e 0x181a090c3b50b1a)) (q (w 0x1562092c5b5024a 0x4ee29684751746 0x4ec09ecb6711fd 0x3ec0e882cd023a) (w 0x23dc470878d0f66 0xc14015883511aa 0xf2c21185910b6a 0x4762c6812508c2))) (q (q (w 0x1ecc07d81d10275 0x235447b88e10f1a 0x2da207dc02b106a 0x14b4055867d0282) (w 0x1cbc09e89310b2a 0x23843c681d10ab6 0xac41a88d511ee 0x4742898525060a)) (q (w 0x4841af838906ba 0x2fc27a84f109be 0x7742c6840505ba 0x834027814906da) (w 0x4f2055c4f9076a 0x108c09c846101f6 0x186409d88fe817f 0x1334435865101fe)))))) (q (q (q (q (q (w 0x108c1b680bf00ee 0x74447088d50056 0x2fe41a88f70f1a 0x1c3c193868510dd) (w 0xfcc2e489e70e9a 0x1dc2cd84cd079a 0x108c1b680350bf6 0x194206ac23101aa)) (q (w 0x11401a8077099a 0x2fc06a8619074e 0xd7c1c4835d09be 0xcf427a8329070e) (w 0x52427c80ab04d2 0x16542c883b5009e 0x11616e820d0b1a 0x101402280330aad))) (q (q (w 0xca2019c4f10b6a 0x270430d4045876a 0x182449887fc809f 0x11d42968c4480ef) (w 0x1c5c54e83dc8157 0x11cc29782f30c12 0x182423a87fc817f 0xdf411a40d59262)) (q (w 0x3fe23d86b481f7 0x47645384a7118d 0x26ea090c18511c1 0x162a092c597013a) (w 0x165c2298813031e 0xfa41808119024a 0x84c2618602824b 0x138402e413b8bb6)))) (q (q (q (w 0x286050805c827b 0x1ed200ac5d30029 0x232a0a4c21103f2 0x6420acc8bb0052) (w 0x1da44fb871b15e6 0xbb409288fd13ea 0x23fc47080e704fe 0xa43c14161918e)) (q (w 0x171c01541738f02 0x4d609a805c830b 0x18420c5c37f0451 0x47c4014191961e) (w 0x4345ce89e6833f 0xf4a0dcc59b01da 0x11d459e41c394ae 0x11dc3e441db87e6))) (q (q (w 0x642ab41dd915e 0x134c3fb40198172 0xcec1b984c083e7 0xcc45b41f58872) (w 0x247438781f483f3 0x166c2e487450e9a 0xd2c4ec41f587e6 0x1d0c49883f50906)) (q (w 0x4b60b1812c83fb 0x17dc20f840b0aae 0x576009826102ba 0x241c0dc81671175) (w 0x6840fa88b500ae 0x1f0c0f987a502ee 0x53c1f985bf046e 0x98c0de85fb0422))))) (q (q (q (q (w 0xc40ae80030026 0x6ec441415d829e 0x15cc2f980230b9e 0x1d1448e81f7120e) (w 0x16fc2cd83f30b92 0xbb406386dc82c7 0x1ec43d180bf06f6 0x10d421382690f56)) (q (w 0x2c440b184230872 0x1d0c3a6891d0dae 0x1f0c1f985c90e8a 0x17dc1dc8263046e) (w 0x53c2df844504c2 0xd640de85fb0b36 0x4c0ae84d302ee 0x7a063c03103ee))) (q (q (w 0x134401181670162 0x108c21c87430f56 0x15c018816304ba 0x53c2cd80c70a9a) (w 0x6f42fd8263046e 0x9842fb84450772 0x574269817706b2 0x6200fc1f70026)) (q (w 0x2eec09684070562 0x57426985f7088a 0x7c205801304c2 0x4c24e82ac8027) (w 0x53c001848c8027 0x45415640198026 0x27c0a784ef116a 0x1cc47b401f8026)))) (q (q (q (w 0x64088811f003e 0x66009809b001a 0x36009809b0019 0x4c04d80571375) (w 0xc0400fc00d05fa 0xc624680128047 0x1c5c49881a704b1 0x1b9c23e851516fe)) (q (w 0x6943758251047e 0x10f4558841305da 0xeb446787a9113a 0x16841d585c50ba2) (w 0xf1a039c0eb0332 0x17406280cd165e 0x1ba43af82d3062a 0x4fc2378473004e))) (q (q (w 0xdec2ba86ed1386 0x1edc15988ab06ae 0x18bc03988d911e6 0x3ac0cc85a10756) (w 0x1ce1088660804f 0x302058c1990b42 0x104c37386090706 0x25c04180b10f52)) (q (w 0x16841d58013013e 0x8c01880eb0332 0x3417e82ed0032 0x2d404540b1829e) (w 0x4c3f288d902ce 0x342218019023e 0x2d40458aca818f 0x26b205ac4430026))))))) (q (q (q (q (q (q (w 0x59c02e878b0386 0xbb408f8303053a 0x30405a86ed0daa 0x20c1ab86e70c12) (w 0xeac00682fd0026 0x53c011803101d6 0x1f6c05880c70032 0x1b9c30480c108ee)) (q (w 0x20c05880c706ae 0xc407583ab0026 0xbf400c814f0046 0x1cc47d4023801a) (w 0x8c322862f11a6 0x20c00682fd05da 0x64009809f012e 0x53c01881990b42))) (q (q (w 0x20c1088af6801b 0x1684009809f012e 0x7c0a780310332 0x7c00188d4803f) (w 0x53c00c8031001a 0x53c00189ba801b 0x4c24680130136 0x137404d872a8033)) (q (w 0x3600680130032 0x13740cf84ef0729 0x227401d86d28027 0x1e140e084f501d6) (w 0xd1c56b88d300ba 0x1ea446c84910122 0x67c0038069119a 0x15d200cc01309ba)))) (q (q (q (w 0x7941d6401f9596 0x7c47285d108ea 0x4c1d584dd001a 0x8e1bd843107d6) (w 0x70c3a4895f064d 0x11d4248834711be 0x13740cf80231146 0x10c41f580130756)) (q (w 0x70c20c40238032 0x22ac2a68475068e 0x67c01182fd113e 0x10c41f5801309ba) (w 0x13bc3d840238032 0x1eac3d187b70a16 0x414011403189ba 0x13d400c80130062))) (q (q (w 0xfac2e280aa8033 0x1eac0a487b70f62 0xee40768105000e 0xe743b840078bd2) (w 0x1064041840d0702 0x10c423a83ad0062 0x1ea43db87b107d6 0x191400386470f56)) (q (w 0x8e26e80130032 0x25c436482d70779 0xbdc3b383790002 0x142c18e883f0832) (w 0x174421883ab0b4a 0xfac1d6808f08ea 0x227c206839c8003 0x13741c0837b0f0e))))) (q (q (q (q (w 0xc448b83268063 0x11d41d680830002 0xfac1d587c30b86 0x103412f40018862) (w 0xc400f88aa8063 0x3414b80010e6e 0x6432280070756 0x10c401184dd0026)) (q (w 0x16a42ec81568003 0x1db42f9845b053e 0x1be448e85550e0e 0x11d450e86f30c12) (w 0x239c17685c30ba2 0x417e88fb11be 0x13743e183eb0862 0x4c1d5800d0b4a))) (q (q (w 0x9fa000c0190c8a 0x137446683ed0706 0x215c323864511a6 0x64323800111b2) (w 0x13d401340018026 0x13dc58940078c8e 0x1f0c00382bb08c6 0x9ec4ab83e909ba)) (q (w 0x32c4fa82a9090e 0x2341d5824f1562 0x17440d887551262 0xfb408d8001001a) (w 0x93c1d584dd1562 0x1e0068001011a 0x4c00380bd11b1 0x137457b88e4800f)))) (q (q (q (w 0x1c17e80d70b4a 0x10f4006808d0026 0x13bc47d40078002 0x270c3af87dd0033) (w 0x340008a2f0026 0x7e00383eb0756 0x2cbc27a84791155 0x1f74472801f066a)) (q (w 0x1b9c4e187170ebe 0x10f400383eb145e 0x13743e18001049e 0x4c1d5800d0b4a) (w 0x1ba000c5c70056 0x78c200807f06c2 0x1e01e810d02de 0x4e323862f11b1))) (q (q (w 0x171c00081990055 0x7e01983308003 0x7c454850b1619 0x16ac203808b1202) (w 0x137419888e30546 0x7e60785c70056 0x7c000c001036d 0x8e0198000803f)) (q (w 0xac2438ac30f99 0x400f85c713ea 0x121c05e87cc804f 0xcc57a889c8063) (w 0x170401882ad0002 0x1da438d89f70a5a 0x171c015802709ee 0x70c5b58aba804f)))))) (q (q (q (q (q (w 0x1f7401187a30746 0x11d42858767123a 0x174013802b101a 0x342e0852d09ee) (w 0x1534000801f0b8e 0x3dc5fb818e8047 0x1e1c3e7872b00ce 0x41404c83a30172)) (q (w 0x2b0c46684070b56 0x1d7a013c4dd0002 0x1eac3ee8439144a 0x3401583f1004e) (w 0x2b0c466801f0b8e 0x8c26e889f0002 0x9c2e1802a804f 0x11d401540278b8e))) (q (q (w 0xc401980268063 0x171c26e8ac3119a 0x138c011c0230002 0x1ec40e180e0804f) (w 0x340768105021a 0x24ac1f8802a80cf 0x11ec2e885c7001a 0x8c17e84ef0faa)) (q (w 0x1c1c6284069803e 0xf7c01e86090f16 0xac5a2855707e2 0x1ec404c80b90602) (w 0x1f5423d806700d2 0x420385c709de 0x9c01182fd0602 0x2b0c4694027803e)))) (q (q (q (w 0x8c2778001004e 0x101c04580190047 0x1f6a00cc0010b56 0x42d584070116) (w 0xe8c0c440278046 0x11dc5f384a10f22 0x4c1bd83f1004e 0x16ac203808b1776)) (q (w 0x9e00c80230002 0x22c01180331156 0x1c3400085ab080e 0x93c21c833a80cf) (w 0x5140e4803880d3 0x286c2bc83b30762 0x1d240f78307017e 0x2474304837b07e2))) (q (q (w 0x1c2438380131596 0x168c3e180271776 0xbb436a85c511e6 0x3400f80331156) (w 0x8c472801900ce 0x16ac203808b09ba 0xac27b805d0002 0x31443b840018b8e)) (q (w 0x425488d48027 0x7e17387ea8033 0x8e07e80f90f25 0xb24013c53d033d) (w 0x19e382851f0073 0xc12037c4fd00b9 0x1fb2039c55709e6 0xc942ab807309de))))) (q (q (q (q (w 0x20e033831f0632 0x662045c3f50249 0x5f4042408d8532 0x23e2d3819c810b) (w 0x66200ac5a10029 0x1cb40cc40919532 0x2ae0848346812f 0x1732058c3f10731)) (q (w 0x7dc06c40b58b86 0x3061f883da817b 0x14a063c505054d 0x1fbc0cc40538b36) (w 0x33628289548197 0xafa06bc5030ca9 0x11cc1b740d980b2 0x2fe2e280be81c3))) (q (q (w 0x5c208ac0f50811 0x11421d411b8b42 0x47e2b885b2808b 0xa1a092c3690331) (w 0x61c0e2412d8b82 0x5260ef805c828b 0x1720a7c1e100b9 0x75c02e41318262)) (q (w 0x5760f3805c82af 0x1720b1c1e900b9 0x13cc02e416789fe 0x5f627c805c82e3) (w 0x1720c3c4e700b9 0x7ac02e418989da 0x67e0ec805c833b 0x172026c04d00b9)))) (q (q (q (w 0xfc02e40438086 0x4ce099805c807f 0x1720a5c14b00b9 0x4dc02e414d829a) (w 0x1760b2805c826f 0x7c20a8c15302a1 0x16fc0fe415382a6 0x1c7c5c2818082cb)) (q (w 0x19c31f81bd038e 0x1c1416780390272 0x1bf2033c5570106 0x5c44dd80670442) (w 0x2172033c55709de 0x60a041c85b0066 0x12a40334139851a 0x1ab44ee40678b7e))) (q (q (w 0x1cfc033874d0e1e 0xf5404984030846 0xb3418c831f008a 0x27c37e82410eb2) (w 0xe40398447001a 0xe42f586e28073 0xe427789ba8073 0x16d426340398aae)) (q (w 0x19e10e886c808b 0x1ce26e800110c5 0x2cea049c43109d5 0x144c0c5409f829a) (w 0x75428a86ba8307 0x1a44380869b0882 0x10c60f41a1878e 0x3be0a680ee834b)))))))) (q (q (q (q (q (q (q (w 0xc3412780370341 0x26bc23f85ef0082 0x87c10e859f0abe 0x1d0a01bc5d1097a) (w 0x167c1fa825d01de 0x2db20d0c487043e 0xe20d3c5bb01de 0x69c2b381a5834a)) (q (w 0x68442d80031132 0x87c10e859f090e 0x2b2c0d287cc8343 0xc1fa87c9034e) (w 0x87c0d087c70f82 0x686305859f043a 0x1a541618351006d 0x1ba41428283097a))) (q (q (w 0x18241aa86d70e1e 0x1d2c2e88b3d123a 0xfd43a287430e9a 0x97400188e3090e) (w 0x9b43e7889f11b6 0x1f0c2dd859f0342 0x22a401a8898806f 0xc296805304fe)) (q (w 0x8740d2885a8343 0x21641fa8567002e 0x1fa43a141a18342 0x1f1c1fa82ed04ba) (w 0x14b42cf81a1090e 0x4c402e4037806e 0x19610e80648343 0x22f20d8c0331209)))) (q (q (q (w 0xd120d8c1b10ace 0xe20dcc8d50002 0x1a7c0dc81bb883e 0x2d920d8c1b111aa) (w 0x160c2c685e10152 0x4ce09984448373 0xe20dec06f11a5 0x2dcc01c41338266)) (q (w 0x218410d81ba838b 0x23520e3c69f0002 0x4ca0e4c1c70442 0xc0e488af043a) (w 0x190a099c1c711aa 0x16fc2e487430706 0x235414888d70b36 0x6f20e4c1b1038e))) (q (q (w 0x22743e6848713ea 0x17243a189310392 0xa4446b859b0b7e 0x87c0d881c711aa) (w 0x23540998861001a 0x4d42524133838e 0x1f3424381a6826b 0xa4446b859b0362)) (q (w 0x4cc46681c711aa 0x6f60218038834f 0x23540d3821f04c9 0x4ce09988cd038e) (w 0x26e09a809b0071 0x8740e388d50442 0x4d60e388d510c2 0x682003c05b000d))))) (q (q (q (q (w 0x5a401c81490086 0x5342c485930b2a 0x6242744169813e 0x5e42c78593158e) (w 0x5a404f814d02de 0x1ffc10f809f851a 0x4cc46c81c711aa 0x11b44a7400d801a)) (q (w 0x1d0c00c416988a2 0xbb40b4852b0fd2 0x6c41468033113a 0xa4446b859b0b7e) (w 0x34466813311b2 0x71c46a8003115e 0xcc45740198282 0x71c46a889d0006))) (q (q (w 0x133c2be8ae28267 0x12a43a186090e2e 0xa4446b85bf0362 0xbb40e388d50032) (w 0x4d400688cd0266 0x5dc0a580bc801b 0x2c01c401984c2 0x2f60e5885c8017)) (q (w 0x1e200cc0190141 0x15640e0807d052a 0x228203cc52b037e 0x3445e407d81a2) (w 0x95410e809a8143 0x34617a84ca8137 0x62099c059142d 0x4144f840098012)))) (q (q (q (w 0x10cc07984a2826b 0xe43e581350f4e 0x1d34387809b037a 0x2f5c118859f0b92) (w 0xc44d88c506f6 0x171c2078003117a 0x153400180e8826b 0x26c14b813502d3)) (q (w 0xbb40ee8a0a826b 0x22b42e487431132 0x2f5c11881351162 0x28f410a41358b3e) (w 0xa3415d814902ae 0xbb431a80270222 0xc44c8bd70042 0xe942e487430042))) (q (q (w 0x8c404d859f026a 0x26c004811197ae 0x2604d829702d2 0x44400487f70031) (w 0x74c19640098136 0x26e58b80388033 0x4461d586f307c1 0x95209ac1ff06ad)) (q (w 0x14bc0684169843a 0x145420885770582 0x154400a833b0be6 0x1a92068c91d0862) (w 0x5f4004416f82ba 0x11dc1d584708013 0x27e013809e82ef 0x1ea0bcc47717cd)))))) (q (q (q (q (q (w 0xa34094407b8722 0x686146886c8313 0x4020d3c23d1655 0x27401c4101826e) (w 0x71e1228a8c837f 0x8c3ce80f30f81 0x74e08282b48393 0x11ec07f824b135d)) (q (w 0x75e04c87aa83ab 0x76647c84311169 0x77647184311161 0x1fa0abc1571709) (w 0x2ac02c803f0ac6 0xfe01381630212 0x16412b80c901b9 0x28e0518109048e))) (q (q (w 0x14ac16881170c41 0x2b5c0a485f68193 0x113400540dd804e 0x9c488400b88be) (w 0x45e01381808213 0x2a4a0a4c0271479 0x9c56b4181804e 0x7860138aaa83bf)) (q (w 0xb320f2c027148d 0x9c57641e7804e 0x7ae0138afe83d3 0x2ca20f8c0271601) (w 0x9c5b341f3804e 0x7de01385f683eb 0x10920cbc027032d 0x9c09741fd804e)))) (q (q (q (w 0x29e01380a6825f 0x142202ac02700a9 0x9c2ee41ff804e 0x836013858a8407) (w 0x2aa0d4c0270351 0x9c0d740ab804e 0x13e013804e835f 0x4e2047c027011d)) (q (w 0x9c2b04139804e 0x83e31981a8804f 0x1eaa108c63303e1 0xd02109c7cf090a) (w 0x174423a8427086a 0x88601985968433 0x238409780ad0579 0x12840778706815b))) (q (q (w 0x23fc285847511c2 0x23dc1bd84950232 0x2b2097c8a7118e 0x4bc31487d70556) (w 0x66447e89a30b2e 0x2b647b88a7118e 0xc623680310471 0xf94161800f1375)) (q (w 0x39c1a887d70d6a 0x23dc475888d11fe 0x4be4988609114e 0x18a42f381fd0fc1) (w 0x1c1c38686e9025e 0xc42a184a111c2 0x165c43580b1015a 0x1254463811911fa))))) (q (q (q (q (w 0xc647b88a706f6 0x1184056c2091375 0x3dc3d9878d04d6 0x21ac01887d701e6) (w 0x165c01988fd0b2e 0x224100403191fa 0xc2429b89290256 0x1c1c17686650c12)) (q (w 0xdf46288a630e26 0x3b4082878d0f66 0x4640f582030fae 0x153424a888d114e) (w 0x22611088c708ea 0x23fc0cb80a70271 0xc408981710112 0x231c47e81991346))) (q (q (w 0x247c5dc403190d6 0x2382044c4390fba 0x4ae28580a7827a 0x4e647b88a7118e) (w 0x65e46384770fad 0x15640bd852f0399 0x79c19b417b8ab6 0x1c43c680db0132)) (q (w 0x10d421c87b302f6 0x1264168802f0846 0x1ba438385990616 0x47437b86090daa) (w 0x2234470854305da 0x125408c836711d6 0x231c47b88a706f6 0x17ca038c3b90b46)))) (q (q (q (w 0x1c1c48e8609112e 0x1c20e6cbb90e12 0x1c609c88ff013e 0x10c41c985710399) (w 0xdec0cb8071116e 0x21ac24a88a70232 0x231c47b80310b46 0x29f4066407182fa)) (q (w 0xf7c1a880b506a6 0x24c406a870f023a 0x1f743aa875f0c12 0x464453888d0872) (w 0x23fc23a80e7092a 0x66c0844139918e 0x4340f0841d0576 0x126c1b6837d0f1a))) (q (q (w 0x238408e86090e0e 0x464453816309b6 0x6f43198495118e 0x153421c80f30272) (w 0x42646387d708ee 0x31443c6803f1375 0x23820cdc6090e0e 0x66c08e81e1830e)) (q (w 0x11dc24a8119114e 0x83a0cdc8c70fae 0x2d406641e782c6 0x10d4176893101aa) (w 0x28540588a630e0e 0xdf407b8c5106ce 0x1eca05ac5d108ee 0x15a2084c1090336))))))) (q (q (q (q (q (q (w 0xa945fe419b880a 0x1c4037810883fb 0x312038c03110d6 0x752062c4bd126e) (w 0x144429a87071262 0x1f5c0e0878d1576 0x10d408281df0156 0x7341b380c50f66)) (q (w 0x192c23a85d10112 0x23ac44688ff01ce 0x231c08c85a30bd2 0x23dc453837b092a) (w 0x7340da8498818b 0x324036410986f6 0xec0e880f713fa 0xa344dd80db0f1a))) (q (q (w 0x10c445b809906f6 0x42421184390f66 0x229c24a811908ee 0x1f5c46385a311ee) (w 0x28344fe40c5818a 0x1e3401d80f70182 0x3144dd800f0146 0xdec1b388eb111a)) (q (w 0x10c445b84350846 0x11dc08484390f66 0x229c24a81190fae 0x28e46385a311ee) (w 0x28c2ab80b30035 0x4242118431116e 0x229c08c87d708ee 0xc42d1886b092a)))) (q (q (q (w 0x6e46388f700e2 0xfac47f80e70955 0x1c7406840718862 0x14437986f7010e) (w 0x168c470897f0d52 0x137c21888c707d6 0xcc45b89bb001e 0x1f5c46384770602)) (q (w 0x21e1f581f880a3 0xc447b80510035 0x1642b1841c8037 0x1e3408281f11376) (w 0x23fc09c80b50f66 0x229c2a685a3111a 0x231c3eb84950232 0x28e0f6818880a3))) (q (q (w 0x18243838c510f1a 0x125408c88a7023a 0x2ce31988c708ee 0x1ecc21c80f303f9) (w 0x2cc47081e90352 0x4642d180510c66 0x231c3eb8477092a 0x1e3401e89ba80a3)) (q (w 0x168c44688ff016a 0x231c24a8119114e 0x6a405b81b8807b 0xa340d788b70c36) (w 0x2384002853f03d2 0x1f5c01e86330166 0x1254453854d0bd2 0x2c5c4dd403d80a2))))) (q (q (q (q (w 0x2be44a087b3020a 0x168c46388ff00e2 0x4140f840518602 0x3dc0fe84390f66) (w 0x14431980a30f1a 0xf42d188c70fae 0x6c01e8087032e 0x6e43588c70062)) (q (w 0x12642ba82490e11 0xbb4500403186f6 0x1462f68218807b 0x128436683550e0d) (w 0x34c11d84370852 0xae2038c37b08ea 0x23da051c64b01ba 0x231c47f88a70256))) (q (q (w 0x154290882c8167 0x55c076827b03ee 0x268c08981eb056e 0x58c23a88fd0332) (w 0x1c4dd405590d6 0x1db43878c510f1a 0x9ec0fb816d0fae 0x15412787b303a6)) (q (w 0x8dc43580b302c6 0x125408c88a70036 0x231c47f847501ce 0x1c429a80d4800f) (w 0x41425087b30e0e 0x21ac475888d01da 0x11d424a81190036 0x156453837b118e)))) (q (q (q (w 0x128429a80770e0d 0xdec23a80d300e2 0x16541ac815280e3 0x740fb83d7056a) (w 0x38c4dd820900c2 0x15403887b30132 0x21ac475888d0846 0x125408c801b046e)) (q (w 0x23dc28588e1000e 0x268c2cb88a711fe 0x76463819911fa 0x1c341aa86e9025d) (w 0x46400e89150e0e 0x23dc0038475092a 0x7645388ff118e 0x9ec1b88051104d))) (q (q (w 0x1f5c15c803b01ee 0x1ecc05581050f1a 0x93c11e824d0c96 0x23dc00e85e90ba2) (w 0x8dc43588eb111a 0x125408c88a70036 0x231c47f847501ce 0xc24383401d800e)) (q (w 0xec1be8587007a 0x4143c6800f0f66 0x7ac10189bb01da 0x229c435888d11fa) (w 0x23fc23a84950232 0x7dc15a400f8a9a 0x642028c1ed00be 0x3dc23a80b102d6)))))) (q (q (q (q (q (w 0x2ec3eb80510f1a 0x22dc04c80df01c6 0x108c2188427086a 0x174445388eb111a) (w 0xefc0c84055820a 0xf44b084750162 0x1e3401d837d01ee 0x37c07180bb00a2)) (q (w 0x1f5c00288b70132 0x11d424a8119114e 0x15408285d10a9a 0x8f4126824f0f66) (w 0x39c003801d001e 0x21ac00d823711fe 0xefc54d405f918e 0xdf407b803d12c2))) (q (q (w 0x1862e884750076 0x136c06b850711c1 0x27dc38780410bde 0x1d9c3b4876d123a) (w 0x7b415a827b02da 0x2c1a480610f1a 0x17c3eb8005116e 0x9343d9810500aa)) (q (w 0x168c2e8824f047a 0x1c00e854d001e 0x223447f80e708ea 0x229c00d823710d6) (w 0x1e24a88c70232 0x25ac2cb85e70fc1 0x6c11b886b11fa 0x150a005c0070c16)))) (q (q (q (w 0x5bc470878d01ee 0x1f5c23b828d013e 0x1c453823710d6 0x6c005824f0f66) (w 0x1d2007c8c711ee 0x1b438980c7035a 0x3dc0bc80e1007a 0x125408c803b0fae)) (q (w 0x229c1bd88c70c16 0xf24215401d91ee 0x824002839d116e 0x26ec3eb86b902a2) (w 0x78c2f1802703f6 0x743c68a970246 0x65c146841b0382 0x229c11b88f7001e))) (q (q (w 0x414126823d000e 0x6c005824f0f66 0x1ecc082821110d6 0x21ac003800b049e) (w 0x165c01980078036 0x264071400b91fa 0x25c24f88b70846 0x5b40ca876d0e1e)) (q (w 0x9ec0fb838101ee 0x2c6405582b90f1a 0x8dc24a88ff0c96 0x1f5c0cb88c711ee) (w 0x93c3d981050bd2 0x3e435801b0016 0x1e340bb84df12fd 0x119200ec431118e))))) (q (q (q (q (w 0x82402c861300f6 0x48c0f280851376 0x10144a08205003a 0xa3420d809b07d2) (w 0x93c3d98105001e 0x12543eb800b0bd2 0xc0400d823710d6 0x8140e2400f800e)) (q (w 0x14403f401d880a 0x1e34024839b03da 0x22dc1f5812501ee 0x231c47f87d7003a) (w 0x4140078007046e 0x6c005824f0f66 0x1ecc082821110d6 0x6c007800b049e))) (q (q (w 0x26643eb400790d6 0x46423a80ef0e0e 0x142c470837b092a 0x23dc10d88a7118e) (w 0x1f5a005c8ff000e 0x3e47f8007090a 0x118407d80ad0f19 0x5fc47e82370e0e)) (q (w 0x22dc3eb84930186 0x11d400382ed011a 0x231c08c88a711fe 0x78400787b3092a) (w 0xdf401e400b8016 0x86c005400f8076 0x1054106400b800e 0x22dc4a084610132)))) (q (q (q (w 0x121409288fd0f66 0x231c3eb80f90926 0x2c18088ff000e 0x2e00588c7010e) (w 0x274098805b0e65 0x46408e401b808e 0x18244638477092a 0xdec4cc8707014e)) (q (w 0x125408c88a711ee 0x7646380070fae 0x3f421c819312ed 0x15042fc81f28077) (w 0x189441082bd03fe 0x22dc01d88fd1346 0x23844bf82ed0196 0x229c005801d030e))) (q (q (w 0x1f5c23b84950232 0x1c10d88c7000e 0x1c10d801c8017 0x125408c890c803b) (w 0x740c388e105da 0x231c3eb8477114e 0x26ec0998a62807b 0x1e340818047033a)) (q (w 0x1f5c1768477007a 0x464453818711c2 0x1ecc00e8495118e 0x2e003821b0016) (w 0x1c00580f90fad 0x3e40fe400b8066 0x91421883eb0b4a 0x22dc3eb801d8332))))))))) (q (q (q (q (q (q (q (w 0x231c00381970016 0x13141408120800f 0x231c045800711fe 0x2c0c18c168017) (w 0x23dc35b86bd0dd2 0x1f5c0d2886b114e 0x9a005c00711aa 0x4ec0aa8275029a)) (q (w 0x9ec47f862713aa 0x114c0058a8b022a 0x3c412188f71346 0x69443587d70f66) (w 0x2e00388d5116e 0x20201ec3390089 0x26ec05482e7026e 0x235420181c50b6a))) (q (q (w 0x43c3c6800b000e 0x235445b8403038a 0x712005c1bd000e 0x2c0838045837a) (w 0x1c46a88b70806 0x229c00287d68017 0xa4c47040058016 0x1d7c09e833509d6)) (q (w 0x175437389c30e2e 0x2440ad85770ba6 0xeac47b888d087a 0x1443588a707da) (w 0x126463800b0332 0x1f5c243813d02c1 0x522028c8c711fe 0x188421185e1031a)))) (q (q (q (w 0x24b408f852b0be6 0x1560a0814b042e 0x2a2c28b827d02e9 0x16607a818b147e) (w 0x53c0cf8027022d 0x15402e80590f1a 0x1c74374811b002a 0x1bdc3608971123a)) (q (w 0xbb457186fb0de6 0x223409e813711c2 0x229c1f681990756 0x2543ef87d7118e) (w 0x1444dd804300c6 0x91402487b3020e 0x16940cc800510d6 0x235446388a70016))) (q (q (w 0x5c40be88f7000e 0x1600388d5002e 0x168c12784391429 0x1edc28587a2800f) (w 0x1dfa005c7b10f56 0x1e1c3c887850a16 0x226a00ac7830f16 0x231446587a70112)) (q (w 0x218c285885a804f 0xc4455404390d2 0x10e411788e511f6 0x1374013800b049e) (w 0x1a024c5a3000a 0x23143d3889b06f6 0x232401384750ba2 0xabc47c40279196))))) (q (q (q (q (w 0x1426e84750092 0x142c1094027804e 0x1374000804300a3 0x1f54002802b001a) (w 0x2c0008043090a 0x1426e802b001a 0x402184850f8e 0x1426e800d0016)) (q (w 0x2b2c2a140558056 0x15447288fb1156 0x1426e800d01da 0x12143e340558056) (w 0x51428d40599156 0x11cc2ea84bf0a2a 0x10e41c680071466 0xdec12185a30092))) (q (q (w 0x21bc48085c505da 0x239447988fb1156 0x1426e800b004e 0xfc45dd8898804f) (w 0x9e326802701d6 0xac00284dd00a1 0x137402184850faa 0x12601580050002)) (q (w 0x7140178acb1401 0x564176837b080e 0x2c02488e511f6 0xac1f8800509ba) (w 0x10e021886e805f 0x10c07e802f00b1 0x1374015800b0002 0x10c07e8027000a)))) (q (q (q (w 0xac00687c30016 0x1426e80550002 0xa45dd81b68017 0x140c2800b0c46) (w 0x1a7c38b81428017 0x175423987070abe 0xe3401884a30aee 0x93c21c80071466)) (q (w 0x41f8886d0b46 0x1ca003c2ed06f6 0x1a7c00240278d42 0x1c017c21b0053) (w 0xac3e180270b8a 0x40e480050016 0x19ac01d4007800a 0x23e45a288690b8a))) (q (q (w 0xfc4000800711be 0x2c00284dd0056 0x9e23b8792800f 0x68c34481cf13c9) (w 0x27ec37486dd02f6 0x1c1c385870d03de 0xe341058a010942 0xbb42e2837b07e2)) (q (w 0xc421a84310046 0x43ce81c7004e 0x1e7c3d683f10b46 0x1e9c3d887ab0f6a) (w 0x2c00284dd000e 0x2e23b87c6800f 0x1c000802f10b5 0x12003c0a1000a)))))) (q (q (q (q (q (w 0x1e003802389ea 0xa2013c00110d1 0x20a003c007002e 0x10c430402f8002) (w 0xc60c284dd0002 0x1401889511775 0x6640af800509ea 0x1f3a018c005030a)) (q (w 0x227c1bd83f10a72 0x101c44088e502ce 0xee26e88cd11c6 0x11b4230808f0fb5) (w 0x10e28582ab0a86 0x1cbc2a9852b009d 0xf6410a81550a26 0x3e43ed85db0c46))) (q (q (w 0x142c1bd83f10086 0xc4a021c46105da 0x1f1c00a8019133a 0x2e445581030a5a) (w 0x250404c81bd1102 0x61401d819909ba 0xc40508005000e 0x61401d804302ce)) (q (w 0xc40508005000e 0x59c15588a8802b 0x28400a87d901f2 0xc400281850076) (w 0xe200ac0310436 0x6640db4019831e 0x5600a8005030a 0x22d423086a70031)))) (q (q (q (w 0x664003801511f2 0xd3200ac005030a 0x66400a81b704e2 0x216a00ac005030a) (w 0x3dc00740198002 0xc600087c0801f 0x11dc1d1800f0ef5 0x442d83f10062)) (q (w 0x284015800700e6 0xa410d80050052 0xee401780048003 0xa410d80010602) (w 0x36c0e18a628003 0xfe421181bd0072 0x168c3ea80f908ee 0x5401382450b8a))) (q (q (w 0x137446f8b45000e 0x445283f1000a 0x9c10d80a10056 0x5c01980050002) (w 0x11dc01840018052 0x1cc21883ab0aea 0x284015801902be 0x1e0008015000a)) (q (w 0x42426e84770f9d 0x774458889f07d6 0x168c2f4800509ba 0x5400382450002) (w 0x892007c02b0142 0x17cc0d385170aee 0x1bdc48e871d0126 0x4fc16982450de6))))) (q (q (q (q (w 0x15d423785a306f6 0xeac57184310756 0x663e183f1036e 0x2264005801d0f8d) (w 0x1c00080050032 0x3c01580a1002a 0x9c00240078046 0x96c3ea400b800e)) (q (w 0x1426e88df0b8a 0x22d41f583ab03b2 0x17a4469800b118a 0x5c0038001002a) (w 0x600284ef0052 0x238a002c3fd0361 0x94c4a7400784da 0x2e17680010b3e))) (q (q (w 0x99a007c21d0001 0x445064015884e 0x72c42f40118616 0x6605e88b8802f) (w 0x232a00bc0171191 0xccc19d401d81d2 0x8e1ba8435060e 0x22f2013c47b089d)) (q (w 0x644574029802e 0xae02b885e8033 0x2010c02110bd 0x694431402f80ca) (w 0x3409e83a5001e 0x4a006c001005e 0x2644082810d08ee 0x66a009c00107e6)))) (q (q (q (w 0x4d42f9402f820a 0x42cf8971123a 0x11dc4a740318862 0x4f4431859f0f82) (w 0x4dc00f403b8002 0x272c0e386fd0152 0xec0508403008a 0x216c12e8745123a)) (q (w 0x7e00780010b3e 0xcc000803500ce 0x1eac1d087868077 0x11dc5f24043913e) (w 0x10c00587a30f8e 0x18cc115812901da 0x1d0c09e828d03ce 0x58c000859f0b92))) (q (q (w 0x167c565894e8017 0xec0d280a10002 0x2c455813d11ca 0x159c09e82310142) (w 0x2e000803b034a 0x1e1c07981010f55 0x1f3c23b81790ff2 0x237c09e80010b3e)) (q (w 0x1d34387813d113e 0x6942b3859f0b92 0x10e01c81bd0002 0x15f4295887508a1) (w 0x253c57187e908da 0x1d0c38b860905da 0x126000859f0b92 0x1e8a027c0d901b5))))))) (q (q (q (q (q (q (w 0x15e40ae804f1256 0x11dc0bc83e10efe 0x182402487c7114a 0x17243a6870f0e86) (w 0x40d285670b3e 0x10c01c81bd051a 0x8dc05187b68073 0x145401180ed00d2)) (q (w 0x2fc5218011058e 0x23ec176801506f6 0x1f401c88e51156 0x1b5c38786e90016) (w 0x1d0c3a6874b123a 0x167c2e385c90e8a 0xee409e82310f86 0x6942b380a1006a))) (q (q (w 0x122005c0010076 0x240445481a107ea 0x4f4118800b000e 0xec14b8001006a) (w 0x1184103400b8066 0x2c007885e8023 0x8e0ae804e802b 0xb9c01285850079)) (q (w 0x1e0c2108423026e 0x6fc0d287cb0046 0x226c2a681bd0eb2 0x2bc42e4874d0e1e) (w 0x74118859f0096 0x4f40058015052e 0x7d2011c5e90002 0x4dc173843f08da)))) (q (q (q (w 0x42c5dc801b00f2 0x1a421c87830a26 0x69401187a70742 0x153446581bd0eb2) (w 0x1d1448e889b06f6 0x1d2c374874d0e1e 0x167c0258af10b92 0x5414b801d0462)) (q (w 0x6e000813d0016 0x23b4076846d0ff1 0x226c00d88c9092e 0x409e82310b3e) (w 0xa5c00e804b1196 0xc4200dc00b002a 0x8ca011c2ff024e 0x11408680230bce))) (q (q (w 0x101401782df17d2 0x1d640de854d0036 0x5414b81a5003a 0x2e09e800b1196) (w 0x59200ac033003d 0x3340a582eb158a 0xad421184270302 0xdc46f81630366)) (q (w 0x10400981d70f56 0x6ac48e870f0fba 0x14c13d87450e9a 0x1f0c2cf81db0b92) (w 0x11d400083f30ba2 0x2ba009c13d113e 0xfcc2cf80a502e2 0x4009876308ea))))) (q (q (q (q (w 0x29403780ae8027 0x114076822f0f56 0xc04202804d005e 0x2841f984750026) (w 0x8c42cf8015034a 0x4e0058001027a 0x23e4268806f1151 0x11d42e480a50e86)) (q (w 0xec0d280a107e6 0x167c01a8013000e 0x2c000813d0462 0x231401f87588027) (w 0x2b2c62889f50f06 0x1c3c3ee87a70f96 0x1d0c3a6891d1262 0x226c57885c90e8a))) (q (q (w 0x182c00082310b3e 0x12c09e88bf0016 0x56009800f10be 0x2b2c217806f1189) (w 0x54026802f0f4e 0x182c007885f0096 0x4f400988bf0016 0x231422a87a6802b)) (q (w 0x1e0c10180470022 0x1c3c3e58acb18a2 0xa400285c90e9a 0x226c007885f002e) (w 0x2c30582310b3e 0x5400988c9027a 0xdaa002c0330002 0x409e80050012)))) (q (q (q (w 0x140b480008017 0x11d401881108023 0x8c400688b107e6 0x17440028001027a) (w 0x5f444c400d8016 0x2c0008763000a 0x4e0008003001a 0x9743a18b5f0c85)) (q (w 0xc006800b0b3e 0x29200ac0050002 0x167c00a806b16be 0x34008800b000a) (w 0x400980a10006 0xc0be88588007 0x1d0a001c0050002 0x29402b825d09a2))) (q (q (w 0x66400c83f308ea 0x4414b8003000e 0x4f4002859f0016 0x3943e540038002) (w 0x405088cb0f86 0x4004800f0042 0x4f40018005115a 0x80c6288172800f)) (q (w 0x24141e288c50056 0x29ba005c0010042 0x175c01681470d1a 0x4b42338027019e) (w 0x2c2968be7107e 0x1ba43e58acb01fe 0x1d2c38b89310e1e 0x167c2e487430e9a)))))) (q (w 0x2446582310f86 0xcc409e88bf1182 0x3c01089050052 0x400380050006) (w 0xdd8001043e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h64 h75 h76 h91 h114 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u91 (R u76 (R u75 Z541 75) 76) 91)
  have u79 := (R u91 (R u76 (R u75 Z544 75) 76) 91)
  have u67 := (R u91 (R u76 (R u75 Z546 75) 76) 91)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2507254 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4003,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1313,Z2261,Z3206⟩,⟨⟨(R u1 Z414 1),Z4089,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1563,Z2398,Z3467⟩,⟨⟨(R Z798 u12 12),Z4167,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1818,(R u116 Z2698 116),Z3749⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2031,(R u57 Z2929 57),Z3907⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 Z1412 28),Z2325,(R Z3263 u123 123)⟩,⟨⟨Z502,Z4108,Z502,Z502⟩,Z1634,(R Z2460 u64 64),Z3564⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),Z2794,Z3810⟩,⟨Z1129,Z2060,(R u57 Z2952 57),Z3948⟩⟩,⟨⟨⟨Z180,Z4038,Z180,Z180⟩,Z1511,Z2351,Z3306⟩,⟨⟨Z622,(R Z4127 u107 107),Z622,Z622⟩,(R u37 (R u1 Z1666 1) 37),(R u116 (R u114 Z2580 114) 116),Z3619⟩,⟨Z936,(R u101 Z1935 101),Z2840,Z3854⟩,⟨Z1182,Z2140,(R u57 Z3010 57),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z290,Z4070,Z290,Z290⟩,Z1537,Z2374,Z3333⟩,⟨⟨Z721,Z4151,Z721,Z721⟩,(R u114 Z1754 114),(R u116 (R u114 Z2677 114) 116),Z3670⟩,⟨(R u116 Z1028 116),(R u101 Z1988 101),(R u116 Z2891 116),Z3879⟩,⟨Z1220,(R Z2193 u11 11),(R u121 Z3143 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1336 u92 92),(R u76 Z2267 76),Z3210⟩,⟨⟨Z476,Z4095,Z476,Z476⟩,Z1583,Z2402,Z3501⟩,⟨Z817,(R Z1842 u52 52),(R u37 (R u21 Z2720 21) 37),Z3759⟩,⟨(R u21 Z1081 21),Z2044,(R u121 Z2934 121),Z3913⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4024 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1456 21),Z2333,Z3294⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z4112,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,Z1641,Z2467,Z3570⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),Z2803,Z3821⟩,⟨(R u21 Z1142 21),Z2064,(R u121 (R u114 Z2974 114) 121),Z3952⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4043,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1516,Z2359,Z3310⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R Z4131 u107 107),(R (R (R Z670 u69 69) u73 73) u79 79),(R (R (R Z670 u69 69) u73 73) u79 79)⟩,(R u101 (R u65 Z1692 65) 101),Z2594,Z3641⟩,⟨(R Z962 u27 27),Z1958,Z2852,Z3861⟩,⟨Z1195,Z2144,(R (R Z3073 u52 52) u64 64),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z308,Z4075,Z308,Z308⟩,Z1541,Z2379,Z3375⟩,⟨⟨(R Z747 u11 11),Z4155,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1765,(R u116 Z2681 116),Z3708⟩,⟨(R u21 Z1052 21),(R u101 Z1999 101),(R u57 Z2914 57),Z3883⟩,⟨Z1226,Z2223,Z3158,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4011,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1340 u92 92),Z2276,(R Z3234 u64 64)⟩,⟨⟨(R Z480 u12 12),Z4099,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u91 Z1592 91),(R (R Z2430 u79 79) u107 107),Z3517⟩,⟨(R u76 Z822 76),Z1866,(R u101 (R u85 Z2746 85) 101),Z3763⟩,⟨(R u85 Z1103 85),Z2050,(R u121 Z2942 121),Z3917⟩⟩,⟨⟨⟨Z147,Z4029,Z147,Z147⟩,(R u85 Z1482 85),Z2341,Z3298⟩,⟨⟨(R u76 (R u75 Z598 75) 76),Z4117,(R u76 (R u75 Z598 75) 76),(R u76 (R u75 Z598 75) 76)⟩,Z1648,Z2483,Z3603⟩,⟨Z921,(R u37 Z1910 37),Z2813,Z3827⟩,⟨(R u85 Z1157 85),(R u57 Z2076 57),(R u121 Z2978 121),Z3957⟩⟩,⟨⟨⟨Z247,Z4047,Z247,Z247⟩,Z1520,Z2366,Z3316⟩,⟨⟨Z684,Z4136,Z684,Z684⟩,Z1712,(R Z2619 u52 52),Z3653⟩,⟨(R Z985 u67 67),(R u37 Z1969 37),Z2869,Z3866⟩,⟨Z1201,Z2165,(R u57 Z3106 57),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z370,Z4079,Z370,Z370⟩,Z1545,Z2385,Z3412⟩,⟨⟨Z780,Z4159,Z780,Z780⟩,Z1775,(R u116 (R u114 Z2685 114) 116),Z3716⟩,⟨(R u85 Z1061 85),Z2017,(R u57 Z2919 57),Z3896⟩,⟨Z1231,Z2228,(R Z3180 u64 64),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4015,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u101 Z2304 101),(R Z3258 u123 123)⟩,⟨⟨(R u76 Z498 76),Z4103,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1609,(R Z2456 u64 64),Z3525⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),Z2769,Z3786⟩,⟨(R u85 Z1107 85),Z2055,Z2946,Z3943⟩⟩,⟨⟨⟨Z157,Z4033,Z157,Z157⟩,Z1501,Z2345,Z3302⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4122,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,(R Z1655 u92 92),(R Z2511 u50 50),Z3615⟩,⟨(R u114 Z927 114),(R u37 Z1915 37),Z2824,Z3831⟩,⟨(R u85 Z1167 85),Z2117,(R u121 Z2982 121),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z284,Z4066,Z284,Z284⟩,Z1530,Z2370,Z3322⟩,⟨⟨Z697,Z4140,Z697,Z697⟩,(R Z1737 u50 50),(R Z2646 u123 123),Z3661⟩,⟨(R u28 Z1000 28),(R u37 Z1974 37),(R (R Z2884 u52 52) u64 64),Z3875⟩,⟨Z1214,Z2169,(R u57 Z3118 57),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z400,(R Z4083 u107 107),Z400,Z400⟩,Z1551,Z2390,Z3458⟩,⟨⟨Z787,Z4163,Z787,Z787⟩,Z1788,(R u116 (R u114 Z2689 114) 116),Z3722⟩,⟨(R u85 Z1066 85),Z2025,(R u57 Z2924 57),Z3901⟩,⟨(R u121 Z1268 121),Z2235,(R Z3184 u64 64),(R Z3997 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4004,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1320,(R u76 Z2262 76),Z3207⟩,⟨⟨Z459,Z4090,Z459,Z459⟩,Z1569,Z2399,Z3471⟩,⟨(R u76 Z814 76),Z1819,(R u37 (R u21 Z2710 21) 37),Z3752⟩,⟨Z1076,Z2034,(R u121 Z2931 121),(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4021,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 (R (R Z1419 u12 12) u27 27) 28),Z2329,Z3291⟩,⟨⟨Z503,Z4109,Z503,Z503⟩,Z1635,(R Z2461 u64 64),Z3566⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1896 101),(R u114 Z2796 114),Z3816⟩,⟨(R u21 Z1130 21),Z2061,(R u57 Z2953 57),Z3949⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4039,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1512,Z2354,Z3307⟩,⟨⟨(R Z643 u5 5),(R Z4128 u107 107),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u37 (R u1 Z1672 1) 37),(R u116 (R u114 Z2583 114) 116),Z3620⟩,⟨Z943,(R u101 Z1936 101),Z2841,Z3858⟩,⟨Z1189,Z2141,(R u57 Z3011 57),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z291,Z4072,Z291,Z291⟩,Z1538,Z2375,Z3337⟩,⟨⟨Z723,Z4152,Z723,Z723⟩,(R u114 Z1755 114),(R u116 Z2678 116),Z3680⟩,⟨(R u116 Z1031 116),(R u101 Z1995 101),(R u116 Z2902 116),Z3880⟩,⟨Z1222,(R Z2194 u11 11),(R u121 Z3144 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1337 u92 92),(R u76 Z2268 76),Z3211⟩,⟨⟨Z477,Z4096,Z477,Z477⟩,(R u91 Z1584 91),Z2406,Z3503⟩,⟨Z819,(R Z1843 u52 52),(R u101 (R u85 Z2736 85) 101),Z3760⟩,⟨(R u21 Z1083 21),Z2045,(R u121 Z2939 121),Z3914⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4025,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1475 85),Z2335,Z3295⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z4113,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,Z1642,Z2473,Z3582⟩,⟨Z897,(R u37 Z1906 37),Z2806,Z3823⟩,⟨(R u21 Z1144 21),(R u57 Z2067 57),(R u121 Z2975 121),Z3954⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,Z1517,Z2361,Z3311⟩,⟨⟨Z671,(R Z4132 u107 107),Z671,Z671⟩,(R u101 (R u65 Z1698 65) 101),(R Z2615 u52 52),Z3644⟩,⟨(R u91 Z967 91),(R u37 Z1960 37),Z2855,Z3862⟩,⟨Z1196,Z2150,(R u116 Z3095 116),(R (R Z3971 u79 79) u107 107)⟩⟩,⟨⟨⟨Z309,Z4076,Z309,Z309⟩,Z1542,Z2380,Z3390⟩,⟨⟨(R Z749 u11 11),Z4156,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1770,(R u116 Z2682 116),Z3710⟩,⟨(R u21 Z1057 21),(R u101 Z2000 101),(R u57 Z2915 57),Z3884⟩,⟨Z1227,Z2224,Z3176,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4012,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 (R u75 Z1379 75) 91),(R u37 Z2278 37),(R Z3235 u64 64)⟩,⟨⟨(R Z481 u12 12),Z4100,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u91 Z1597 91),(R (R Z2434 u79 79) u107 107),Z3519⟩,⟨Z823,(R u37 Z1880 37),Z2753,Z3764⟩,⟨(R u85 Z1104 85),Z2051,(R u121 Z2943 121),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z148,Z4030,Z148,Z148⟩,(R u85 Z1488 85),Z2342,Z3299⟩,⟨⟨(R u76 (R u75 Z600 75) 76),Z4119,(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,Z1652,Z2484,Z3604⟩,⟨Z923,(R u37 Z1911 37),Z2814,Z3828⟩,⟨(R u85 Z1158 85),(R u57 Z2080 57),(R u121 Z2979 121),Z3958⟩⟩,⟨⟨⟨Z261,Z4048,Z261,Z261⟩,Z1521,Z2367,Z3317⟩,⟨⟨Z687,Z4137,Z687,Z687⟩,Z1723,(R u116 Z2627 116),Z3654⟩,⟨Z989,(R u37 Z1970 37),(R (R Z2880 u52 52) u64 64),Z3868⟩,⟨Z1202,Z2166,(R u57 Z3111 57),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z376,Z4080,Z376,Z376⟩,Z1546,Z2387,Z3415⟩,⟨⟨Z781,Z4160,Z781,Z781⟩,Z1782,(R u116 (R u114 Z2686 114) 116),Z3718⟩,⟨(R u85 Z1062 85),Z2019,(R u57 Z2921 57),(R Z3897 u79 79)⟩,⟨Z1235,Z2229,(R Z3181 u64 64),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4016,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1405 28),(R u101 Z2307 101),(R Z3259 u123 123)⟩,⟨⟨(R u76 Z499 76),(R Z4104 u107 107),(R u76 Z499 76),(R u76 Z499 76)⟩,(R u28 Z1611 28),Z2457,Z3545⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),(R Z2776 u50 50),Z3787⟩,⟨(R u85 Z1110 85),Z2056,(R u57 Z2947 57),Z3944⟩⟩,⟨⟨⟨Z160,Z4035,Z160,Z160⟩,Z1506,Z2346,Z3303⟩,⟨⟨Z618,Z4123,Z618,Z618⟩,(R Z1657 u92 92),(R u121 (R u114 Z2516 114) 121),Z3616⟩,⟨(R u114 Z928 114),(R u101 Z1932 101),Z2829,Z3832⟩,⟨(R u85 Z1168 85),Z2135,(R u57 Z3000 57),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z285,Z4067,Z285,Z285⟩,Z1532,Z2371,Z3327⟩,⟨⟨Z698,Z4148,Z698,Z698⟩,Z1751,(R u116 (R u114 Z2674 114) 116),Z3663⟩,⟨(R u28 Z1003 28),Z1983,(R (R Z2885 u52 52) u64 64),Z3876⟩,⟨Z1216,Z2181,(R u121 Z3132 121),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z401,(R Z4084 u107 107),Z401,Z401⟩,Z1553,Z2392,Z3460⟩,⟨⟨Z792,Z4164,Z792,Z792⟩,Z1797,(R u116 Z2690 116),Z3724⟩,⟨(R u85 Z1068 85),Z2028,(R u57 Z2925 57),Z3903⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2237,Z3200,(R Z3998 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4005,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1331,(R u76 Z2264 76),Z3208⟩,⟨⟨Z466,Z4093,Z466,Z466⟩,Z1573,Z2400,Z3475⟩,⟨(R u76 Z815 76),Z1822,(R u37 (R u21 Z2716 21) 37),Z3756⟩,⟨(R u21 Z1078 21),Z2042,(R u121 Z2932 121),Z3909⟩⟩,⟨⟨⟨Z87,Z4022,Z87,Z87⟩,(R u21 Z1449 21),Z2330,Z3292⟩,⟨⟨Z504,Z4110,Z504,Z504⟩,Z1636,Z2462,Z3568⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1898 101),(R u114 Z2797 114),Z3817⟩,⟨(R u21 Z1133 21),Z2062,(R u57 Z2956 57),Z3950⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4040 u107 107),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1513,Z2356,Z3308⟩,⟨⟨Z654,(R Z4129 u107 107),Z654,Z654⟩,(R u37 (R u1 Z1677 1) 37),(R u114 Z2586 114),Z3632⟩,⟨Z946,(R u101 Z1939 101),Z2842,Z3859⟩,⟨Z1191,Z2142,(R u57 Z3013 57),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4073,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1539,Z2376,Z3339⟩,⟨⟨Z727,Z4153,Z727,Z727⟩,(R u114 Z1757 114),(R u116 Z2679 116),Z3690⟩,⟨(R Z1036 u92 92),(R u101 Z1996 101),(R u116 Z2903 116),Z3881⟩,⟨Z1223,(R Z2195 u11 11),(R u121 Z3150 121),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4009,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R Z1338 u92 92),(R u76 Z2269 76),(R Z3232 u64 64)⟩,⟨⟨Z478,Z4097,Z478,Z478⟩,(R u91 Z1586 91),Z2411,Z3506⟩,⟨(R u76 Z820 76),(R Z1844 u52 52),(R u101 (R u85 Z2742 85) 101),Z3761⟩,⟨(R u21 Z1084 21),Z2046,(R u121 Z2940 121),Z3915⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1478 85),Z2339,Z3296⟩,⟨⟨(R u76 (R u75 Z595 75) 76),(R Z4114 u107 107),(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,Z1646,Z2475,Z3598⟩,⟨(R Z908 u50 50),(R u37 Z1907 37),Z2811,Z3825⟩,⟨(R u21 Z1145 21),(R u57 Z2070 57),(R u121 Z2976 121),Z3955⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4045,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1518,Z2362,Z3314⟩,⟨⟨Z678,Z4134,Z678,Z678⟩,(R u101 (R u65 Z1703 65) 101),(R Z2616 u52 52),Z3647⟩,⟨(R u91 Z971 91),(R u37 Z1961 37),Z2859,Z3863⟩,⟨Z1199,Z2161,(R (R Z3101 u92 92) u123 123),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4077,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1543,Z2382,Z3392⟩,⟨⟨Z777,Z4157,Z777,Z777⟩,Z1773,(R u116 Z2683 116),Z3712⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,(R u57 Z2916 57),Z3885⟩,⟨Z1228,Z2225,Z3178,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4013,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 (R u75 Z1381 75) 91),(R u37 Z2290 37),(R Z3236 u64 64)⟩,⟨⟨(R u76 Z496 76),Z4101,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1603 u79 79),Z2435,Z3521⟩,⟨Z830,(R u37 (R Z1888 u5 5) 37),Z2767,Z3769⟩,⟨(R u85 Z1105 85),Z2052,(R u121 Z2944 121),Z3941⟩⟩,⟨⟨⟨Z151,Z4031,Z151,Z151⟩,Z1496,Z2343,Z3300⟩,⟨⟨(R u76 Z604 76),Z4120,(R u76 Z604 76),(R u76 Z604 76)⟩,(R Z1653 u92 92),Z2486,Z3613⟩,⟨(R u114 Z924 114),(R u37 Z1912 37),Z2815,Z3829⟩,⟨(R u85 Z1159 85),(R u121 Z2096 121),(R u121 (R u114 Z2980 114) 121),Z3959⟩⟩,⟨⟨⟨Z262,Z4049,Z262,Z262⟩,Z1527,Z2368,Z3318⟩,⟨⟨Z688,Z4138,Z688,Z688⟩,Z1727,(R u116 Z2630 116),Z3656⟩,⟨Z995,(R u37 Z1971 37),(R (R Z2881 u52 52) u64 64),Z3873⟩,⟨Z1203,Z2167,(R u57 Z3112 57),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z378,Z4081,Z378,Z378⟩,Z1547,Z2388,Z3418⟩,⟨⟨Z785,Z4161,Z785,Z785⟩,Z1784,(R u116 (R u114 Z2687 114) 116),Z3719⟩,⟨(R u85 Z1064 85),Z2022,(R u57 Z2922 57),Z3899⟩,⟨(R Z1256 u27 27),Z2231,(R Z3182 u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4017,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 Z1407 28),(R u101 Z2310 101),(R Z3260 u123 123)⟩,⟨⟨(R u76 Z500 76),Z4105,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u28 Z1612 28),(R Z2458 u64 64),Z3559⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1892 101),(R Z2778 u50 50),Z3789⟩,⟨(R u85 Z1111 85),Z2057,(R u57 Z2949 57),Z3946⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4036,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1507,Z2348,Z3304⟩,⟨⟨Z619,(R Z4124 u107 107),Z619,Z619⟩,(R Z1658 u92 92),(R u116 (R u114 Z2568 114) 116),Z3617⟩,⟨(R u114 Z929 114),(R u101 Z1933 101),Z2832,Z3833⟩,⟨(R u85 Z1170 85),Z2138,(R u57 Z3001 57),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z286,Z4068,Z286,Z286⟩,Z1533,Z2372,Z3328⟩,⟨⟨Z719,Z4149,Z719,Z719⟩,(R u114 Z1752 114),(R u116 (R u114 Z2675 114) 116),Z3665⟩,⟨(R Z1012 u52 52),(R u101 Z1986 101),(R u116 Z2886 116),Z3877⟩,⟨Z1217,Z2191,(R u121 Z3137 121),Z3981⟩⟩,⟨⟨⟨Z404,Z4085,Z404,Z404⟩,Z1556,Z2394,Z3463⟩,⟨⟨Z793,Z4165,Z793,Z793⟩,(R (R Z1813 u67 67) u107 107),(R u116 Z2692 116),Z3735⟩,⟨(R u85 Z1069 85),Z2029,(R u57 Z2926 57),Z3905⟩,⟨Z1288,Z2240,Z3204,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1335 u92 92),(R u76 Z2265 76),Z3209⟩,⟨⟨Z469,Z4094,Z469,Z469⟩,(R u91 Z1580 91),Z2401,Z3496⟩,⟨(R u76 Z816 76),(R Z1839 u52 52),(R u37 (R u21 Z2719 21) 37),Z3758⟩,⟨(R u21 Z1080 21),Z2043,(R u121 Z2933 121),Z3911⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4023,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1452 21),Z2332,Z3293⟩,⟨⟨Z505,Z4111,Z505,Z505⟩,Z1640,Z2463,Z3569⟩,⟨Z883,(R u101 Z1901 101),(R u114 Z2798 114),Z3820⟩,⟨(R u21 Z1140 21),Z2063,(R u121 Z2973 121),(R Z3951 u107 107)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4041,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1515,Z2358,Z3309⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R Z4130 u107 107),(R (R (R Z665 u69 69) u73 73) u79 79),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,(R u37 (R u1 Z1678 1) 37),(R u114 Z2592 114),Z3635⟩,⟨(R Z957 u27 27),(R u101 Z1941 101),Z2850,Z3860⟩,⟨Z1192,Z2143,Z3052,(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z305,Z4074,Z305,Z305⟩,Z1540,Z2377,Z3341⟩,⟨⟨Z732,Z4154,Z732,Z732⟩,(R u114 Z1758 114),(R u116 Z2680 116),Z3707⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),Z2909,Z3882⟩,⟨Z1225,(R Z2196 u11 11),Z3155,Z3988⟩⟩⟩,⟨⟨⟨⟨Z35,Z4010,Z35,Z35⟩,Z1339,(R Z2270 u107 107),(R Z3233 u64 64)⟩,⟨⟨Z479,Z4098,Z479,Z479⟩,Z1588,Z2416,Z3515⟩,⟨(R u76 Z821 76),(R u116 Z1850 116),(R u101 (R u85 Z2745 85) 101),Z3762⟩,⟨(R u21 Z1085 21),Z2048,(R u121 Z2941 121),Z3916⟩⟩,⟨⟨⟨Z141,Z4028,Z141,Z141⟩,(R u85 Z1481 85),Z2340,Z3297⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z4115,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,Z1647,Z2482,Z3599⟩,⟨Z920,(R u37 Z1908 37),Z2812,Z3826⟩,⟨(R u85 Z1156 85),(R u57 Z2074 57),(R u121 (R u114 Z2977 114) 121),Z3956⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4046,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1519,Z2365,Z3315⟩,⟨⟨Z683,Z4135,Z683,Z683⟩,(R u101 (R u65 Z1704 65) 101),(R Z2618 u52 52),Z3652⟩,⟨(R u91 Z980 91),(R u37 Z1962 37),Z2862,Z3864⟩,⟨Z1200,Z2164,Z3105,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z4078,(R (R (R Z352 u67 67) u69 69) u79 79),(R (R (R Z352 u67 67) u69 69) u79 79)⟩,Z1544,Z2383,Z3399⟩,⟨⟨Z779,Z4158,Z779,Z779⟩,Z1774,(R u116 (R u114 Z2684 114) 116),Z3713⟩,⟨(R u85 Z1060 85),Z2016,(R u57 Z2917 57),Z3886⟩,⟨Z1230,Z2226,(R Z3179 u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 (R u75 Z1384 75) 91),Z2299,Z3237⟩,⟨⟨(R u76 Z497 76),Z4102,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1606,Z2444,Z3524⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),Z2768,Z3784⟩,⟨(R u85 Z1106 85),Z2054,(R (R u121 Z2945 121) u123 123),Z3942⟩⟩,⟨⟨⟨Z154,Z4032,Z154,Z154⟩,Z1500,Z2344,Z3301⟩,⟨⟨(R u76 Z609 76),Z4121,(R u76 Z609 76),(R u76 Z609 76)⟩,(R Z1654 u92 92),Z2487,Z3614⟩,⟨(R u114 Z925 114),(R u37 Z1913 37),Z2823,Z3830⟩,⟨(R u85 Z1166 85),(R (R Z2112 u73 73) u107 107),(R u121 (R u114 Z2981 114) 121),Z3960⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4065,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1529,Z2369,Z3321⟩,⟨⟨Z694,Z4139,Z694,Z694⟩,(R Z1735 u50 50),Z2639,Z3658⟩,⟨(R u28 Z997 28),(R u37 Z1972 37),(R Z2882 u52 52),Z3874⟩,⟨Z1213,Z2168,(R u57 Z3117 57),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z379,Z4082,Z379,Z379⟩,Z1550,Z2389,Z3449⟩,⟨⟨Z786,Z4162,Z786,Z786⟩,Z1785,(R u116 (R u114 Z2688 114) 116),Z3721⟩,⟨(R u85 Z1065 85),Z2023,(R u57 Z2923 57),Z3900⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2234,Z3183,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4019,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z1409 28),(R u101 Z2317 101),(R Z3262 u123 123)⟩,⟨⟨(R u76 Z501 76),Z4107,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1630 u64 64),(R Z2459 u64 64),Z3563⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),(R u114 Z2790 114),Z3791⟩,⟨(R u85 Z1112 85),Z2058,(R u57 Z2950 57),Z3947⟩⟩,⟨⟨⟨Z179,Z4037,Z179,Z179⟩,Z1510,Z2349,Z3305⟩,⟨⟨Z621,(R Z4126 u107 107),Z621,Z621⟩,Z1659,(R u116 (R u114 Z2579 114) 116),Z3618⟩,⟨Z930,(R u101 Z1934 101),Z2837,Z3835⟩,⟨(R u85 Z1171 85),Z2139,(R u57 Z3002 57),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z287,(R Z4069 u107 107),Z287,Z287⟩,Z1536,Z2373,Z3331⟩,⟨⟨Z720,Z4150,Z720,Z720⟩,Z1753,(R u116 (R u114 Z2676 114) 116),Z3668⟩,⟨(R u116 Z1022 116),(R u101 Z1987 101),Z2889,Z3878⟩,⟨Z1219,(R Z2192 u11 11),(R u121 Z3138 121),Z3982⟩⟩,⟨⟨⟨Z405,Z4086,Z405,Z405⟩,Z1557,Z2395,Z3464⟩,⟨⟨Z797,Z4166,Z797,Z797⟩,(R (R Z1817 u67 67) u107 107),(R u116 Z2693 116),Z3742⟩,⟨(R u85 Z1073 85),Z2030,(R u57 Z2928 57),Z3906⟩,⟨(R u28 Z1300 28),Z2260,Z3205,Z4000⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
