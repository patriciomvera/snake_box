import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2611504 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12685107357) (lf 2007253) (lf 9518817198302440767492)) (node (lf 7674638256168252850316) (lf 8560262142083443769540) (lf 3490077) (lf 7674638256168252850316)) (node (lf 6936696433977169445004) (lf 1540282755446259734) (lf 10604118046) (lf 6936696433977169445004)) (node (lf 15906218149) (lf 15906414757) (lf 14362894422) (lf 15906218149))) (node (node (lf 11074117765) (lf 17114325175) (lf 17114833147) (lf 11074117765)) (node (lf 99516339626131) (lf 15906513101) (lf 3359063) (lf 99516339626131)) (node (lf 88521357631633) (lf 123709622509721) (lf 15033720928) (lf 88521357631633)) (node (lf 11879702673) (lf 1071984270166769830) (lf 136352864600136) (lf 11879702673))) (node (node (lf 40133852209159) (lf 1728707) (lf 140204578824383) (lf 40133852209159)) (node (lf 30238650343447) (lf 1712209) (lf 10200834072) (lf 30238650343447)) (node (lf 11611218085) (lf 68725987057749) (lf 123156577386536) (lf 11611218085)) (node (lf 12685058213) (lf 1941739) (lf 138552827412566) (lf 12685058213))) (node (node (lf 9887797121270329483268) (lf 127008023060679) (lf 3162371) (lf 9887797121270329483268)) (node (lf 1261025489527685128) (lf 14430134419) (lf 86871887822876) (lf 1261025489527685128)) (node (lf 10920940888539839889416) (lf 140202699579599) (lf 12214362166) (lf 10920940888539839889416)) (node (lf 1482905) (lf 2056437) (lf 17047576702) (lf 1482905)))) (node (node (node (lf 1597573) (lf 12685058205) (lf 991335) (lf 1597573)) (node (lf 10403094675) (lf 8560262142083443769480) (lf 3391797) (lf 10403094675)) (node (lf 846764701413179532) (lf 119311441649815) (lf 11274616867) (lf 846764701413179532)) (node (lf 11879702695) (lf 1099005867595432100) (lf 15436636262) (lf 11879702695))) (node (node (lf 13221798021) (lf 140200551866527) (lf 17114816699) (lf 13221798021)) (node (lf 117108257235077) (lf 15906480269) (lf 3457393) (lf 117108257235077)) (node (lf 10805813393) (lf 136904298930389) (lf 1925283) (lf 10805813393)) (node (lf 797232803100295312) (lf 57731273269289) (lf 123159530176596) (lf 797232803100295312))) (node (node (lf 40134926016521) (lf 117111747322053) (lf 140203706269886) (lf 40134926016521)) (node (lf 47832447000599) (lf 114912858284177) (lf 100065759117336) (lf 47832447000599)) (node (lf 11611185285) (lf 1826911) (lf 138549740404776) (lf 11611185285)) (node (lf 1396149973036613654) (lf 16980484301) (lf 15033303136) (lf 1396149973036613654))) (node (node (lf 112710479093893) (lf 127008023044231) (lf 3252619) (lf 112710479093893)) (node (lf 102815008792731) (lf 1531274456545656852) (lf 117658213859356) (lf 102815008792731)) (node (lf 8560081976655523119240) (lf 1843297) (lf 117659958689846) (lf 8560081976655523119240)) (node (lf 2039961) (lf 2056419) (lf 138555109113976) (lf 2039961)))) (node (node (node (lf 1335443) (lf 16980091037) (lf 1040471) (lf 1335443)) (node (lf 1220629) (lf 1679555) (lf 3359031) (lf 1220629)) (node (lf 8191210140627843072142) (lf 999917878962077846) (lf 12215148598) (lf 8191210140627843072142)) (node (lf 11745419407) (lf 131407277777095) (lf 16644595832) (lf 11745419407))) (node (node (lf 11208302727) (lf 1564833) (lf 8389369917) (lf 11208302727)) (node (lf 117110136348821) (lf 16040730831) (lf 3539325) (lf 117110136348821)) (node (lf 15100813457) (lf 136903762026649) (lf 16644333688) (lf 15100813457)) (node (lf 1482805) (lf 15638257833) (lf 136353669906516) (lf 1482805))) (node (node (lf 110512261111943) (lf 13758931077) (lf 8523849825) (lf 110512261111943)) (node (lf 118208171532423) (lf 123709085556881) (lf 116558433779736) (lf 118208171532423)) (node (lf 56628540153895) (lf 140202833862875) (lf 13087703092) (lf 56628540153895)) (node (lf 105015642742935) (lf 1135037413930401964) (lf 15435956326) (lf 105015642742935))) (node (node (lf 96217938927759) (lf 1646665) (lf 3383707) (lf 96217938927759)) (node (lf 120409073901723) (lf 119311307415701) (lf 138548935098396) (lf 120409073901723)) (node (lf 1532079) (lf 123709958062240) (lf 12214730806) (lf 1532079)) (node (lf 12685107355) (lf 1728691) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 10000343173) (lf 12819325087) (lf 712759) (lf 10000343173)) (node (lf 29138736029701) (lf 1794243) (lf 3244363) (lf 29138736029701)) (node (lf 53328528793625) (lf 136903762043093) (lf 14228414548) (lf 53328528793625)) (node (lf 16040452239) (lf 131407143297191) (lf 117661166649416) (lf 16040452239))) (node (node (lf 11208417415) (lf 565315) (lf 139105000128700) (lf 11208417415)) (node (lf 7822230218758660702340) (lf 13893165199) (lf 116557896908816) (lf 7822230218758660702340)) (node (lf 1368227) (lf 9150562459341049888920) (lf 17046986878) (lf 1368227)) (node (lf 169328347742228) (lf 16712016073) (lf 126458199326806) (lf 169328347742228))) (node (node (lf 110512261243017) (lf 47833655336967) (lf 8389599345) (lf 110512261243017)) (node (lf 1253401) (lf 14430150867) (lf 10201464856) (lf 1253401)) (node (lf 127005338427527) (lf 140202833862863) (lf 12080513076) (lf 127005338427527)) (node (lf 1499305) (lf 131407143362735) (lf 1925232) (lf 1499305))) (node (node (lf 82209907429036952849055752) (lf 12101532530700077006856) (lf 3408153) (lf 82209907429036952849055752)) (node (lf 981886983952621714) (lf 9002984002601856041108) (lf 13087522846) (lf 981886983952621714)) (node (lf 11879686309) (lf 1892579) (lf 13422362691) (lf 11879686309)) (node (lf 9224227824150620029082) (lf 16712114389) (lf 9224227824150620029082) (lf 9224227824150620029082))))) (node (node (node (node (lf 1106053) (lf 16980091067) (lf 2007221) (lf 1106053)) (node (lf 7674638256168252850312) (lf 7969930299079227113608) (lf 3211559) (lf 7674638256168252850312)) (node (lf 720662262378037388) (lf 119311441748167) (lf 136350046027806) (lf 720662262378037388)) (node (lf 15906349229) (lf 1099008067021586628) (lf 15033172035) (lf 15906349229))) (node (node (lf 13221601413) (lf 12819226783) (lf 16980599003) (lf 13221601413)) (node (lf 117108525670547) (lf 14027432077) (lf 3490145) (lf 117108525670547)) (node (lf 10805829789) (lf 136903762043081) (lf 15435874339) (lf 10805829789)) (node (lf 11879686313) (lf 1071983720075411622) (lf 138551887888456) (lf 11879686313))) (node (node (lf 40133852209157) (lf 1859779) (lf 140204511707358) (lf 40133852209157)) (node (lf 47830836387863) (lf 62128917192777) (lf 10939990040) (lf 47830836387863)) (node (lf 12148088997) (lf 53332555767837) (lf 126455112319016) (lf 12148088997)) (node (lf 12148056213) (lf 1958123) (lf 139652339056726) (lf 12148056213))) (node (node (lf 86321394720901) (lf 118210990497927) (lf 3187075) (lf 86321394720901)) (node (lf 1261025489527668744) (lf 14698569875) (lf 98966515908636) (lf 1261025489527668744)) (node (lf 10920940892388331929608) (lf 122609976598687) (lf 13087719478) (lf 10920940892388331929608)) (node (lf 2039989) (lf 2007267) (lf 16643981424) (lf 2039989)))) (node (node (node (lf 1204359) (lf 16980091061) (lf 991319) (lf 1204359)) (node (lf 10403111059) (lf 8560262142083443753096) (lf 3473717) (lf 10403111059)) (node (lf 105014031999119) (lf 999917878962176198) (lf 12080021539) (lf 105014031999119)) (node (lf 11879702671) (lf 1099008066618687652) (lf 917571) (lf 11879702671))) (node (node (lf 7231862348606289805445) (lf 140200551833759) (lf 9372081034554964132026) (lf 7231862348606289805445)) (node (lf 117110136316053) (lf 1062963875027648652) (lf 3482023) (lf 117110136316053)) (node (lf 123705863938193) (lf 123709622493337) (lf 917539) (lf 123705863938193)) (node (lf 12550856883) (lf 62129453998121) (lf 126458065109076) (lf 12550856883))) (node (node (lf 40134926082057) (lf 13758963909) (lf 1148555359906676926) (lf 40134926082057)) (node (lf 118208171532435) (lf 123709085573265) (lf 10201096216) (lf 118208171532435)) (node (lf 12148056197) (lf 69825498701915) (lf 139649252048936) (lf 12148056197)) (node (lf 12282388647) (lf 16980484269) (lf 136354475212896) (lf 12282388647))) (node (node (lf 112711552966797) (lf 7896134315035445444742) (lf 3416479) (lf 112711552966797)) (node (lf 120407194837147) (lf 186923151433748) (lf 123155772080156) (lf 120407194837147)) (node (lf 1433773) (lf 12986944728738600452128) (lf 123157516910646) (lf 1433773)) (node (lf 1116992775226982552) (lf 2056403) (lf 139654620758136) (lf 1116992775226982552)))) (node (node (node (lf 1597587) (lf 139100905906333) (lf 1040439) (lf 1597587)) (node (lf 29138736029715) (lf 1794253) (lf 3408201) (lf 29138736029715)) (node (lf 1318945) (lf 999917328870719638) (lf 1597603) (lf 1318945)) (node (lf 16040452263) (lf 131407277777063) (lf 16913031292) (lf 16040452263))) (node (node (lf 13355786375) (lf 1548465) (lf 1711436585126035516) (lf 13355786375)) (node (lf 117110136283269) (lf 14027448463) (lf 3383707) (lf 117110136283269)) (node (lf 303139) (lf 136904298930377) (lf 16912449571) (lf 303139)) (node (lf 33538661720085) (lf 136904835915977) (lf 138552693194836) (lf 33538661720085))) (node (node (lf 92918464454789) (lf 14295801989) (lf 8523817073) (lf 92918464454789)) (node (lf 118209782210711) (lf 941365585509941392) (lf 117657945423896) (lf 118209782210711)) (node (lf 88859811120685952352403462) (lf 123710025162959) (lf 116560312827956) (lf 88859811120685952352403462)) (node (lf 855784546461073558) (lf 1957999) (lf 136354877866086) (lf 855784546461073558))) (node (node (lf 927837190414786694) (lf 44535120437257) (lf 3178765) (lf 927837190414786694)) (node (lf 120409073868947) (lf 1098997070630109380) (lf 139648446742556) (lf 120409073868947)) (node (lf 1532067) (lf 123709957996704) (lf 136351656640566) (lf 1532067)) (node (lf 12819325107) (lf 1126034062429536434) (lf 12819325107) (lf 12819325107)))) (node (node (node (lf 11074084997) (lf 17114325179) (lf 2039929) (lf 11074084997)) (node (lf 46732801155093) (lf 1053962173398220994) (lf 3391829) (lf 46732801155093)) (node (lf 18143888220177) (lf 119311441764505) (lf 14362001443) (lf 18143888220177)) (node (lf 1450033) (lf 1071984270166999238) (lf 123158724870216) (lf 1450033))) (node (node (lf 13355901063) (lf 581699) (lf 139105000063164) (lf 13355901063)) (node (lf 7822230220957885309060) (lf 16040845519) (lf 136349106503696) (lf 7822230220957885309060)) (node (lf 1466531) (lf 14698569883) (lf 100066832859176) (lf 1466531)) (node (lf 1387141674136010772) (lf 16712016041) (lf 15772336214) (lf 1387141674136010772))) (node (node (lf 6198790635083801870468) (lf 118211393167559) (lf 8389599329) (lf 6198790635083801870468)) (node (lf 10330320810210796666888) (lf 14698586323) (lf 136349643374616) (lf 10330320810210796666888)) (node (lf 127005875298439) (lf 140202833862815) (lf 136351522422836) (lf 127005875298439)) (node (lf 1499289) (lf 1076488969238724782) (lf 16644923512) (lf 1499289))) (node (node (lf 6493974569610265067656) (lf 119310502125765) (lf 3473689) (lf 6493974569610265067656)) (node (lf 51131384569869) (lf 1098995421161226388) (lf 109961766567966) (lf 51131384569869)) (node (lf 15906250925) (lf 15906709701) (lf 14227767363) (lf 15906250925)) (node (lf 1548349) (lf 2072821) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1204357) (lf 139100906021021) (lf 16443416757) (lf 1204357)) (node (lf 7674638256168252833928) (lf 8560226109437932765320) (lf 3408169) (lf 7674638256168252833928)) (node (lf 846764701413228692) (lf 122610110881991) (lf 138549069316126) (lf 846764701413228692)) (node (lf 15906218125) (lf 1099008067021586596) (lf 15033983072) (lf 15906218125))) (node (node (lf 11074183301) (lf 17114325167) (lf 16980598971) (lf 11074183301)) (node (lf 117110136283283) (lf 15906480325) (lf 3514795) (lf 117110136283283)) (node (lf 10805829777) (lf 136903762043033) (lf 15436374118) (lf 10805829777)) (node (lf 11879686289) (lf 1908841) (lf 139651399532616) (lf 11879686289))) (node (node (lf 22541666230281) (lf 1613893) (lf 140204511707326) (lf 22541666230281)) (node (lf 30238247673863) (lf 62127843385361) (lf 92369177608216) (lf 30238247673863)) (node (lf 11342749829) (lf 68725987057693) (lf 11275206696) (lf 11342749829)) (node (lf 9002857884217955877012) (lf 2056427) (lf 126458870415456) (lf 9002857884217955877012))) (node (node (lf 95118293082253) (lf 127007083520135) (lf 3195139) (lf 95118293082253)) (node (lf 14563877013) (lf 8043744303020015894674) (lf 100066027552796) (lf 14563877013)) (node (lf 10920940892388331913224) (lf 140202699579551) (lf 109963377180726) (lf 10920940892388331913224)) (node (lf 1384601) (lf 2007251) (lf 16912449648) (lf 1384601)))) (node (node (node (lf 1335431) (lf 12684992669) (lf 991287) (lf 1335431)) (node (lf 12013756563) (lf 12175328519692063703106) (lf 3506485) (lf 12013756563)) (node (lf 8191210140627843104918) (lf 999917878962176150) (lf 12080930868) (lf 8191210140627843104918)) (node (lf 16040468655) (lf 1099008067021340836) (lf 1597552) (lf 16040468655))) (node (node (lf 9597689991) (lf 140200551768223) (lf 2072701) (lf 9597689991)) (node (lf 99516339626117) (lf 14027448519) (lf 3219847) (lf 99516339626117)) (node (lf 15100813469) (lf 136903762026697) (lf 1335408) (lf 15100813469)) (node (lf 12282388627) (lf 16712016103) (lf 15772319828) (lf 12282388627))) (node (node (lf 110510650499207) (lf 14295834821) (lf 8523849849) (lf 110510650499207)) (node (lf 118209782145171) (lf 123709085556937) (lf 13087473688) (lf 118209782145171)) (node (lf 6641602578041397330052) (lf 69825498701903) (lf 100067638165556) (lf 6641602578041397330052)) (node (lf 12819292327) (lf 15906480301) (lf 138553498501216) (lf 12819292327))) (node (node (lf 918828891648401540) (lf 8486430125394151096454) (lf 3514795) (lf 918828891648401540)) (node (lf 102814874558611) (lf 186922681532436) (lf 10469900316) (lf 102814874558611)) (node (lf 1417379) (lf 123710025179345) (lf 126456051843126) (lf 1417379)) (node (lf 12819341499) (lf 2056371) (lf 139654889193596) (lf 12819341499)))) (node (node (node (lf 873787397950718084) (lf 1564735) (lf 843863) (lf 873787397950718084)) (node (lf 29139004497941) (lf 1695939) (lf 3457353) (lf 29139004497941)) (node (lf 18144022470681) (lf 123709622509781) (lf 13422362659) (lf 18144022470681)) (node (lf 12819226767) (lf 128108608413863) (lf 17047249022) (lf 12819226767))) (node (node (lf 10134610055) (lf 1548449) (lf 139105000128748) (lf 10134610055)) (node (lf 6641530511650192507012) (lf 14966972615) (lf 83572547584016) (lf 6641530511650192507012)) (node (lf 319523) (lf 136904298930329) (lf 16912769148) (lf 319523)) (node (lf 169328817643556) (lf 136904835915945) (lf 139652204838996) (lf 169328817643556))) (node (node (lf 110510650499205) (lf 7822338331541218279556) (lf 8523817057) (lf 110510650499205)) (node (lf 118209782145159) (lf 1008921229322158224) (lf 123155503644696) (lf 118209782145159)) (node (lf 127005338443943) (lf 140202833862871) (lf 117659824472116) (lf 127005338443943)) (node (lf 1499317) (lf 140203773452495) (lf 138553901154406) (lf 1499317))) (node (node (lf 927837191354310790) (lf 12101532526851584983048) (lf 3457297) (lf 927837191354310790)) (node (lf 837756402579759250) (lf 972894631594852500) (lf 10940039198) (lf 837756402579759250)) (node (lf 1053944579064430754) (lf 1013431976446263456) (lf 138550679928886) (lf 1053944579064430754)) (node (lf 12550824091) (lf 16980582645) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 13221568645) (lf 12819292335) (lf 16712016089) (lf 13221568645)) (node (lf 46732801187861) (lf 7315496973) (lf 3490133) (lf 46732801187861)) (node (lf 53328528777241) (lf 123709622509769) (lf 14362632278) (lf 53328528777241)) (node (lf 62125695639569) (lf 1071984270166999206) (lf 126457259802696) (lf 62125695639569))) (node (node (lf 13356032135) (lf 1614019) (lf 139104597409980) (lf 13356032135)) (node (lf 1237015) (lf 16040714383) (lf 139647641436176) (lf 1237015)) (node (lf 1859747) (lf 16846119067) (lf 11274838056) (lf 1859747)) (node (lf 12148170917) (lf 15638012073) (lf 14362214486) (lf 12148170917))) (node (node (lf 7379454317793767399558) (lf 127007486189767) (lf 8389533793) (lf 7379454317793767399558)) (node (lf 1261025489527685140) (lf 14295916691) (lf 138548666662936) (lf 1261025489527685140)) (node (lf 6715398561535624495238) (lf 140202699612375) (lf 138550545711156) (lf 6715398561535624495238)) (node (lf 2039991) (lf 1144045712696787118) (lf 16912449643) (lf 2039991))) (node (node (lf 7674566190327676371080) (lf 128107132035209) (lf 3490073) (lf 7674566190327676371080)) (node (lf 85837127663781805736230924) (lf 1098997070629994644) (lf 116558836432926) (lf 85837127663781805736230924)) (node (lf 12684992677) (lf 15906709669) (lf 14228676692) (lf 12684992677)) (node (lf 68723570810909) (lf 16980549845) (lf 68723570810909) (lf 68723570810909))))) (node (node (node (node (lf 1335429) (lf 12685058221) (lf 1040505) (lf 1335429)) (node (lf 10134659219) (lf 8560262138234951729288) (lf 3457321) (lf 10134659219)) (node (lf 846764701413228684) (lf 122610110881943) (lf 139648580960286) (lf 846764701413228684)) (node (lf 3288719399) (lf 1062977070576468132) (lf 15435874371) (lf 3288719399))) (node (node (lf 13221666949) (lf 17114325151) (lf 17114816731) (lf 13221666949)) (node (lf 117108525703317) (lf 13758931085) (lf 3539297) (lf 117108525703317)) (node (lf 15100813471) (lf 123709622493385) (lf 1925155) (lf 15100813471)) (node (lf 11879653521) (lf 62129454243881) (lf 117661971955796) (lf 11879653521))) (node (node (lf 40133852274697) (lf 46734412161093) (lf 140204511576254) (lf 40133852274697)) (node (lf 47830433718279) (lf 123709085573321) (lf 98966247473176) (lf 47830433718279)) (node (lf 12148121765) (lf 68725718556701) (lf 136350717116456) (lf 12148121765)) (node (lf 1499191) (lf 1941613) (lf 15772418144) (lf 1499191))) (node (node (lf 112710479126669) (lf 127008023109831) (lf 3227907) (lf 112710479126669)) (node (lf 87421711769747) (lf 1744981) (lf 116558702215196) (lf 87421711769747)) (node (lf 11342766245) (lf 140202699514015) (lf 116560447045686) (lf 11342766245)) (node (lf 2039977) (lf 2007219) (lf 17046683760) (lf 2039977)))) (node (node (node (lf 1597575) (lf 16980091053) (lf 1040487) (lf 1597575)) (node (lf 14161240211) (lf 1695949) (lf 3522869) (lf 14161240211)) (node (lf 8191210140627843104910) (lf 972895731106496662) (lf 12214255651) (lf 8191210140627843104910)) (node (lf 12819226791) (lf 1892455) (lf 16643981379) (lf 12819226791))) (node (node (lf 10134560903) (lf 1564861) (lf 8389501021) (lf 10134560903)) (node (lf 117108525670533) (lf 14966989007) (lf 3416479) (lf 117108525670533)) (node (lf 15100813465) (lf 119311307448473) (lf 16643981347) (lf 15100813465)) (node (lf 6863008549520194945170) (lf 15638257865) (lf 14227996756) (lf 6863008549520194945170))) (node (node (lf 110511187370119) (lf 14295867589) (lf 8523849841) (lf 110511187370119)) (node (lf 100615985488007) (lf 114912724066449) (lf 109961363914776) (lf 100615985488007)) (node (lf 1368103) (lf 123710025195735) (lf 12080144436) (lf 1368103)) (node (lf 12282290327) (lf 139104127393965) (lf 139653010145376) (lf 12282290327))) (node (node (lf 87420906365063) (lf 8486466157489704943750) (lf 3547567) (lf 87420906365063)) (node (lf 120407060603027) (lf 119311307530389) (lf 136349911810076) (lf 120407060603027)) (node (lf 1532077) (lf 123709958062288) (lf 15772074038) (lf 1532077)) (node (lf 12685107379) (lf 1859795) (lf 12685107379) (lf 12685107379)))) (node (node (node (lf 872488965) (lf 12819325111) (lf 843831) (lf 872488965)) (node (lf 46731190542357) (lf 1794255) (lf 3539273) (lf 46731190542357)) (node (lf 18144022437905) (lf 119311441764553) (lf 14227767331) (lf 18144022437905)) (node (lf 16040583343) (lf 127008828350631) (lf 116561655005256) (lf 16040583343))) (node (node (lf 11208351879) (lf 104466222547104) (lf 1139548161054703804) (lf 11208351879)) (node (lf 7822230220957885309074) (lf 16040714439) (lf 109960827043856) (lf 7822230220957885309074)) (node (lf 1351843) (lf 8265118743802991411352) (lf 17046683683) (lf 1351843)) (node (lf 169328817643540) (lf 128108608430249) (lf 123159664394326) (lf 169328817643540))) (node (node (lf 110511187370117) (lf 1630279) (lf 8523751521) (lf 110511187370117)) (node (lf 6715326495144419672198) (lf 1008921229187940496) (lf 15771828248) (lf 6715326495144419672198)) (node (lf 127005875364007) (lf 123710025162911) (lf 123157382692916) (lf 127005875364007)) (node (lf 16711606453) (lf 140203773452463) (lf 139653412798566) (lf 16711606453))) (node (node (lf 1187857) (lf 12101532530700077023240) (lf 3375385) (lf 1187857)) (node (lf 981886983818403986) (lf 1098997070630109332) (lf 100066161770526) (lf 981886983818403986)) (node (lf 7315234829) (lf 123709555343520) (lf 139650191573046) (lf 7315234829)) (node (lf 16845856923) (lf 2040053) (lf 16845856923) (lf 16845856923)))) (node (node (node (lf 10000375941) (lf 12819292319) (lf 136905574121688) (lf 10000375941)) (node (lf 117108257235091) (lf 14027432133) (lf 3539285) (lf 117108257235091)) (node (lf 53328528744465) (lf 136904298930391) (lf 15033172003) (lf 53328528744465)) (node (lf 11879702697) (lf 1044962122311188646) (lf 13422690376) (lf 11879702697))) (node (node (lf 1122313) (lf 1630403) (lf 2089087) (lf 1122313)) (node (lf 30238247673875) (lf 8781650092566125265038) (lf 85772107743256) (lf 30238247673875)) (node (lf 1351717) (lf 1126021967331868826) (lf 116559507521576) (lf 1351717)) (node (lf 12148170901) (lf 1117020816129196200) (lf 136353804124246) (lf 12148170901))) (node (node (lf 7379454317793767399556) (lf 113812943986823) (lf 8121098337) (lf 7379454317793767399556)) (node (lf 1261021641035644936) (lf 14698602707) (lf 139648178307096) (lf 1261021641035644936)) (node (lf 1384489) (lf 140202699612319) (lf 139650057355316) (lf 1384489)) (node (lf 1482921) (lf 111225344864161882050265136) (lf 16913358972) (lf 1482921))) (node (node (lf 7674638247921714299016) (lf 128107668906121) (lf 3522841) (lf 7674638247921714299016)) (node (lf 103914654638229) (lf 1761367) (lf 123155906297886) (lf 103914654638229)) (node (lf 11611185293) (lf 15637979301) (lf 14362001475) (lf 11611185293)) (node (lf 12685107381) (lf 16980549813) (lf 12685107381) (lf 12685107381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17be10d822502e9 0x11dc23884a10601 0xf8421d430181c2 0x26c0db443b887a) (w 0x11dc2598490887b 0xe1c1f1838c88e3 0xe360cc8072870f 0x3e223bc3eb0885)) (q (w 0x1246081810903e2 0xbd617e83e505e9 0xff417ec4210869 0xd4c12d83108943) (w 0x17c604a81b68967 0x157c17ec3f505f9 0x88c0ba45f38aba 0x108421c42198432))) (q (q (w 0x7a40f285468beb 0x82c1ff85f48bef 0x17e61fa841e87ff 0xdc22fdc3f9083d) (w 0x111a2fec12706b6 0x126a2ffc365044e 0xef41c14601895e 0x1816130839e8c07)) (q (w 0x6e2251c4a50945 0xc3a235c46b0912 0x79c26d460784c2 0xbca262c5f7098a) (w 0x98c18842498492 0x11b424045f786aa 0x12061f2830e88db 0x442304c2d905ed)))) (q (q (q (w 0x10442f5460b844e 0x183e21281748c1b 0xa22308c3fd05ed 0x1222309c287053e) (w 0x164400a4615895e 0x129424645918a62 0x6e430cc49d0c2f 0x127230ec2ed0c37)) (q (w 0x108c19f449d894a 0xf9e1f384348c3f 0x3be17180ef067d 0xb8e093835b0c15) (w 0x13d627a84f90029 0x6ba07ec34501f9 0x79c0f1815d02e2 0x93417c44f98272))) (q (q (w 0xa7c15083828c17 0x122425784848c43 0x189612683888c47 0x1362313c32d083d) (w 0x18ae26f862988ae 0xf4225ac0490969 0x18b61c183890302 0x126e24d84af0925)) (q (w 0xe12317c3c90705 0x84c0ba46318792 0x6ac1f94205840a 0x18ce21183f28427) (w 0x109414d83cf02e9 0x81421d84390846 0x18d622e84d8879f 0x73426984190991))))) (q (q (q (q (w 0x107c2218445060a 0x137231bc3f50842 0x18ac31b86358c6a 0x572315c399072a) (w 0x4e431bc18f03ce 0xfdc20f4639807a 0x18f622e85bc8c77 0xe2409f861b05d5)) (q (w 0x156230dc09b0682 0x186c0f1863f88ba 0x107c182833704f6 0xda431c844507c2) (w 0x18ac1cb8399072a 0x18dc224461b85ce 0xe6401e81390c36 0xc14221461b83ba))) (q (q (w 0xc141f0841e8c6f 0x107a320c449088a 0x16ba321c3f90632 0xf84135841f065a) (w 0x19162248445056a 0xbfc01e823f0c72 0x73411f86448c73 0xe5401e82ff0c72)) (q (w 0x18e630d845d0732 0x5d2322c6430b5d 0x19142de46478852 0xe5430d845d0c72) (w 0x11fe237847e8c37 0x2271c09709c5 0xe0a233c46908ce 0x11742f3446987ee)))) (q (q (q (w 0x57230dc61b0c73 0x62411b4645831e 0x114430d4189831e 0x5560aa81748c37) (w 0x12c16183ab04ed 0x192e07481068c93 0x123a326c09b0371 0x1264146446f88de)) (q (w 0x7fe0ff8174851b 0x107a247c4ab0951 0x12661fa84210c6e 0x622254c5a50b46) (w 0x47427983cf0422 0xf3e2f081390226 0x109c1af80eb067d 0x193e1e683848c6f))) (q (q (w 0x10a40b3829b02ea 0x734221815d084e 0x107c3208305031e 0xfdc01e8139047e) (w 0xe641ca85df0bda 0x13e2328c267072e 0x108c00283f303ba 0xe241e4829b04aa)) (q (w 0xfdc01e823f070a 0x12bc23c46538bc2 0x193407184898912 0x4fc0f1855f0136) (w 0x79c2a5804b0ca6 0x107c24c8303079e 0x8fc1fb86510952 0xb9c1cb8399072a)))))) (q (q (q (q (q (w 0x5321e7c26704c2 0xa421d81c102fa 0x7060b3813908d2 0x6f40a6800509f1) (w 0xa6c21183f30396 0x7041e081810792 0x59c01e8139047e 0xe5420f830307ea)) (q (w 0x6f61fa8267072e 0x138a0e0c4ab0929 0x2340d744958136 0x108c318829a8933) (w 0x12be1e583848953 0x18ac30d8457079d 0xfcc1e284a889c7 0xe541fa823f0396))) (q (q (w 0x107a0e5c267072e 0xe540e583f50606 0x72c20985708397 0x186c1e781bd09c6) (w 0x180423c41bd8c56 0x118c23080008397 0xf3c22b85e488c3 0x6f6315861b037a)) (q (w 0x11ec1e7c4ab090d 0x121e0ee857488c7 0x138e2e084a98832 0xf1432344f9837a) (w 0xbac0e580dc8c57 0x191e099864c8c63 0x7e227cc61b09f1 0x108422241ab8356)))) (q (q (q (w 0x19460f1855e83f3 0x170c0f3864503f1 0x191609c81c70832 0x7e2329c1dd0ad1) (w 0x7740ae8577031e 0x1916322813903ce 0xe6432284110ca5 0x13e43228413007a)) (q (w 0x6f61cc803d037a 0x6e2196c32d04d5 0x10642b844f98912 0x170a32ac5bd0c8b) (w 0x15da32bc5690826 0x195432b84570832 0x7e41fa841f0632 0x159c20985b48cab))) (q (q (w 0x5740c781f90caa 0xf409c81e703ba 0x19560de8399072a 0x182232bc2530711) (w 0x186c2d946098632 0x4120dec655037a 0x185c0db40e781ce 0x94c17a461788fa)) (q (w 0x196e12682f28cb3 0x6b616e81ad07e5 0x138a32ec4190ae9 0x138e32a82670c36) (w 0x8fc20f86430659 0xf40de84e307f2 0xc320dec1e9072a 0x7d41f9432d85b2))))) (q (q (q (q (w 0x64403941f783ee 0x7fe10381fe80e7 0xccc2b584190b6d 0xf8415a841f04d6) (w 0x63c32084450892 0xf411f813902ba 0x6f41cc839503ce 0x9ec1e6846889c7)) (q (w 0xad420f829b04d6 0xf141f084270c56 0x73432084450892 0x8fc09c84e302ae) (w 0xe641cb8395007a 0xe5e20c85c2839b 0x173c2bb863b063e 0x7741ca81bd039a))) (q (q (w 0xe561528384839b 0x64403a44e38712 0x58c23180e28c37 0xcda320c04b0756) (w 0xbaa32ac26704ba 0x113c2f1465f868e 0xe7a331c5e90cc3 0x9e2332c3ad06f2)) (q (w 0xd4c185449b8936 0xb7c1a7830a8ccf 0x19ae06685908cd3 0x19b61108355088d) (w 0x12de0258045096d 0x19be100820d02e9 0x1592338c35b088d 0xadc1ee46738772)))) (q (q (q (w 0x19de0bf81088ceb 0xdda33cc3790739 0xd3c1b8467b859a 0x19fe1bf82f88cfb) (w 0xcb2340c2570745 0xe40ae432d862a 0x15c20c7c18f03a2 0xe7a0e8c57708a6)) (q (w 0x113c2f546838066 0x1a1e22785e88d0b 0x9e2344c3a3077d 0xa841bb468b858a) (w 0x1a3e1aa83108d1b 0x12f2348c17b0715 0x20a349c5e7033a 0xd54186408380de))) (q (q (w 0x12e40ce85ae8d2b 0x83c10181748d2f 0x1a6e04e865e8d33 0xe2a306c40b0c19) (w 0x1a7e21a869d87d2 0x18ac0ba8229088d 0x116422985ec8453 0xe3615e838c8d43)) (q (w 0x1ca30dc0370c35 0x4e40c74037806e 0x63e09d81ae80e7 0x9ba0d7c3c50855) (w 0xf0c1ed426f847e 0x9b611f826c87b7 0xb92135c23f04d5 0x8f412a42e58482))))))) (q (q (q (q (q (q (w 0x10ae18e84b284ab 0xf720aec13902b9 0xf041e843dd8786 0x53609b814c87a3) (w 0x19d20fac1f50931 0x4d40a944998786 0x12ce18e85f682a7 0x12ba2fbc4010c49)) (q (w 0x100432b44af87f6 0x195e1fd869e8c4b 0x11d2000c4650001 0x129423e44658956) (w 0x6256800088eb 0x5214ac2950029 0x8f400a42418482 0x8fe11f8014847b))) (q (q (w 0x52121c2430029 0xa6400a42918522 0x11f62be80148533 0x52252c5930029) (w 0x163400a44ab8b2a 0x15f62c08014895b 0x522b1c5630029 0x133400a45818b12)) (q (w 0x16162c28014899b 0xa6a00ac5510029 0x144c14d40138026 0x26004829a8a27) (w 0x144a007c00f0535 0x4ec0fa429b8a52 0x90e09e824283eb 0x129223ec51908f9)))) (q (q (q (w 0x14e425544a58a6a 0x12b629684ac8957 0x158a289c51d0af9 0x14942c045298a22) (w 0x133626184cc8aa3 0x522b1c5210b09 0x4c2c840158a1a 0x15f62ed8009001e)) (q (w 0x72e07181cb05d1 0x183a2c0c343012e 0x161621d843902f6 0x5d22c4c421088d) (w 0x119a2c6c1a50342 0xfac1874467817e 0x176c2c684ba8b27 0x180417545958a62))) (q (q (w 0x304318460f88f2 0xd9411385888c63 0x2400784aa8ceb 0x154042469f8bc2) (w 0x13404146a380c6 0x1a96032807a8107 0x1642233c0c508cd 0x1642041c6a30106)) (q (w 0x19aa351c0cb01a2 0x86411b466b81aa 0x178425e8507024a 0x12c0b041258a72) (w 0x1aa61f684388d4f 0x1aae29983ff0a6d 0x9da356c2610735 0x55c0e946af8096))))) (q (q (q (q (w 0xb6418b86068d63 0x11ec1e781628c0f 0x1ad623181648d67 0x144a35bc013047d) (w 0x16ec0098009001e 0x20e09080828d73 0x9e2090c66b0619 0x722335c47b0382)) (q (w 0xa320e4c0e108e2 0x1a7a146c34d0696 0x36a1a5c5e10026 0xd042ba434d88ea) (w 0x96c13186b688e3 0x4c00784ac8d3f 0x29411f46b78bb2 0x40607581008d77))) (q (q (w 0xe7c1cd819302b9 0xa2400e82808d7b 0x29605282f8803b 0x90217cc19707b5) (w 0x19c08446bf85c2 0x1b0e1ae830a8d83 0x7361cd81cd0739 0xadc13646c5887e)) (q (w 0x22c07c43918722 0x1b1e22e854481f3 0x9ba364c2c706e9 0xc434146cb856a) (w 0x1b3622f85448d07 0x151a367c3cb0875 0x13c12046cd8d9a 0xc3415a826c809f)))) (q (q (q (w 0xe6c0de839c8da3 0xeb41bc8468837b 0x1b5616c830e8da7 0x17d236bc24d05e9) (w 0xde40de46d98422 0xb6417946db875a 0x1b7e193865a8dbb 0xdba370c3270dad)) (q (w 0xfca371c353058e 0x9c17b46e586f2 0x1ba61fc86e785e6 0x153a375c3b9083d) (w 0x4742c0454f83c6 0x1bb609783708b03 0x15fa377c09501b9 0x18640db46f18832))) (q (q (w 0x11240cc81108c33 0x1bd620082f68de7 0x158237bc3fb0871 0x1bee2c786f9881a) (w 0x9761ea825d0735 0xdc2034c0690921 0xd4c36446fd86ae 0x1bfe1fd84348d93)) (q (w 0x3da380c3590891 0x53207bc1f10412 0x84421d47038302 0x1bd616c86f48e0b) (w 0xfec383c2110871 0x1c2e1ad84488e13 0xfec210820f086d 0xc64186470d8796)))))) (q (q (q (q (q (w 0x1c461fa84388e1f 0x107a389c1130211 0x4b41b94715875a 0x1bc618f86f08e2f) (w 0xeb42c384170ac1 0xc2c01d830c8b0f 0x1c6616c83190077 0x107a29ec1e70a79)) (q (w 0xb7c007471b8646 0x184c1878311055e 0xc401c83230512 0x34606883128063) (w 0x1c52309c31f083d 0x26c176471587ee 0x8e6300854f0472 0xbb622182f9088d))) (q (q (w 0x92217cc4010c15 0x153e16c831707fa 0xea305c1f10ded 0x1a3421d471d87d6) (w 0x1c8612582828e3f 0x1b5a391c35b06e5 0xb7417b40ab8156 0x1c960c283d08daf)) (q (w 0x187a393c2dd05f1 0xff436c461f869e 0xabc15884488e53 0x1cb601d823e8e57) (w 0x10d2397c12f0cf5 0xa84398c2f307d6 0xdda399c3fd053e 0x18ec2c74735825e)))) (q (q (q (w 0x1be42c785870df2 0x1ce611a84388e6f 0x1be42c786f10e6d 0x10642b046f18ac2) (w 0x192411c84928ac3 0x15e419284cb0476 0x14f437885830646 0x15fc321841f0af6)) (q (w 0x8e61fb85870ac2 0x98433280310d79 0x162a018c3790766 0x9b418542398472) (w 0x8e611c86fa8477 0x1b72055c32f0155 0x108433643b3849a 0xe2438183828927))) (q (q (w 0x1c9a265c3e507de 0xff4179453d813e 0x15e61aa84428ac3 0x11f22bdc17f0299) (w 0x16b400780090026 0xc3413486be88fb 0x6341ee457f8622 0xadc019826e8b07)) (q (w 0x17ea2c3c2810516 0xa40a6458b8652 0x3c00984cc8b5b 0x187a266c4d70012) (w 0xb3400744d785be 0x7b40ba45fb858e 0x7b621c84350306 0x187e2ec80090d6d))))) (q (q (q (q (w 0xeca324c1150ddd 0xb7c36143b38802 0x1afe1e6838a8d6f 0x1b0e0cc82bd07b5) (w 0x1a9a36ec3b90a29 0x14aa09ac133026a 0x114c29546a788b2 0x19e229bc5370ddf)) (q (w 0x1a9c299467982ae 0x10b437786aa8de3 0x1aac0f1852e8d57 0x1ab61bc86ac8d57) (w 0xc4a377c2a504a9 0x1bc237cc44b07d6 0x1aae0f1852f0d56 0xe74378c2b704d5))) (q (q (w 0x93420082fa8df7 0x1c9e09683768e07 0x1302313c3f90c4d 0x774287473783d2) (w 0x1cf61f582fa8e77 0xdda235c46b0909 0x106439d42af855e 0x142a242c40b0a5e)) (q (w 0xbda323c6ab0c8e 0xc641fc82d90122 0x4cc0dc84850a36 0x189a099c6ab0a16) (w 0xf3c09a85150772 0x1992099c1330916 0x181c1308031039e 0xeac1d385150a46)))) (q (q (q (w 0x146c293815f0266 0x146a018c52b090a 0x14241dd84850c86 0x4d2018c7370062) (w 0xc8c26085150756 0x14ac242851b064a 0x79c284848b079e 0x1b72099c3f7083e)) (q (w 0xf3c0f484c1026a 0xe940f385090916 0x191c26041338266 0x4cc018851703d2) (w 0x4ce1aa86ec8063 0x146c22f866d0a3d 0x14ac018852f090a 0xc429785370842))) (q (q (w 0x4d4206850e826b 0x1a9c29980310a5e 0xfca018c0310a5e 0x7dc0fa80eb035e) (w 0x4d6154872481d7 0x1c3a242c3f90c11 0xc5c1d944c185b2 0x1426197853c8767)) (q (w 0x1b8a285c4010dbd 0xc02f450f863a 0xa3c16a405d80ba 0x1405d405f85ae) (w 0x1442c840b7816e 0xa9c08340bb8a8e 0x12dc25a84ce85ab 0x12d6152843a85af)))))))) (q (q (q (q (q (q (q (w 0x12de20584150ba5 0x179a28ac0c901bd 0x113635085e5089a 0x1aea28bc45f0bcd) (w 0xb7c18940b38166 0x102c20685688a37 0x148e20c85be8a3f 0x1792293c51f0ae6)) (q (w 0xdc222dc45b08be 0xd5418942af855e 0x14be18a85608a57 0x19a2299c2270ce1) (w 0xb2c004453784c2 0xf2c21a453d85a2 0xf8c1f782fa8c0f 0x118601884608c13))) (q (q (w 0x119a000c0310001 0xc6c2df40318062 0xcc4269431b89b6 0x1ab218dc31b0632) (w 0x3c2b14331875e 0x119e2e380130012 0xc3617080cd0619 0x13821f3c3ed07cd)) (q (w 0x175a270c1170236 0x139a313c4070812 0xdda273c09b012a 0x422323c12f0642) (w 0x552338c1850306 0x9b418841558272 0x5ec11b457f8afe 0x53c34041838306)))) (q (q (q (w 0x1a86019826a8d03 0x177a068c26901a1 0xfd421b46a788b2 0x1aae22f8466886f) (w 0x10da356c11701c5 0x37a21bc3c1078a 0x115c23346bb8136 0x188e31181b48dbb)) (q (w 0xe0a36fc04502c5 0x8fa376c3850b5a 0x9aa387c0270112 0x14ba392c31f0666) (w 0xb64373452f85b2 0xf142bc473787fa 0xf0421a45798786 0x1cee2ef83f5078a))) (q (q (w 0x72606081190391 0x16ea39fc13f02c9 0x11742e385790832 0x111411784370bbe) (w 0x17641e183c50bc2 0x1cea1e1c1dd0ade 0xf0e2ec83c3089e 0x6da21bc0250299)) (q (w 0xf1437f456f83f6 0x12c13c43c18782 0x17641e086a684f3 0x19621e0c3c30bb6) (w 0x7542bb43c3815e 0x5940c38152878b 0x114c2ac415382c2 0x16140c481d2830f))))) (q (q (q (q (w 0x6261e083fb046e 0xe7a2bcc4210e11 0x120c0a945bb82b6 0x6241fd86a882a7) (w 0x120e1fd85f48313 0x15ea1e2c3c50abd 0x16222bdc38b0042 0x88422345c78442)) (q (w 0x176e1f483828bb3 0x17ba2efc3cb0299 0xf040ba45e18782 0x8661e0821882eb) (w 0x18b2102c3c10409 0xf040ff45ef8782 0x18b61e0866e83ff 0x8a232cc3c10d31))) (q (q (w 0xf0400442298782 0x16161e085848013 0x3a2c6c3c10b19 0xf04009400f8782) (w 0x19be1e0869e8027 0x17ea0f6c3c103d9 0xf0429e45fb8782 0x5561e081548a7b)) (q (w 0xf061bc83af0bdd 0x5234cc4590b91 0x4c29440158012 0x3c2a8469f8012) (w 0x52353c0090026 0x129200ac013001e 0x44003800d08b2 0x1bfe22f85588d53)))) (q (q (q (w 0x1cee2a6809b0991 0x131a116c22d0de5 0x125624a84bf013a 0x1ea263c22d0451) (w 0x30c32446f380e2 0x1d0621881b68c93 0xad43a1c2b70885 0x5f421d474584de)) (q (w 0x1a6634c85cc8e8f 0x1a7a303c3fb0c0d 0x85c0ba469f801e 0x1d2e1a184f28e93) (w 0xe7a3a4c21d0e91 0x1d361da86fb8df6 0x25e277809709b5 0x1d3e16582d10af9))) (q (q (w 0x5d21afc35f0af9 0xf5c36247518796 0x9c37743b5876a 0x1d32377c389070a) (w 0x19ac07047538d06 0x1d5612a85ee8cd7 0x8a20f6c19703d9 0x115c2f143b5876a)) (q (w 0x15c23acc5eb0eaf 0xd642be475b88ba 0x11742f1475d86a2 0xd7e1b3835e8ebf) (w 0x155a3b0c6390bd9 0xb342be463f8c7e 0x13160af84c48ec7 0x12ea3b2c45d0b95)))))) (q (q (q (q (q (w 0x10642b64767822e 0x176c21a456d882a 0x176e1fd83c90496 0x111a3b4c1fb0be9) (w 0x167a0f6c44303da 0x1c342f0476b88ae 0x6da3b7c4470edb 0xaec2c447698ed2)) (q (w 0x1c4215dc421088a 0x1bc435e47118842 0x1dc61e983de8de3 0x37a3b9c3330dd5) (w 0x7742a646b58d6a 0x1dd60ee85768a9b 0x111432c83d70ad9 0x10840ee822f0a22))) (q (q (w 0x104420c87750e22 0x15360f1854c8eef 0x18a23bcc3c90869 0x122406f462983d2) (w 0x1df60be814c8ef7 0x7e41eb86590be9 0x14c4386c70d0bc2 0x177c1c4477f87f6)) (q (w 0x17aa2efc3fb0706 0x1ddc2e984110efe 0x1dde01c839e8823 0x7e23bfc659046d) (w 0x1e063b6865907ae 0x15ca3c1c7590b95 0x2c35e47858832 0x16160d085848f0f)))) (q (q (q (w 0x172a3c4c0c30a05 0x105420847578eae 0x1e2e3b685888823 0x6ea208c40b0821) (w 0x92c31741bb8912 0x1e36001814c8c5f 0x1e3e37681790709 0x1bb23a8c4250ea1)) (q (w 0x10ea3c8c43507d2 0x81610284390ea2 0xc3a8c2550bbd 0xf2c3a384ae8f27) (w 0x1e560be838a8e8f 0xb9233cc3d70cf1 0x14da047c08f0676 0xd7428d42e5863a))) (q (q (w 0x146e18a87368677 0x1de229bc3f70ee5 0xfec102473787f6 0x14560258514840b) (w 0xea61d583a90ba1 0x15ba3cbc1e909a9 0xfb40e9456f8c2a 0xb3416380088f33)) (q (w 0xeb41ea86c48f37 0xf8c21c479d86f2 0xb7430843e387d2 0x88415d479f8146) (w 0x1e8e01282f48f43 0x5d22c2c585046d 0x2bc084415782ae 0x51431247a580c6))))) (q (q (q (q (w 0x28c07347a786f2 0x1ea6194871481cf 0xa6c00780130479 0xc02129c253049e) (w 0x54a020c04104b2 0x31c02040018002 0x31e1d582788083 0x1f20a9c0ef0025)) (q (w 0xac4007425980de 0xb6c17947ab853e 0xaee3b682ba8f5b 0x145a3b6c4570bd5) (w 0x1d663ac851788aa 0x120a3d7c61701b9 0x11c2d047818f02 0xb6c1f947b18976))) (q (q (w 0x90405a82fa8f67 0xa6c0098009001e 0x1ed61fe83c904a6 0xbea0ddc1bb01c5) (w 0x14e221bc38b086e 0xb6c28547b788a6 0x1eee04380b48f73 0x53227cc4f90a29)) (q (w 0xeac2e4451583ce 0x94c3da87308f7b 0xa6c120473187fa 0xfac39b800f0f6b) (w 0x1cc42b0879f0786 0xe9c2ce43c384a6 0xbca1d4c3a90b3e 0xa2a2cec24d065e)))) (q (q (q (w 0x9341978059077a 0x1cc61de85f680b3 0x10da3cfc0090481 0x2a426544378f2a) (w 0x1efe010814c8f2b 0x382067c0cf03a5 0x85c0d541d3822a 0x33e0ad80ce8357)) (q (w 0xf6a0b4c18d02d1 0xc4c0c98399056e 0x111c22483eb0f32 0xd5418e830a842f) (w 0x19b633683eb0733 0x1f0616c83150615 0xdc23e1c3e50615 0x94c17947c5825a))) (q (q (w 0xbd43ca82f28f8f 0x18614e80608f2b 0xe741cd803d02b9 0x27430c869a807b) (w 0x5ce0b980f4853b 0xdc411a84230ded 0x1a6e01d826c8c33 0x4ee09d813d07e5)) (q (w 0xf160e384070789 0x3d20b9c01102e5 0x1bde211860b8c16 0x1ac63a486b102e9) (w 0x234189826d0c0e 0x1bdc005808b01e6 0xa5c093812d02e6 0xc7416f842309ae))))))) (q (q (q (q (q (q (w 0x9b2045c34f0c32 0x2c079808d0d62 0x7c40c4408d852e 0x181c3a4808d01ea) (w 0x186418e84230612 0x182a046c34f09ae 0x108c0468313019a 0x2361a782df09ae)) (q (w 0xb4c038858d0efd 0x3c410f80d30222 0x232038c293052e 0x135c21180710e12) (w 0xd3c1b98619063a 0x1c41fd813a80e3 0x1c604582df0846 0x16fa045c4110aa9))) (q (q (w 0xd442ec408d8822 0x3ce0ce864081e3 0x170c0ee84070b7d 0x1044038842301e2) (w 0x146c05a861080e3 0xa6a07ac2d9062a 0x84409684b5055e 0x146418a852f01ea)) (q (w 0x16ba07ac0110a3a 0x8d421d417388a6 0x1efa10fc3c903e3 0xaac21d8657041e) (w 0x8d6166824b0792 0x5ce24981730b69 0x169c0b981dd0b61 0xd4c1e141738822)))) (q (q (q (w 0xb6418a851b0242 0xc3439641218b7e 0x146c1e183530f82 0x16f2186c2d9062a) (w 0x4843d085c308a6 0x486038830d03ba 0x10ec1f483eb086d 0x94c35c83c9086a)) (q (w 0xfec0b9830d0242 0x104403881d501ea 0x1e042dc40f583b2 0x147420384090b86) (w 0x7742df81218822 0xf2435c41738822 0x19643678748861b 0xf4c344421d843a))) (q (q (w 0x1abc1ef838904ae 0x53c34582c5048a 0x67428781630b42 0xf1c1e485e30afa) (w 0x7ec09f843b07c6 0x185402281b70c9a 0x123c0e083cf0136 0x13bc1088188829f)) (q (w 0x37c089811b017a 0x1c40a7847b01c6 0x156c04d821d008a 0x7640b981dd03aa) (w 0xdc3cc414f81ea 0xdcc08884390566 0x140c27783570422 0x44c08b811b017a))))) (q (q (q (q (w 0x53c23c80e301be 0x3d40ea855b0136 0x77425d821d008a 0x1e4201bc3fb02e6) (w 0x80c10786b1077e 0xfec1e4843b07ce 0xd4c18e83070afa 0x4c40ec837306ee)) (q (w 0xdc0ea80710e9e 0x151c0b981dd0a62 0x15f201bc1dd03b2 0x168418e85db0dc6) (w 0xe942a385e30756 0x136c01b8071029f 0xde0b981dd03b2 0x62408280d301f1))) (q (q (w 0x4c00487490172 0x5cc17380710536 0xf2409680f503aa 0x10e421287050796) (w 0x1b20c4c3fb0422 0x3e40838105003e 0xb2c156831301a6 0x10940c4835306e6)) (q (w 0x10e41e483cb07d6 0x1c41088705025a 0xe8a00fc3fb02e6 0xfac1898627039e) (w 0x55a036c3e30872 0x3e61bc83a30272 0x1b4101820f0c4e 0x124c1b982b1055a)))) (q (q (q (w 0x5cc1a983fb006e 0xbac07d807880db 0x18543008465036e 0xb14071847908f6) (w 0x179c34984bd05ae 0x137c2a584f30b4a 0x1b40898131080e 0x125401b81730926)) (q (w 0x3d40ec81d5003e 0x10ec2b7847880db 0xd2c16b83c901c6 0x1e620384df0a96) (w 0x137c279811b0979 0x1e624a840700f2 0x80c10783070d61 0x10ec1f3837706e6))) (q (q (w 0x14e41a583c905a2 0x124c03884070c4e 0x1e4098803702e6 0x5cc249807100da) (w 0x7640ea801f006e 0x5cc24983c501ea 0x101c1a5401f806e 0x75411a850f00db)) (q (w 0x5cc24981d900e2 0x1b2200fc037003e 0x76c00f4037863a 0xc2c1f783a2803f) (w 0xab4007826c80e3 0x3d60e8857280f3 0x195c09f862302c9 0x7ec2d786970756)))))) (q (q (q (q (q (w 0x1c7c150829f0092 0x11f429f84b90aa6 0xd3c15786470b2e 0x3ee097832106e2) (w 0xdc41a781e9029d 0x1cfa082c12f0642 0x6dc2458657079e 0x178c277819d013a)) (q (w 0xa7c02481fb0422 0x12ec2d0871f0542 0x103408285470afa 0xd3c157864703d2) (w 0x3ec097832106e2 0xd540f4801f01ea 0x126097832106e2 0x1242af81870ab5))) (q (q (w 0xc84097837106aa 0x191c00a82d103d2 0xc841b8834f055e 0xb44036409d825e) (w 0xd5404e80490e9e 0x191c1b882af069e 0xb9c0f48321025e 0xa6c11e852e8093)) (q (w 0x14f423e800f0026 0x1ccc169406d85a2 0xabc1a7806d01f6 0x4bc024864706e2) (w 0x1862024c1e10642 0x794024406d869e 0x19ec229857c8093 0x12401b832100da)))) (q (q (q (w 0xd2c30f81e9025e 0xdc190806d0cf6 0x19bc1cc812f0092 0x3c009829b0482) (w 0xc84036867b0012 0x1260978049006e 0xc2c187835701ad 0x1b43378049003e)) (q (w 0x1b8c007409d863a 0xc74036809d01eb 0x10ac09380d6813b 0x3ee006829b006e) (w 0x3ec04e80f50481 0xc740368049003e 0xb340178720813b 0x10d207ac263063a))) (q (q (w 0xf2407dc5930902 0x3d618e826301ea 0x3d429484130955 0x4c004801f013a) (w 0x3d600180d6813b 0x41620884510bd1 0x4be1ea82670735 0x1f1a0a7c1fd0be1)) (q (w 0xc7c38a41578802 0x5ce208856882cb 0x16ca0c3c3ad0711 0xd7400a418988ba) (w 0xfdc375401586c2 0xb641fe813a839f 0x4e400686fa8277 0x108409d41e5827a))))) (q (q (q (q (w 0xae415e86f88277 0x7a4261420f8222 0x8d62088534843b 0x138a14dc2ad04d9) (w 0xe141e8813d026e 0xb2e22f85908573 0xb2a16bc3ad0c85 0x34003801103ba)) (q (w 0xc1e20886a88597 0x1c00882cb0a51 0x117411a42cb801a 0x4dc0b682b8846b) (w 0x78c2864137827a 0x1da209ec45f0a62 0x46406e84790c2a 0x146427a809b0182))) (q (q (w 0x14e429a813b0cea 0xfdc10e845708ba 0x8d4289845f0a62 0x4f40068011000e) (w 0xfdc09b413b8596 0x1c6c28941378772 0x3400380110822 0x4de09b83b907ea)) (q (w 0xdc209ec3550659 0x105c294416d8e72 0x1c008855103ba 0x774294421d801a) (w 0x99c39242358832 0xeb4332871503ca 0x4e40068137043a 0x164209bc13b0a42)))) (q (q (q (w 0x1c0068137060e 0x103429441398022 0x4ec29086a90926 0x4e428981370b22) (w 0x1edc0068011000e 0x4400381370b22 0xc7c1854007801a 0x462298590801b)) (q (w 0xe7c1cd819307b9 0x4e602586ba826f 0xd5c18781e901ad 0x90411f800d063e) (w 0xa5436e81dd000e 0x4ee00382990522 0x420c9c31505e5 0xd5435540118276))) (q (q (w 0xa4414a80110956 0xc3a09dc0070532 0xf6c06b86bd083a 0x86c223844506ca) (w 0x79c0ee818f02e2 0x8fc12183f303c6 0x12ac00382950482 0x12920f2c0d90022)) (q (w 0x794210821b88ba 0x86a0f2c0110956 0x320f2c1e507ea 0x7a4266400d86aa) (w 0x8fc006846703ca 0xa4414c82950482 0x79600884ab000e 0x4ee0f2813b0b21))))))))) (q (q (q (q (q (q (q (q (w 0xc8433a85c701ad 0x117c22c8467094a 0x164409d830b0626 0xa6400884ab03ca) (w 0x9041488295047e 0x8d42be4011800e 0x1ae420884a508b2 0xa4414c82950022)) (q (w 0x1d041754011800e 0x37c23c86150c02 0x19da06bc09b0096 0x4ee338838b02fa) (w 0x8dc0bcc1790d21 0x86e1a7803a83cb 0x17a210ec4270f65 0x6c14242358822))) (q (q (w 0xe0c0c082a1029a 0x2400842438bde 0x17ec00982858c3e 0x13412c4291859a) (w 0xa760fe829c8533 0x17b215cc3ab0bcd 0xdfc20f42cb88ba 0xc4e32885ea860f)) (q (w 0x162c33f82d9072d 0x582196c32907f2 0xeb42eb815108d6 0x162c19683a50122) (w 0x1dd42a5804b027e 0x934265850a82c3 0x169437080250772 0x58626f81b102c2)))) (q (q (q (w 0xfe416c830705e5 0x5f40bf8712860f 0x13cc12285ad0cd6 0x13e4048809505ea) (w 0x4fc18385c30192 0xeac161804b0362 0x152c2f581610b9e 0x5f62f5877509be)) (q (w 0x132a014c0290f45 0xfe432d83b9049a 0x5f42f340298052 0x17ac0d880290b4a) (w 0x214159807a8053 0x1224070417d8252 0x173a0dac0c9036a 0x10440b085ed0c72))) (q (q (w 0x17ac01483190b86 0x17aa014c5eb03d2 0x16d4189802903ce 0xd4c1a787c68053) (w 0x16d20b0c40105b2 0x1d642e742b38766 0xe0421d844c860f 0x145c2e7831505e6)) (q (w 0x15fa189c40105b2 0x1eec0058311055a 0xdc41b780ff016a 0xc1c29c831502c2) (w 0x70c01283130836 0x3fe15980290b6a 0x3fc0ed840d0aed 0x145c01440ff8052))))) (q (q (q (q (w 0x1bd42da41618b9e 0xc540b040ff81fe 0x1af207fc5b501fe 0x99c33341618eee) (w 0x29620280a4855b 0xa42e184110899 0xb74052402981fe 0xfdc1bc8186814b)) (q (w 0x61e1bc81cc81ff 0x736337825b0011 0x1a212dc24f05e9 0x66403a40698526) (w 0xc1e21f85f28567 0x14341e480150f15 0x56183855d0116 0xac611882b106e9))) (q (q (w 0x1c12183c0030169 0x1532189c64306f6 0x54196c55f0826 0xdce1188370802b) (w 0x321bdc3550892 0x361f5871d0722 0x111a1bfc355063e 0x107c1bf82ed0562)) (q (w 0xd5418f83f70a6e 0xac618f837b0e2a 0x15521bdc62d046d 0xdfe2ad854d0832) (w 0x18fa1c0c72b06e9 0x156c00a837f0562 0xe460ce86de86ff 0xcb62ad837f0659)))) (q (q (q (w 0xaca1bfc08f01d5 0xb6418542b3857a 0x15c02742bd8632 0x15e134830e809f) (w 0xc3e16e80a30e05 0x1c642608087047d 0x2c1834087857a 0xbcc387833e857b)) (q (w 0xcfe0378080860f 0x6842c6862d0c95 0xbb621382ec8343 0x12120f6c42103d9) (w 0xb6418c86e9010e 0x6560ca8074810f 0xf7218dc31b05ed 0xa9c12a4197832e))) (q (q (w 0xb3c14c40238046 0xb3e2bd82aa8533 0x14b21e1c2650b75 0x189411e4007800e) (w 0x44256423d8712 0x100c11e814b078b 0xf2e16f8632847b 0x1afa1f1c4590a91)) (q (w 0x3a1f3c403028e 0xf1210ec3d5043a 0x134a050c0a1015a 0x116c34c40ad8822) (w 0x178c3b285e8880b 0x10041298382880f 0xaa415386d2883f 0x27c0548294854f)))))) (q (q (q (q (q (w 0x2a61d68186813f 0x1b920c3c0070bc1 0x3a408742958802 0x10961fa808c81d3) (w 0x182215c3b10f4d 0xd4430c406182ee 0x10de1fd862e82ef 0x922222c4010b39)) (q (w 0x109c0784249864e 0x86e16f821a81e3 0x1a2107c367041d 0x1c2634069800a) (w 0x68609481a086cf 0x1d2232c4010f29 0x1f6042807d0316 0x18120c1c1830705))) (q (q (w 0xa62235c379075e 0xd5401d429980ce 0x11f605186d68077 0x9b2240c2110e3d) (w 0xdbc38e830b059a 0x1232244c3eb051e 0x79c2a4434d869a 0x125638a85d48927)) (q (w 0x52252c69b0f85 0x105c24a44ab83c6 0xc7c20c85c0892b 0x17a2243c487092a) (w 0x1d5224ac4a90816 0x1af414784a98006 0x1af2256c379026e 0x12cc22644b584d6)))) (q (q (q (w 0xcb622c832c8967 0x15621f2c3e50949 0x5600a832d865a 0xfca1c3c2a1070d) (w 0x1572047c08f03ea 0x84a045c08b065a 0x156a0fac1750c56 0x84e2ab80150dfe)) (q (w 0x1dba176c29705d9 0x84c04583550a1a 0xcb42ae855f0842 0x84e1d7801c8117) (w 0x156c2ac84530115 0x7c28f4015802a 0x117c2db84590b82 0x7fc00a408b8b7a))) (q (q (w 0x77e0ef801483ff 0x1ae2105c20b0029 0x19f2196c35106b2 0x69411b44a5862a) (w 0x109c2234207840e 0x18b40d086f28973 0x69410c80e88983 0x10442cc40e98b1a)) (q (w 0x7560ea8014834b 0x5210cc4950b81 0x77432244c783c6 0x13361ae82ec8997) (w 0x73c19184cb0b79 0x2bc05183c48997 0x132e265859e89a7 0x73a26bc11701b5))))) (q (q (q (q (w 0xd543b741cf8646 0x178a271c421000e 0x178a27ac4cb081a 0x5227cc4cb08b6) (w 0x1a5422641e183c2 0x84424187588a1b 0x13e627c85c88a27 0x145e00386590905)) (q (w 0xf5c28cc4090ba1 0x15c411081f90a2e 0x178c27a84550bce 0x7e62e484f90996) (w 0x18e02a80630981 0x84a260c40b0bc5 0xc74166851904c2 0x734336844c8427))) (q (q (w 0x146227cc01f000e 0x178c10984f905ca 0x35406683c48427 0x7c170850c819b) (w 0x12cc1e240d5863a 0x16f410980cd01aa 0x178c2b8801f0982 0x132c2cf84f503f2)) (q (w 0x7e620885b681ab 0x6040e180250a29 0x84e17886d301fe 0x1af415b827b04d5) (w 0x604005803d08d2 0x940a680b902d6 0x2e2178c3ad06f2 0x1bbc013827b0f0e)))) (q (q (q (w 0xfdc0f382f101fe 0x84c07283ad06f2 0xb52013c2ff03c6 0x91412a81cb0226) (w 0x1df4025818108d2 0x2240f3853b029a 0x941a080b70172 0x1594377856b0386)) (q (w 0x9c2b48323063e 0x39426482130ace 0xeb41bc83f70122 0x9a40b08056804b) (w 0x1c5418c8172804f 0x2260c783ca80af 0x195424c869f02e2 0x1d4400280030d7a))) (q (q (w 0x1bb205bc17306f2 0xa3c1e483dd02d6 0x1c3205bc379016e 0x2dc28880e587ee) (w 0xda41fb81e703c6 0xc941d68379037a 0x15e38a805702e6 0x5ca05bc32302e5)) (q (w 0x2dc02b856b063e 0x52c37640578e2a 0x17bc1e88255070a 0x5ac0ac826b051e) (w 0xde401e839d0736 0x91409f861c816f 0x5661fb8469070a 0x80419e83d7035d))))))) (q (q (q (q (q (q (w 0x40c084808f0c5a 0x4d414e84e5025a 0x78c00a873b02b2 0xcd42b3851106f2) (w 0xca4199831f016e 0x941fb83ad0ad6 0x79c02b85750e2a 0x15c3ad8574804b)) (q (w 0x1bb2012c1dd004a 0xc7c036405787a2 0x56624385cc811f 0x420b0c3510971) (w 0xdda008c7a501ce 0x115c16540e785a2 0x6960d285a282e7 0x4fc0d7c24501fd))) (q (q (w 0x70e1cb8024837b 0x38a0e5c4a90de1 0x9d424b847f0e26 0x1d5400186bd04ae) (w 0x1bbc1228023054a 0x4fc27980ff070a 0x10f4326814f03f6 0xb9c0e3809b0096)) (q (w 0x10b4012815f0b4a 0x84e1d6837907ee 0x70c26f83250e29 0x95415c821284ab) (w 0xb141ef42138b4a 0x6c03f8693097a 0xa9415080ff029a 0x15c37682a7078e)))) (q (q (q (w 0xeac0b5818d0332 0x123c2f384ad0932 0x2a41e982130916 0x10b41fb8379075a) (w 0x16941738025038e 0x22202bc15f0362 0x1d441a5807f800a 0x5c41ec86ed0792)) (q (w 0x1e4a044c37902d6 0x12641ee86bd051e 0x2a4044821386f2 0xb9c01281c7075a) (w 0x15c2f683f50386 0x152a02bc1b102be 0x73c263805703ce 0x1ea42da40578386))) (q (q (w 0x10440b9408980ae 0x2262f380890b9e 0x170c02b82d70b69 0xc6417940578112) (w 0xa22044c3f905b2 0x2a614383a10f56 0x16220e1c45100ad 0xfd41ae83cb03e6)) (q (w 0x5d40b4839c83e7 0x106c262416982aa 0xc9418f84d484ab 0xf5c1bf427b8e2a) (w 0x40c08484910c5a 0xa4c15384bf025a 0xc05c8755053a 0x78c37880150016))))) (q (q (q (q (w 0xfdc1bc83ad016e 0x940e383350666 0x1c12a82e7085a 0x40e3cb827b0e2a) (w 0x1e5c0f4858b09a1 0x2b2081c103075a 0x5640f484d502ca 0xf7401e40ad8206)) (q (w 0x78e1ea87008207 0x137212ac45d0995 0xf64109427b88ba 0xeb401281c70f3a) (w 0x15c31480ac8427 0xa24386827a8513 0x7a41fb84d90986 0x5ec3c740ad815a))) (q (q (w 0x9ee1ca80fe82f7 0x20200ec79b0039 0xa262c183dd0332 0xb3416385fb0f3d) (w 0x9943418286854b 0x2600487b4850f 0xbe01780390151 0x4e009800f0509)) (q (w 0x2da054c12b01cd 0x9ea073c3790396 0x220e5c3ad06f2 0xc8c2de4009801e) (w 0xc8c2d1400f8b3e 0x1c07242198432 0xccc2db40e580ae 0x696208842d034a)))) (q (q (q (w 0xc8c2cd876b01c9 0x1fc3a8427b863e 0x39422b800e80ff 0x3e13d81a50822) (w 0xbf40f683c90659 0x92072c51d07ea 0xcdc07280570826 0x364208800f04e2)) (q (w 0x1e340ae40e5815a 0xadc1ec866502ce 0x131c0d88025038e 0xc21584b4834b) (w 0x7bc10e41ed86f2 0xf7417e87110792 0xde43a383f502ea 0x108c14a421d875a))) (q (q (w 0xc3420f427b85b6 0x8740b8818f04f6 0x5340b3874d0016 0x71c3a381a503da) (w 0x6c4208851d004a 0x9c41d68379098e 0xca42db86db001e 0x15a0b3c41101ca)) (q (w 0x943ce81a58826 0x63c101843883db 0x940e384b50016 0x9c426381b107ea) (w 0xf720c7c3ad06f2 0x7be0b881ef0e22 0x7bc0aa875302d1 0x1ae4211827b031e)))))) (q (q (q (q (q (w 0x59c0e584af03da 0x39419485b70db6 0xfd428e8379075a 0x39600782710822) (w 0x4a0aac7790025 0xbf4081407f80fe 0x1fc1e486ed02d6 0x6c401281c703ce)) (q (w 0x3c13883f5098e 0xeb41bc80e50632 0xf740f9801280ff 0x71c376803d0792) (w 0xfd426381b1004a 0x5c40b783ad06f2 0xf6072807f03ce 0x19541cd81e70425))) (q (q (w 0xde405680d9063e 0xc640078271075a 0x39401e84c70362 0x49c37e400f8e2a) (w 0xccc12a85b6807b 0x3c38a82190646 0x79c29f407f84e2 0x40e20c802481cb)) (q (w 0x11c265407f80fe 0x11cc219845d00c2 0x2fc062801708c2 0x12c407180dd01fa) (w 0x1234237847508da 0x8e40a781fd068a 0x131c04a8025038e 0x15a00bc0ad023a)))) (q (q (q (w 0xa341a48181076a 0x14141bc86d301fe 0x91c2a4803106d6 0x10c13980c1048a) (w 0x38c06e82e90096 0x8e423a849d0946 0x14d40568025038e 0x3c2ee807f0b46)) (q (w 0x2b402584928063 0x10e007807f0b46 0x4fc02181af0b01 0xd0c018848d0c9a) (w 0x3c08e80170b66 0xc626380ad012a 0x169c27e831f0df9 0x304089829d0b52))) (q (q (w 0x11d404a80df01c6 0xc40ac814f091a 0x2b401284c7001e 0x11e14e84c68087) (w 0x11c2cb804b01c9 0xc40ac807f0086 0x16da018c0ad001e 0xc438a83290632)) (q (w 0x3c00b85c08087 0x5e01882d70086 0xc616c83190dd1 0xc140cb80eb0219) (w 0x12b432a83030612 0x5ec11b404386f2 0xd9411382290c5a 0x79c021804787ae))))) (q (q (q (q (w 0x36401281c70246 0x1fc26381b1015a 0xde41fb800f0a6a 0x6f40634043875a) (w 0x18540e085490c9a 0x37423c847b03ce 0x10c28280c10232 0x168c1b480250586)) (q (w 0x3c2d9809b00fe 0xb5c38a84c7015a 0x13c400785e50db6 0x4643184043801e) (w 0x1861a0809b00af 0xfdc26381b1008d 0x11e09183ad06f2 0xb5c021845d0b5d))) (q (q (w 0x11c0308500817f 0x11740e1800709da 0x131c012815f017e 0x18636d80ad0086) (w 0x18402181e70d8d 0x5942cd4043802e 0x6f413a406180fe 0x11ec30a81c10c9a)) (q (w 0x2fe05684c708f2 0xeb41bc80470d89 0x4e406084ff034a 0x1484012848d08ea) (w 0x1840f384eb0a82 0x402023c4c7015a 0x1ef405f40c58246 0x31427f80c10272)))) (q (q (q (w 0x1af412b826708ce 0x72c01187550006 0x4fc0fd86ef01fe 0x12c023864d087a) (w 0x940e384eb0a82 0x184173807f001e 0xde41fb84c7015a 0x8e0b281e7075a)) (q (w 0x79c013847d0ac5 0x13ac18c82d90062 0xde41d681650b52 0x8c01281c707ee) (w 0x422011c0170086 0x1bc417880030efa 0x39c05b81cb054e 0x2b406c8025038e))) (q (q (w 0x1fc00784c70362 0x5c01184e9025a 0xeb41bc83f70f52 0x170200bc1e70e2a) (w 0x5c2db800f0c7a 0x1dec0a7400f8046 0xd440094017812a 0x8e0548371055e)) (q (w 0x1eba007c103001d 0x342244025822a 0x361aa831f088e 0xf843e1874307c9) (w 0xc1c17b402786aa 0x52018c42307fa 0x9c30940438412 0x14ea013c00f063e)))))))) (q (q (q (q (q (q (q (w 0x3c2a181dd082e 0x9c1b9800c808f 0x11c366400d86aa 0x151c00f83e2804f) (w 0x9e0138541008e 0x14ec023840d0a8d 0xf8439e4027804e 0x9e0138544808f)) (q (w 0x186197824d08c9 0x5203fc0b10029 0xf8434e40ad83ae 0x2de0e280148163) (w 0x2e205ac1b10169 0x100c00a40b98362 0x3160df8014817f 0x52063c1430029))) (q (q (w 0x52c00a40e5828e 0x3ae0d881ea81cf 0x5207ec1b10299 0x2ac00a40ff87fe) (w 0x3de07b80148157 0x177a059c0b30029 0x6c43dd41018362 0x4360d882428207)) (q (w 0x520a1c1b10ef9 0x8f400a40a5814a 0x52e1f38014828f 0x520a6c1b1059d) (w 0x6c415e40a18142 0x561038014829f 0x652030c1b100c1 0x1a0413b410b8216)))) (q (q (q (w 0x105c329416382c6 0xe020b2c00f0b72 0xa420b3c3590442 0xb941764169858e) (w 0x5ee1aa837502d2 0xc7433e876306ed 0x9940a3418f806e 0x2941bc83af0502)) (q (w 0x51c1f782f8832b 0xa0414580330166 0x1cc22540a5814a 0x9741ea83b700e2) (w 0xc2c1f783eb0622 0x24406f407184c2 0x51e208849480e7 0x1a92082c1050bd5))) (q (q (w 0x5be0b784bb0b2a 0xbaa0cbc20d0211 0x16fa0d2c48d093a 0x61401541af82ca) (w 0x1a1a0c2c1490716 0xf441c58029089a 0x10041f7818505ce 0xa4090808c8053)) (q (w 0xb643a2827101aa 0x97c04f823f07d6 0xee41d7828f0506 0x1424027832f0516) (w 0x1732014c007049a 0xcbc22d84590e6a 0x172a04fc27101aa 0x17a4197845d0e5e))))) (q (q (q (q (w 0x5341e480d5013e 0xee401480090156 0x100413880590516 0xb6c1f7832f049a) (w 0xa62848007009e 0xa9403083b9080d 0x1c28482db0052 0x50415083d0809f)) (q (w 0x93420087310c06 0x17aa02cc02907de 0x13a030c44f0886 0xa94202404f80b2) (w 0xa428482db000e 0x10440d74029809e 0xb6402cc121009f 0xa622280ab0052))) (q (q (w 0x2204fc45d0bd1 0x1eba004c2dd05b6 0x44c1bb40ab8192 0x172c3dc8169064e) (w 0x2431b875881ab 0x12ec08982990026 0x13bc08c8503023e 0xa426d80d5023a)) (q (w 0xf140318010830b 0x3a41af876c8023 0xa640c282c90106 0x178c003801100de) (w 0x140c08f84bb0226 0x35408e84ef0232 0x13bc187802909b6 0xa426d80d5023a)))) (q (q (q (w 0x18e22e82348023 0x18c2e58327055d 0x1be1d985bf0bc6 0x10a041c0630b7d) (w 0x164408480510286 0x17dc1c1801b0552 0x1c0c304827f0012 0xc3c126840105ea)) (q (w 0x4342fb401b80de 0x3561268401086e 0x17a422e83770b95 0x9f413f814d0792) (w 0xcc126840101aa 0x2bc2f1859100a2 0xce00d807f061e 0x1eb413f81010bdd))) (q (q (w 0x93420080330026 0x2bc2c8805100fe 0x6e037830f0036 0xfbc28580630b95) (w 0x178c1d985bf0036 0x172c1d980828037 0x6e2f1801b025a 0x16fa019c0630bc5)) (q (w 0x36a028c0330766 0x1be06481510d66 0x1bc041c1d50ae5 0x174c1d284bb033a) (w 0xf140ca80a5009a 0x24400c80b50176 0x136c2f1824d000e 0x6c01f80110052)))))) (q (q (q (q (q (w 0x16fc3dc8169064e 0xbd402885cb0766 0x1442e58327049a 0x1b2c1f480608023) (w 0xef42c382810bde 0x5a42f1807700b6 0x2c00283b30f72 0x17a420080290492)) (q (w 0x93400882dd0ac2 0xe3c02885cb064e 0x663ae83748017 0x2c25d81310d0a) (w 0x9243dc81690bc6 0xb742b085e90802 0x172c193824d0022 0xf042e9400b80a2))) (q (q (w 0xb7412485610016 0x1442e583270022 0x12da005c24d0802 0xc9c3dc8169032a) (w 0xecc2df80510b96 0x53a008c24d000e 0x6e147826f0e4e 0x6c00482b506dd)) (q (w 0x44014850b0dc2 0xa2c1d782830766 0x172c3dc8169064e 0x17a43af824d0016) (w 0x2e0b4836e8013 0xc7c334821b04d9 0xdbc24480788037 0x6a014c3eb0616)))) (q (q (q (w 0x2a00dc00f052e 0x13618e835502ee 0x13420681cf0bd5 0x10943b9808c809b) (w 0x272026c04d0242 0x3d2028c31d00da 0x143c0284005800a 0x16e026843f0792)) (q (w 0xde02d81f1006d 0xdc02881f10cf5 0x13421f831d00b6 0x592026c121006f) (w 0x13402740518822 0x104c2eb4037806e 0x13600785250576 0xaec027c4130bd5))) (q (q (w 0x103420b804d0a62 0x15f400786a6809b 0x108c3b7804e80b7 0x87c009834f0036) (w 0x6e003804d006e 0x3ea030c4e3009d 0x50c001800504da 0xf241bb829f0cae)) (q (w 0x23c0f380130e3e 0x71c030800f063e 0x1600d804d006e 0x13a00dc31f0079) (w 0x1034002801b0cea 0x12402c400580b2 0x77c0134005800a 0xde1e480128037))))) (q (q (q (q (w 0x13a01ec40d035d 0x103400284c701fe 0x1361a184be800b 0x13b2027c4710acd) (w 0xe6202cc5af0686 0x31c013406184c2 0x1be0f3802680db 0x119a03cc3bb004d)) (q (w 0x732046c3fb0ef2 0x98c16c854f0062 0xd741b080128063 0x2960938722813b) (w 0x42a01ec4190079 0x117c0314035806a 0x1c61b0807080c7 0x4ca05ac31d02f5))) (q (q (w 0x4ac01140bb8642 0x31e06b81468047 0x9a06ac1a3004d 0x69c01340d7833e) (w 0x3a61d8802681b7 0x9a07ac3b7004d 0x14c01340fb83b2 0x3fe0a0802680a7)) (q (w 0x572013c145004d 0x57c07e410182be 0x1760af805c81fb 0xefa085c15f0351) (w 0x57c075410d82be 0x2fc036838881d7 0xe0c0c080fc80db 0x30c012412b8712)))) (q (q (q (w 0x4ce200838a804b 0x7ec237843d0415 0x50e21187068283 0x2120a2c2d90325) (w 0x44c01f87b101b6 0x123423a80dd01be 0x15ca064c0c90372 0x10542df40db81f6)) (q (w 0x93c20081450ba6 0x2942f540dd8652 0x1a120a3c44f0a06 0x94281414d814a) (w 0x5760d0833e804b 0xd241ad87890601 0x5de03f810882bf 0x1a840cc81910745))) (q (q (w 0x7fc11980850102 0x214016808082f7 0x5140ea8526805b 0x206194824f0802) (w 0x5d20c0c1c701d5 0x10a41eb862d03ca 0x8841bc85d90892 0x5e40c681f4830b)) (q (w 0x7ec0ad82370746 0x2bc05187af078a 0x8841bc809105de 0xaa4099415b8802) (w 0x4ec0d680fd0922 0x95c0ad804700d2 0x4b40c2835b02be 0x14c4149801709de))))))) (q (q (q (q (q (q (w 0x6042b9804b06f2 0x20426d84110bd2 0x37419583270b42 0x10040a285bf0c1a) (w 0x1e6200bc329049e 0x14cc38586210726 0x2f40618503014a 0x15cc3068221002e)) (q (w 0x5142df80810302 0xcac26d824f0802 0x5e19480dd06f2 0x5740fd87b10369) (w 0x90409684910212 0x25417d84ef05ba 0x3ec2b980c90122 0xf2409a813f004e))) (q (q (w 0x107c310806d0712 0xc9c147801701d2 0x10040a285bf0a62 0xca419584db049e) (w 0x5e06e83790526 0x41a013c52301b5 0xb42ca81f70402 0x45427780a3078a)) (q (w 0x136c177814d0a06 0x1dc08983290656 0x124408a84ee805b 0xfc412080cf0a06) (w 0x14c402382fb035a 0x45c0a3406d8226 0x1b401680778976 0x14c415583cd0e92)))) (q (q (q (w 0x5c14985e306f2 0xcac26d84110bd2 0x93c20081450b7e 0x3f2016c0dd0652) (w 0xb4154838b02fe 0xca406e802706f2 0xb61278401028a 0x8615480210715)) (q (w 0x46c01580af09dd 0xae26d84bb00ba 0x804052828901f1 0xa3c05787a500d2) (w 0xde401082ab079a 0x51a02ec24f0802 0xdf409b406d822a 0x174034802b014a))) (q (q (w 0xaac03684ef015e 0xb4001826b0042 0x44c2f18379051e 0x17a41938017004e) (w 0x16fc19584db0822 0xca41278401028a 0x614342402181ba 0x1d3c25d811b09de)) (q (w 0x178c298802106da 0x17a400b81130526 0x16fc19584db0822 0x3741278401028a) (w 0x5142df87850652 0x86194824f0802 0x1fc013c06d09dd 0x46c25d402b89b6))))) (q (q (q (q (w 0x2dc021817b09de 0x136c29882fb07e2 0x964281402d8226 0x44c08d81150976) (w 0x13bc021810880bb 0xdf41e2868300ba 0xbec01682dd01ce 0xf2409a85e90056)) (q (w 0x5c08985e3051e 0xde4193832b09b6 0x51419480dd0042 0x1da015c24f0802) (w 0x136c00b85e300ce 0xac15583290656 0x5c2f18027049e 0x9e194832b09b6))) (q (q (w 0xae19480050ae5 0x46c277804302ed 0x9c3a782a30976 0x840ea802b0bd2) (w 0xa4c26d80170226 0x1b5200bc3290656 0x1b9c08140218da2 0x8616c8020804f)) (q (w 0x1e02015c0d702e9 0x173422985cf0a42 0xaea016c5c908b2 0x173422985cf0a42) (w 0x133404685c908b2 0x173c0fc8421005a 0x172422c84530b9a 0x1e2c1ae8154805b)))) (q (q (q (w 0x484210800707f6 0x117c22a85e708b6 0x116c00382bb005a 0xb422f84550bce) (w 0xd7401b84a0805b 0x22a01bc2bb0f16 0x176016841109c6 0xb4002801f03a1)) (q (w 0xec11d405d80ba 0x10242ea406986aa 0x116428c406d80ba 0x102c045406d80da) (w 0x1fe20b857480ef 0x20602e840d0ae9 0x20422c840d0ae1 0x5d407f864e8103))) (q (q (w 0xf84214801307ae 0x1c22384b90892 0x944058408b86f2 0x7d4046c3cd0292) (w 0xfac00980cd07ae 0x78c22483e107d2 0x8842ec80f1042e 0x1dc1aa806d0102)) (q (w 0x1742268007005a 0x1761188448805b 0x1b60f181610025 0x14aa03bc12d06f5) (w 0x4a01cc3a30072 0x85a040c0f102ce 0x28e1b2822b01a6 0x8dc21480d50055)))))) (q (q (q (q (q (w 0xd243c5402b888e 0x133439b8012815f 0x2c600384210576 0xaca005c4cd0015) (w 0x186c1ce839f04d2 0xb8401782408193 0x984030868f003a 0x1e0200ec31d05ca)) (q (w 0x3bc05c402f800e 0x4c0848053084e 0x14e168806500f6 0xf1200ec0f50039) (w 0x4c0a9833b04d2 0x402030c013084e 0xebc1bc828707ae 0x1ee125833108d6))) (q (q (w 0x20609680a90101 0x153c04e80310615 0xc618b800705b2 0xda054c0c103a5) (w 0x1d2c2da40b9800e 0x13602684d0819b 0x1e2c21087370139 0x16d206bc00701a7)) (q (w 0x82069c00701a6 0x86081814f0766 0x29e05384010635 0xc6424286e90041) (w 0xbda010c00f05b2 0xc5409e8401004e 0x9e1a385b105b2 0x37604483130041)))) (q (q (q (w 0x115c077c40f0ba1 0x3c07740f5801e 0x44418482be81df 0x62c0c6805f06c6) (w 0xf2411b85850026 0x814091843b0446 0x17e00382110286 0x3c07cc40f0b89)) (q (w 0xd042d540fd81ea 0x8402c41018baa 0x1661fa85e70db2 0x161409282150391) (w 0x84425e81290b1a 0x47c0794103800e 0x175a079c04b0206 0x5c42bb80f302a2))) (q (q (w 0x169410281dd02d6 0x3c0e780d7019a 0x34c04d800707ea 0x166037805901ba) (w 0x137c36c80210099 0x1d82026c3f500b2 0x224043824f013a 0x105c0804059800e)) (q (w 0x3c02c81dd009e 0x15aa026c0fd009a 0x3c2e281dd082e 0x1d5c026c04d009f) (w 0xde01b85ea80b3 0x21e003804d00b2 0x13bc02c85790bd5 0x172c04385b10686))))) (q (q (q (q (w 0x1360268407009a 0x166002801f0ae5 0x21e2f1804d0d0e 0x17aa044c0590cc5) (w 0x9c2774087810e 0x9e02680590bd2 0xe1a04ec4170ba5 0x32402982d3053e)) (q (w 0x89c06a820d01fe 0x3a4097808b0bc2 0x2d41aa809d06f2 0x1c07d8573025a) (w 0x4b438b8371062a 0x1340438355004e 0xf3c0e0816280a7 0xfa431082d28117))) (q (q (w 0x8842ec872b07c2 0x133404e874f0ae6 0x32605a8355021a 0x3aa051c0a301d5) (w 0x1c5c25d874f01e2 0x1dc404540cd86aa 0x38c217847b091e 0x140c066819d022e)) (q (w 0x26c06483790146 0xc5402583ab0b62 0x2d41b882c10b42 0xd54013812d0e2e) (w 0x136c2f18053010e 0x9e02680590bd2 0x5a4014405380de 0x6ea014c36f02da)))) (q (w 0x7ec1f4838b027e 0xddc38f8435053e 0x159410f804b0792 0xd4c009801f000a) (w 0x3c18f83f50052 0x87811e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,402911604467305548626650698080924291088388),(2,16980385847),(3,163),(4,1135043459835043960),(5,77077507516138492727582921),(6,9408960997608641978568),(7,2040039),(8,1117009819066105908),(9,14631420108),(10,855779047694802996),(11,1013429227465842808),(12,631424381738367772259096199288),(13,426024),(14,77077544409622790848921640),(15,16980385975),(16,9187446939735699947573),(17,1148541614534402193),(18,5030428807029013037458603792080916),(19,9150553418050759794741),(20,626471412839914617361588224215),(21,77077212210588631094788136),(22,121),(23,17114833127),(24,1148557007630541001),(25,136347495702615),(26,113262516691087),(27,76473708644076883983450232),(28,5172603778213680823611680370507911),(29,9408852906269715611783),(30,1753143),(32,3468379739159299039239),(33,12684861492),(35,138003005079700),(36,139103322169497),(38,8265109702512701317173),(39,16711942240),(40,16980582614),(41,7932784564815406735400),(43,29319845709400527020957716),(44,139104865755256),(45,981897982155620454),(46,140203706269857),(47,626471412618517655830555517085),(48,5172586444332641820210850738389124),(49,136347025940567),(52,631418941572179510276503748808),(54,1148544913673650366),(55,2039848),(56,9408879927867479810249),(57,1261089810957910024),(59,8301890613867200135325),(60,16712015912),(61,631419243471588511509235810345),(62,515045321926098099812703469702),(63,138550679928935),(64,9408852906267567693969),(65,136347495350324),(67,42041886243827278566680213975889813524),(68,136354542379128),(70,138002468020357),(71,1139547610023682263),(75,9150287705672744869909),(78,136354877866039),(79,1135043453593198689),(80,86321663098932),(81,77078171553854511085166633),(82,140202833739935),(83,64383048234139223755243544),(84,10330424396301230874632),(85,26296350433634148407255060),(86,16711606324),(87,140204712411231),(88,140204712968407),(89,7859209280796557885492),(90,1148541614467653792),(91,9002857882567748780084),(92,140204712845525),(93,140202833797273),(95,2007092),(98,12013707316),(99,26297272851902627781484566),(103,8523251546600273862791),(104,8523395679382683246727),(106,11879686184),(107,17114833111),(109,136347495350312),(114,11611185204),(115,11074052148),(117,1116992773346992169),(119,16711147632),(120,140202833830071),(122,16711147617),(123,981888633018662964),(124,126458870620256),(125,1499176),(130,1144050652847808599),(133,797232803100098601),(134,1117020816129196073),(149,73753035303663857673084969),(156,84627943648308485461057558),(158,1148541614467752086),(160,1950197739556610073),(165,1017926228882333748),(171,981903480318476494),(172,138555176222816),(178,16711860310),(180,123709689569481),(183,614070551430912195864778702864),(185,139654889087073),(186,102266259734690),(188,1099002567047127213),(190,7637744766371566289032),(193,73753035303663861566382240),(195,17114325164),(196,1135023661914005588),(199,9150598488687086141560),(203,779210707002622092),(210,169880721203220),(213,1126003273486491802),(224,3481929),(231,16711868617),(234,1499188),(240,1253428),(241,1148544913673674942),(261,16980090932),(263,77076954032733892203765910),(267,9408839394919399743638),(269,1013430327178879111),(278,9408839372927153725590),(282,136347764326487),(297,119861063303365),(301,118761551667348),(316,99135754491495030840434713),(333,1035942826683719814),(334,68725181423645),(342,8523409190731657134287),(344,140204444491991),(369,1148541610709139598),(422,11400231966485950660616),(435,9408839371277886283926),(454,131401304367238),(456,89464680084040121072164881),(468,126457259827241),(473,14430150857),(481,8560329705973458854023),(493,131407076245678),(520,2072663),(561,2433305),(571,140203706269907),(575,3547417),(576,9335065929974205907101),(577,17114833084),(579,138555177050236),(589,12581147876616525348872),(594,1013430327111753888),(597,16711122996),(611,2039860),(614,140203169374423),(617,117108525670534),(619,84625951183758698876117000),(624,711654505246302225),(627,954848886466486293),(649,139104865198177),(659,16644751542),(665,140204511600799),(694,15436529751),(700,17114833053),(702,1117012568181407864),(712,1116972980930379896),(748,140204511576247),(752,140200551743650),(762,140204713083068),(764,139104932921560),(766,140202833805471),(767,140204511518879),(768,3416405),(775,154487558414356),(779,154485410668564),(789,1148555905367113890),(790,103915527094429),(792,27808430045344575414018068),(794,138548666441752),(797,16712007896),(804,10330568523584068886553),(814,138550679928919),(815,1531292598487195668),(816,136347965694072),(820,1013430327178879174),(825,1121524412534292534),(826,140204712845471),(828,1148545463831945391),(834,1144050653183541361),(838,1067476821242126496),(849,9150553421901131186296),(854,10330316306611035054088),(858,257506036793989630105254789128),(859,1148538315999994054),(864,7564011834922329342097),(865,16040902799),(887,73753035303672658330419349),(901,1148548761964232863),(904,140204713124028),(907,123709957996701),(916,140204712829085),(935,9150598490336890331256),(939,136354475270264),(940,17047683169),(947,9150233644879191466009),(961,139654621560952),(983,2213847997219260776468),(984,9150485859658302169097),(992,1013431976379195590),(994,123709958062237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2611504,get4 s2611504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2611504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x45404382710ce5 0x132401084e709ca 0xa41ab84f70bf2 0x3c18f83f5011e) (w 0x120200fc01f000a 0xd4c009801f025a 0x3c1fa808f0052 0x105c2b84013863e)) (q (w 0x8622785d1003f 0xa62eb84170aed 0x121c010c1dd0042 0x9c158800f0026) (w 0xda013c04d00a6 0x17a401bc5b108ae 0x17a2026c0070bc6 0x1341a184ef0a26))) (q (q (w 0xb64053404d8b96 0xd041a285b109de 0x36417f85cb009a 0x2ec342404d804e) (w 0x178c024c0490bd2 0x7a4013804d00a7 0xdc2f14027804e 0x18c42814037800e)) (q (w 0xdc22b85eb0cea 0x25408e85e3004e 0x13bc2e584db01b6 0xde2f185cb013e) (w 0x1362e587290eb1 0x17ac33a80570a05 0x26c2e580270eae 0x136c01b804d0b62)))) (q (q (q (w 0x172c2f1809f01b6 0x129c057836a806f 0x12c16180e308fe 0x140c08c80270b42) (w 0xbaa026c0070cea 0x9c2418141093e 0x13401885b1012a 0x178c22e85e9012a)) (q (w 0x13ba018c5cb0eb2 0x11742f480310af2 0x172c26d85e30eb2 0x1d3c1bb4031806e) (w 0xde0988315094a 0x7f404a834d036d 0x17f427080bd009b 0x17ac25d87b1027a))) (q (q (w 0x136c18a844f006e 0x178c01880590bd2 0xa742d8405789de 0x1642f484ef00ae) (w 0x1ec435640578062 0xc03040878976 0xb4401a8075099a 0x2140b7817d0e9e)) (q (w 0xc543e24003807e 0xfe04d860e806b 0x26c01381a5036d 0xa030c4db0b62) (w 0x21c06f811700ca 0x35428180c10c62 0xac2f08225044e 0x26c01f806103f6))))) (q (q (q (q (w 0x3ec2b980350b62 0x4b422785eb06aa 0x17a426d802700ae 0x1c2f1803100b2) (w 0x13bc270804c8007 0x28c09e87c5017a 0xdc2f584bb06aa 0x1642f48315089e)) (q (w 0x168402585e30062 0x183c09c402b89b6 0x3ac1108217017a 0x26c22785eb06aa) (w 0x1684001802b0b62 0x1642f484db004e 0x2a001c5e30062 0x113c2f58355003a))) (q (q (w 0xc742f180590bd2 0x2e00380310006 0x18aa00ec00702e9 0x1c316402b800e) (w 0xde00380b2806b 0x135a003c00700ed 0x304026403f808a 0x2f430b803e809b)) (q (w 0x1342b98221042e 0x13bc25d81fd008a 0x140c089812d0262 0x17ac1aa80a3016a) (w 0x16c404d800b089e 0x136c2f180030766 0xe01880590bd2 0x17a2005c12d031d)))) (q (q (q (w 0x178c2e5845d0162 0xbc00180530f06 0x178c2e58783013e 0xe2f180030092) (w 0xc7c02f402f80de 0x126c174403187ea 0xc7c07a80f8808b 0xc40b94049801e)) (q (w 0x46408e850709e6 0x26c025860f01c6 0x173c2f385a50b6a 0x9c017804909be) (w 0xc6001831f0632 0x3043d781fb0e21 0xc640c485ae8093 0x174422e85d4809b))) (q (q (w 0x12c30780e280a7 0xfa420e818280af 0x17fc1b2822706ce 0x83c1ed405f87ee) (w 0xd94113822d0892 0x17c05e813880c3 0x91420b84f70c1e 0x44c02582c3008a)) (q (w 0x3c02980570232 0x7c0ee804d0136 0x18d40ee800f00a6 0x11606b800f0752) (w 0x13ec2b281190091 0x12604d867503ba 0x167c024845d0b45 0xc6402284cf0b2e)))))) (q (q (q (q (q (w 0xc7c018802f009e 0x18ea013c003004e 0xbe013800300f2 0x3c22b81dd0051) (w 0x35c2f3402981ae 0x1fa014c02901de 0x3c22e85d503ba 0x77400f40298052)) (q (w 0xc014800f0ba2 0x171420785ce803f 0x4c0014029801e 0xc00f802f0052) (w 0x4c01081588027 0x4e001800f003e 0x34001801f009d 0x3600180270026))) (q (q (w 0x73c00681e90005 0x4142df40038006 0x2242e5400d8006 0x15f2006c5eb001a) (w 0x16fa009c157002e 0x86001801f846a 0x9e22483d70069 0x11a014c3eb0025)) (q (w 0xfb414f80cf09a6 0x8840368533014a 0xc60018526805f 0x3c41a480290bb1) (w 0x172c2e9822103c6 0x178c00185bf00c6 0x9400b85fc8053 0x9600185bf012a)))) (q (q (q (w 0x45c25d80170101 0xc2df80c30f5e 0x11e00b825a808b 0x10407084630001) (w 0x24402340018096 0x13bc0178503008a 0x8840368025804a 0x342e984db0062)) (q (w 0x16fc03185cb0862 0x36a020c5e30006 0x12ec08b80c70156 0x13bc28180230186) (w 0xce404d83470bfa 0x10c42e580410b62 0x16842f185bf00c6 0x3401084db0006))) (q (q (w 0x1b043b380008047 0x24404c80930366 0x3401285d28003 0x1a341c5402589b6) (w 0xde4200801704a6 0x168402586b5027e 0x140c0cd80c30002 0x13bc096802f046e)) (q (w 0xa401281fb03fa 0x16842c780fb0756 0x78c07881c709b6 0x342e9822100da) (w 0xc2df80630b96 0x4e407d40018bc6 0x140c24f80c308fe 0xce404d85fd05d6))))) (q (q (q (q (w 0x172c01880010b62 0x178c2df802300c6 0x136c00185a1001a 0xc2df84150042) (w 0x16fc20880090003 0xcc2df40098006 0xf3415540178006 0x15403e402180d6)) (q (w 0x6ac07680670b22 0x84015801d0216 0x92c1e18007006a 0x78c1bc83af0cf2) (w 0x5a4052822100da 0x13bc09680fb01e2 0x10442f48347000f 0x172c018800d0ba6))) (q (q (w 0x242d88001002e 0x4aa00ec0030b7e 0x861f0802b011a 0x14cc2818649000d) (w 0xebc33c824b0042 0x127c23f80fb06f2 0x16c404d801d05d6 0x5c2e5806d0012)) (q (w 0x16fc2e980310442 0x400684db0006 0x600185bf082a 0xa8c084822f004d) (w 0x2003c71705a6 0x592000c03103b6 0x3c2b680010006 0x600081dd0002)))) (q (q (q (w 0x2001c2270e15 0x260f08001805a 0x401684ab0bd1 0x3402c8756801b) (w 0x2e42f5400f805a 0x131c006802d001e 0xb400f400d8002 0x2b432e400f801a)) (q (w 0x4007800d02ca 0x36006800f00a2 0x26004802d09b5 0x1174007c02d0bc5) (w 0x6e000801a802f 0x6200bc0170019 0xa6c14782b700ba 0xd5401d80690f82))) (q (q (w 0x341c786610bd6 0x172c18a82d90022 0x401685bf002e 0x86c01b8668801b) (w 0x174c156801305ee 0x5c2e58315001a 0xb405f85bf05b2 0xb404184190002)) (q (w 0x4263400d8002 0x4263800c8023 0x98435b805a801b 0x4e2e9807100f6) (w 0x1d642f4820b0be9 0x3c00080bf08ba 0x5e00084c7005a 0x75200cc02d0b61))))))) (q (q (q (q (w 0x405b401d8002 0x8600080be803f 0x392011c0010189 0x407340258002) (w 0xa600080f6804f 0x52017c0010295 0x402140158002 0x600080a08063)) (q (w 0x7a019c02d0b95 0x4400740358dde 0xb400885ca801f 0x5642f44037802e) (w 0x5c01680050077 0xde007844f006e 0x12ec1c88463007d 0x2d40058131012e))) (q (q (w 0x2e2f580c101b2 0xe9c00585fd0a05 0x168418e801302a2 0x2400c802d0bd6) (w 0x3c01b80330036 0x1a005c00d002e 0x61c1ea819700ca 0x7c1f684470886)) (q (w 0xaa003c031025a 0x61c224844707ae 0x110416f83f28027 0xbc11b805b0046) (w 0xb0413c824502f2 0x4b401083d50e2e 0x4c1bc838f0062 0x11dc01c401f86aa)))) (q (q (q (w 0x9a423d81c1003e 0x94003800100e6 0x8404e83790026 0xd5402583ab04e2) (w 0xea000c5030182 0x11e400286010cbe 0x427780970152 0x12c06c80190a06)) (q (w 0x17ac004801b0016 0x3c01b8033005a 0xb8a000c00d002e 0x54046838d0d46) (w 0x16009806d01a2 0x43c01380290069 0x18436186a30196 0x89c0068021021a))) (q (q (w 0x17fc21383ed07d2 0x89c09383eb000a 0xd5400085ff0006 0x2c138802d0bd6) (w 0x5c01b80330036 0x15ca000c011007a 0x74000802d0022 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h59 h64 h92 h96 h110 h114 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611504 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1529 96),(R u121 (R u114 Z2980 114) 121),(R (R u1 Z18 1) u5 5)⟩,⟨Z403,Z1865,Z3456,Z403⟩,⟨Z718,(R (R Z2192 u41 41) u44 44),(R Z3977 u120 120),Z718⟩,⟨(R u85 Z1109 85),(R u114 Z2586 114),Z4084,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1586 96),(R u121 Z3132 121),(R u65 Z67 65)⟩,⟨Z491,(R u101 Z1934 101),Z3716,Z491⟩,⟨Z805,Z2256,Z4000,Z805⟩,⟨(R u96 Z1216 96),(R Z2645 u123 123),Z4111,(R u96 Z1216 96)⟩⟩,⟨⟨Z150,(R u101 (R u65 Z1703 65) 101),Z3252,Z150⟩,⟨Z518,Z2011,Z3920,Z518⟩,⟨(R u114 Z922 114),Z2341,Z4025,(R u114 Z922 114)⟩,⟨(R u92 Z1325 92),(R u101 (R u85 Z2736 85) 101),Z4131,(R u92 Z1325 92)⟩⟩,⟨⟨(R Z270 u5 5),Z1799,Z3317,(R Z270 u5 5)⟩,⟨(R (R Z590 u28 28) u44 44),(R u121 Z2106 121),Z3940,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1013 u28 28),Z2425,Z4051,(R Z1013 u28 28)⟩,⟨(R u96 (R u92 Z1432 92) 96),(R u121 Z2931 121),Z4161,(R u96 (R u92 Z1432 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 Z1538 96),(R u59 (R u57 Z3001 57) 59),(R u65 Z23 65)⟩,⟨(R u65 Z437 65),Z1869,Z3564,(R u65 Z437 65)⟩,⟨(R Z723 u110 110),Z2205,Z3981,(R Z723 u110 110)⟩,⟨(R u85 Z1156 85),(R u114 Z2591 114),Z4090,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1595,(R u121 Z3144 121),(R u65 Z71 65)⟩,⟨Z500,(R u101 Z1941 101),Z3829,Z500⟩,⟨(R u96 Z817 96),Z2261,Z4008,(R u96 Z817 96)⟩,⟨(R Z1231 u120 120),Z2657,Z4115,(R Z1231 u120 120)⟩⟩,⟨⟨Z160,Z1749,(R (R Z3262 u123 123) u128 128),Z160⟩,⟨Z522,Z2044,Z3924,Z522⟩,⟨(R u114 Z928 114),Z2382,Z4032,(R u114 Z928 114)⟩,⟨(R (R Z1362 u25 25) u28 28),(R u114 Z2796 114),(R Z4137 u120 120),(R (R Z1362 u25 25) u28 28)⟩⟩,⟨⟨Z291,Z1811,Z3322,Z291⟩,⟨Z647,(R (R Z2139 u41 41) u44 44),Z3951,Z647⟩,⟨Z1038,Z2435,Z4055,Z1038⟩,⟨(R u96 (R u92 Z1439 92) 96),(R u121 Z2939 121),Z4165,(R u96 (R u92 Z1439 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1542 96),(R u59 (R u57 Z3011 57) 59),(R u65 Z31 65)⟩,⟨Z459,(R u101 Z1890 101),Z3572,Z459⟩,⟨Z775,(R Z2221 u123 123),Z3986,Z775⟩,⟨(R u85 Z1167 85),Z2626,Z4098,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 (R u92 Z1638 92) 96),(R u64 Z3174 64),(R u65 Z117 65)⟩,⟨Z504,(R u101 Z1987 101),Z3879,Z504⟩,⟨(R u96 Z823 96),Z2265,Z4012,(R u96 Z823 96)⟩,⟨Z1288,(R u114 Z2677 114),Z4121,Z1288⟩⟩,⟨⟨Z177,(R u114 Z1757 114),(R u64 Z3267 64),Z177⟩,⟨Z556,Z2052,Z3929,Z556⟩,⟨Z945,Z2411,Z4037,Z945⟩,⟨Z1384,(R Z2803 u120 120),(R Z4150 u120 120),Z1384⟩⟩,⟨⟨Z334,Z1818,Z3341,Z334⟩,⟨Z660,Z2158,Z3959,Z660⟩,⟨(R u85 Z1066 85),(R (R Z2484 u110 110) u128 128),(R Z4061 u120 120),(R u85 Z1066 85)⟩,⟨(R u85 Z1481 85),(R u121 Z2944 121),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 Z1582 96),(R u59 (R u57 Z3015 57) 59),(R u65 Z63 65)⟩,⟨Z473,(R u101 Z1898 101),Z3665,Z473⟩,⟨Z784,Z2252,Z3996,Z784⟩,⟨(R u85 Z1171 85),Z2639,Z4104,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 (R u1 Z1666 1) 37),(R (R Z3207 u110 110) u128 128),(R u65 Z128 65)⟩,⟨Z509,(R u101 Z1997 101),Z3907,Z509⟩,⟨(R u85 (R u65 Z868 65) 85),Z2273,Z4016,(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u114 Z2687 114),Z4126,(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z187,Z1774,(R u64 Z3275 64),Z187⟩,⟨Z565,(R u121 Z2093 121),(R Z3936 u120 120),Z565⟩,⟨Z981,Z2416,(R Z4046 u120 120),Z981⟩,⟨(R u96 (R u92 Z1425 92) 96),Z2851,(R Z4155 u120 120),(R u96 (R u92 Z1425 92) 96)⟩⟩,⟨⟨Z379,(R Z1844 u44 44),Z3433,Z379⟩,⟨(R Z670 u69 69),Z2167,Z3968,(R Z670 u69 69)⟩,⟨(R u85 Z1103 85),(R u121 (R u114 Z2516 114) 121),Z4079,(R u85 Z1103 85)⟩,⟨Z1496,(R u121 Z2975 121),Z1496,Z1496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1530 96),(R u121 (R u114 Z2981 114) 121),(R u65 Z19 65)⟩,⟨Z404,Z1866,Z3500,Z404⟩,⟨(R Z719 u110 110),Z2198,Z3978,(R Z719 u110 110)⟩,⟨(R u85 Z1111 85),(R u114 Z2588 114),Z4085,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1587 96),(R u121 Z3137 121),(R u65 Z68 65)⟩,⟨Z492,(R u101 Z1935 101),Z3762,Z492⟩,⟨(R u96 Z806 96),Z2257,Z4003,(R u96 Z806 96)⟩,⟨(R u96 Z1219 96),(R Z2646 u123 123),Z4112,(R u96 Z1219 96)⟩⟩,⟨⟨Z156,(R u101 (R u65 Z1704 65) 101),(R (R Z3258 u123 123) u128 128),Z156⟩,⟨Z519,Z2028,Z3921,Z519⟩,⟨(R u114 Z924 114),Z2342,Z4027,(R u114 Z924 114)⟩,⟨(R u92 Z1328 92),(R u101 (R u85 Z2742 85) 101),Z4132,(R u92 Z1328 92)⟩⟩,⟨⟨Z284,Z1800,Z3318,Z284⟩,⟨(R (R Z591 u28 28) u44 44),(R u121 Z2109 121),Z3944,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1014 u28 28),Z2426,Z4052,(R Z1014 u28 28)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R u121 Z2932 121),(R Z4162 u120 120),(R u96 (R u92 Z1433 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1539 96),(R u59 (R u57 Z3002 57) 59),(R u65 Z25 65)⟩,⟨(R u65 Z443 65),Z1870,Z3568,(R u65 Z443 65)⟩,⟨Z767,(R Z2217 u123 123),Z3983,Z767⟩,⟨(R u85 Z1158 85),(R u114 Z2592 114),(R Z4095 u120 120),(R u85 Z1158 85)⟩⟩,⟨⟨Z87,Z1598,Z3155,Z87⟩,⟨Z501,(R Z1957 u110 110),Z3830,Z501⟩,⟨Z818,Z2262,(R Z4009 u120 120),Z818⟩,⟨(R u121 Z1274 121),Z2666,Z4117,(R u121 Z1274 121)⟩⟩,⟨⟨Z161,(R u114 Z1750 114),(R Z3263 u123 123),Z161⟩,⟨Z551,Z2046,Z3926,Z551⟩,⟨(R u114 Z929 114),Z2385,Z4033,(R u114 Z929 114)⟩,⟨(R u92 Z1369 92),(R u114 Z2797 114),Z4138,(R u92 Z1369 92)⟩⟩,⟨⟨Z293,Z1813,Z3331,Z293⟩,⟨Z648,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3952,Z648⟩,⟨(R u85 Z1060 85),(R Z2457 u44 44),Z4056,(R u85 Z1060 85)⟩,⟨(R u92 Z1444 92),(R u121 Z2940 121),Z4166,(R u92 Z1444 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1546,(R u59 (R u57 Z3012 57) 59),(R u65 Z32 65)⟩,⟨Z462,(R u101 Z1891 101),Z3653,Z462⟩,⟨Z777,(R Z2222 u123 123),Z3992,Z777⟩,⟨(R u85 Z1168 85),Z2627,Z4100,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u92 Z1643 92) 96),(R (R Z3183 u58 58) u61 61),(R u65 Z118 65)⟩,⟨Z505,(R u101 Z1988 101),Z3881,Z505⟩,⟨(R u21 (R u1 Z836 1) 21),Z2266,Z4013,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1305,Z2681,Z4122,Z1305⟩⟩,⟨⟨Z179,(R u114 Z1758 114),(R u64 Z3269 64),Z179⟩,⟨Z557,(R Z2060 u120 120),Z3930,Z557⟩,⟨Z962,Z2413,Z4039,Z962⟩,⟨(R Z1393 u123 123),Z2806,Z4151,(R Z1393 u123 123)⟩⟩,⟨⟨(R Z349 u69 69),Z1831,Z3372,(R Z349 u69 69)⟩,⟨Z663,(R Z2164 u110 110),Z3960,Z663⟩,⟨(R u85 Z1069 85),(R (R Z2485 u110 110) u128 128),Z4062,(R u85 Z1069 85)⟩,⟨(R u85 Z1484 85),(R (R u121 Z2945 121) u123 123),(R u85 Z1484 85),(R u85 Z1484 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1583 96),Z3052,(R u65 Z64 65)⟩,⟨Z475,(R u101 (R Z1904 u69 69) 101),Z3708,Z475⟩,⟨Z788,Z2253,Z3997,Z788⟩,⟨Z1182,(R Z2641 u123 123),Z4105,Z1182⟩⟩,⟨⟨(R u65 Z129 65),(R u37 (R u1 Z1672 1) 37),(R (R Z3208 u110 110) u128 128),(R u65 Z129 65)⟩,⟨Z511,(R u101 Z1998 101),Z3915,Z511⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z2320 101),Z4018,(R u85 (R u65 Z873 65) 85)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u114 Z2688 114),Z4128,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z188,Z1796,(R u64 Z3276 64),Z188⟩,⟨(R Z586 u28 28),(R u121 Z2096 121),Z3937,(R Z586 u28 28)⟩,⟨Z982,Z2418,Z4047,Z982⟩,⟨(R u96 (R u92 Z1426 92) 96),(R Z2855 u120 120),Z4157,(R u96 (R u92 Z1426 92) 96)⟩⟩,⟨⟨Z400,Z1846,Z3436,Z400⟩,⟨Z691,(R Z2168 u110 110),Z3969,Z691⟩,⟨(R u85 Z1106 85),(R u114 Z2579 114),Z4081,(R u85 Z1106 85)⟩,⟨Z1500,(R u121 (R u114 Z2977 114) 121),Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1536,(R u121 Z2982 121),(R u65 Z21 65)⟩,⟨Z405,Z1867,Z3509,Z405⟩,⟨(R Z720 u110 110),Z2201,Z3979,(R Z720 u110 110)⟩,⟨(R u85 Z1112 85),(R u114 Z2589 114),Z4086,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1588 96),(R u121 Z3138 121),(R u65 Z69 65)⟩,⟨Z495,(R u101 Z1937 101),Z3763,Z495⟩,⟨(R u96 Z811 96),Z2259,Z4004,(R u96 Z811 96)⟩,⟨(R u96 Z1222 96),Z2647,Z4113,(R u96 Z1222 96)⟩⟩,⟨⟨Z158,Z1712,(R (R Z3259 u123 123) u128 128),Z158⟩,⟨Z520,Z2030,Z3922,Z520⟩,⟨(R u114 Z925 114),Z2345,(R Z4030 u120 120),(R u114 Z925 114)⟩,⟨Z1339,(R u101 (R u85 Z2746 85) 101),Z4134,Z1339⟩⟩,⟨⟨Z287,Z1801,Z3319,Z287⟩,⟨(R u92 Z607 92),Z2112,Z3945,(R u92 Z607 92)⟩,⟨(R Z1015 u28 28),Z2427,Z4053,(R Z1015 u28 28)⟩,⟨(R u96 (R u92 Z1437 92) 96),(R u121 Z2933 121),(R Z4163 u120 120),(R u96 (R u92 Z1437 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1540 96),(R u59 (R u57 Z3003 57) 59),(R u65 Z26 65)⟩,⟨(R u65 Z449 65),(R u37 (R Z1888 u5 5) 37),Z3569,(R u65 Z449 65)⟩,⟨Z773,(R Z2219 u123 123),Z3984,Z773⟩,⟨(R u85 Z1159 85),(R u114 Z2593 114),(R Z4096 u120 120),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1599,Z3158,(R u65 Z115 65)⟩,⟨Z502,(R u101 Z1985 101),Z3868,Z502⟩,⟨(R u96 Z819 96),Z2263,(R Z4010 u120 120),(R u96 Z819 96)⟩,⟨(R u121 Z1277 121),(R u114 Z2675 114),Z4119,(R u121 Z1277 121)⟩⟩,⟨⟨Z174,(R u114 Z1752 114),(R u64 Z3265 64),Z174⟩,⟨Z554,Z2048,Z3927,Z554⟩,⟨Z930,Z2390,Z4034,Z930⟩,⟨(R u92 Z1372 92),(R u114 Z2798 114),Z4139,(R u92 Z1372 92)⟩⟩,⟨⟨(R Z296 u69 69),Z1814,Z3337,(R Z296 u69 69)⟩,⟨Z650,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3957 u120 120),Z650⟩,⟨(R u85 Z1061 85),Z2466,Z4058,(R u85 Z1061 85)⟩,⟨(R u85 Z1475 85),(R u121 Z2941 121),Z4167,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1553,(R u59 (R u57 Z3013 57) 59),(R (R u65 Z34 65) u69 69)⟩,⟨Z471,(R u101 Z1894 101),Z3656,Z471⟩,⟨Z778,Z2250,Z3993,Z778⟩,⟨(R u85 Z1169 85),Z2630,Z4102,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u96 (R u92 Z1644 92) 96),(R (R Z3205 u110 110) u128 128),(R u65 Z125 65)⟩,⟨Z506,(R u101 Z1995 101),Z3895,Z506⟩,⟨(R u21 (R u1 Z842 1) 21),Z2268,Z4014,(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z2682,Z4123,(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z180,Z1760,(R u64 Z3270 64),Z180⟩,⟨Z558,(R Z2062 u120 120),Z3931,Z558⟩,⟨Z969,Z2414,Z4040,Z969⟩,⟨(R u96 (R u92 Z1421 92) 96),Z2849,Z4152,(R u96 (R u92 Z1421 92) 96)⟩⟩,⟨⟨(R Z352 u69 69),(R Z1842 u44 44),Z3395,(R Z352 u69 69)⟩,⟨(R Z665 u69 69),(R Z2165 u110 110),Z3962,(R Z665 u69 69)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2486 u128 128),Z4063,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u85 Z1490 85),(R u121 Z2973 121),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 Z1584 96),(R u92 Z3098 92),(R u65 Z65 65)⟩,⟨Z478,(R u37 Z1915 37),Z3713,Z478⟩,⟨Z790,Z2254,Z3998,Z790⟩,⟨Z1201,(R Z2642 u123 123),Z4107,Z1201⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1692 65) 101),(R (R Z3210 u110 110) u128 128),(R u65 Z130 65)⟩,⟨Z512,(R u101 Z2000 101),Z3917,Z512⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2322 101),Z4020,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u92 Z1316 92),(R u114 Z2689 114),(R Z4129 u120 120),(R u92 Z1316 92)⟩⟩,⟨⟨Z192,Z1797,(R u64 Z3278 64),Z192⟩,⟨(R (R Z588 u28 28) u44 44),(R u121 Z2100 121),Z3938,(R (R Z588 u28 28) u44 44)⟩,⟨Z983,Z2420,Z4048,Z983⟩,⟨(R u96 (R u92 Z1427 92) 96),(R Z2856 u120 120),Z4158,(R u96 (R u92 Z1427 92) 96)⟩⟩,⟨⟨Z401,Z1863,Z3437,Z401⟩,⟨Z697,(R Z2169 u110 110),Z3970,Z697⟩,⟨(R u85 Z1107 85),(R u114 Z2580 114),Z4082,(R u85 Z1107 85)⟩,⟨Z1519,(R u121 Z2978 121),Z1519,Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z1537 96),(R u59 (R u57 Z3000 57) 59),(R u65 Z22 65)⟩,⟨(R u65 Z434 65),Z1868,Z3512,(R u65 Z434 65)⟩,⟨(R Z721 u110 110),Z2203,Z3980,(R Z721 u110 110)⟩,⟨(R u21 Z1130 21),(R u114 Z2590 114),Z4089,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1589 96),(R u121 Z3143 121),(R u65 Z70 65)⟩,⟨Z498,(R u101 Z1938 101),Z3764,Z498⟩,⟨(R u96 Z813 96),Z2260,Z4006,(R u96 Z813 96)⟩,⟨(R u96 Z1225 96),Z2654,Z4114,(R u96 Z1225 96)⟩⟩,⟨⟨Z159,Z1723,(R (R Z3260 u123 123) u128 128),Z159⟩,⟨Z521,Z2042,Z3923,Z521⟩,⟨(R u114 Z927 114),Z2348,Z4031,(R u114 Z927 114)⟩,⟨Z1341,Z2753,Z4136,Z1341⟩⟩,⟨⟨Z288,Z1808,Z3321,Z288⟩,⟨Z645,Z2117,Z3950,Z645⟩,⟨(R u92 Z1017 92),Z2428,Z4054,(R u92 Z1017 92)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R u121 Z2934 121),(R Z4164 u120 120),(R u96 (R u92 Z1438 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1541 96),(R u59 (R u57 Z3010 57) 59),(R u65 Z27 65)⟩,⟨(R u65 Z450 65),(R u101 Z1889 101),Z3570,(R u65 Z450 65)⟩,⟨Z774,(R Z2220 u123 123),Z3985,Z774⟩,⟨(R u85 Z1166 85),Z2594,Z4097,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 (R u92 Z1633 92) 96),(R u64 Z3172 64),(R u65 Z116 65)⟩,⟨Z503,(R u101 Z1986 101),Z3875,Z503⟩,⟨(R u96 Z822 96),Z2264,Z4011,(R u96 Z822 96)⟩,⟨Z1282,(R u114 Z2676 114),(R Z4120 u120 120),Z1282⟩⟩,⟨⟨Z176,(R u114 Z1755 114),(R u64 Z3266 64),Z176⟩,⟨Z555,Z2050,Z3928,Z555⟩,⟨Z936,Z2409,Z4036,Z936⟩,⟨(R u92 Z1375 92),Z2799,Z4140,(R u92 Z1375 92)⟩⟩,⟨⟨Z331,Z1817,Z3339,Z331⟩,⟨Z651,Z2147,Z3958,Z651⟩,⟨(R u85 Z1062 85),(R (R Z2482 u110 110) u128 128),Z4060,(R u85 Z1062 85)⟩,⟨(R u85 Z1478 85),(R u121 Z2942 121),(R u85 Z1478 85),(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1580 96),(R u59 (R u57 Z3014 57) 59),(R u1 Z36 1)⟩,⟨Z472,(R u101 Z1895 101),Z3660,Z472⟩,⟨Z782,Z2251,Z3995,Z782⟩,⟨(R u85 Z1170 85),Z2636,Z4103,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u96 Z1656 96) u128 128),(R Z3206 u128 128),(R u65 Z126 65)⟩,⟨Z508,(R u101 Z1996 101),Z3906,Z508⟩,⟨(R u85 (R u65 Z862 65) 85),Z2271,Z4015,(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z2683,Z4124,(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z182,Z1765,(R u64 Z3272 64),Z182⟩,⟨Z559,(R Z2063 u120 120),Z3935,Z559⟩,⟨Z980,Z2415,Z4041,Z980⟩,⟨(R u92 Z1424 92),Z2850,Z4153,(R u92 Z1424 92)⟩⟩,⟨⟨Z353,(R Z1843 u44 44),Z3432,Z353⟩,⟨(R Z669 u69 69),(R Z2166 u110 110),Z3965,(R Z669 u69 69)⟩,⟨(R u21 Z1086 21),(R (R Z2487 u110 110) u128 128),Z4064,(R u21 Z1086 21)⟩,⟨(R u85 Z1493 85),(R u121 (R u114 Z2974 114) 121),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 Z1585 96),(R (R Z3099 u123 123) u128 128),(R u65 Z66 65)⟩,⟨Z489,(R u101 Z1932 101),Z3715,Z489⟩,⟨Z795,Z2255,Z3999,Z795⟩,⟨(R u96 Z1213 96),(R Z2644 u123 123),(R Z4110 u120 120),(R u96 Z1213 96)⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1698 65) 101),Z3211,Z141⟩,⟨Z515,Z2009,Z3918,Z515⟩,⟨Z883,(R Z2325 u110 110),Z4023,Z883⟩,⟨(R u92 Z1317 92),(R Z2698 u120 120),Z4130,(R u92 Z1317 92)⟩⟩,⟨⟨Z193,Z1798,(R u64 Z3281 64),Z193⟩,⟨(R (R Z589 u28 28) u44 44),(R u121 Z2102 121),Z3939,(R (R Z589 u28 28) u44 44)⟩,⟨Z989,Z2424,Z4049,Z989⟩,⟨(R u96 (R u92 Z1431 92) 96),Z2882,Z4159,(R u96 (R u92 Z1431 92) 96)⟩⟩,⟨⟨Z402,Z1864,Z3439,Z402⟩,⟨Z709,Z2170,Z3972,Z709⟩,⟨(R u85 Z1108 85),(R u114 Z2583 114),Z4083,(R u85 Z1108 85)⟩,⟨(R u96 Z1527 96),(R u121 Z2979 121),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
