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
private def s2611504 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16711491737) (lf 2023669) (lf 15033172035)) (node (lf 10134659219) (lf 118210990497927) (lf 1148553160883421374) (lf 10134659219)) (node (lf 720662262378037388) (lf 134154714382484) (lf 3391859) (lf 720662262378037388)) (node (lf 10920940892388331929608) (lf 1892579) (lf 12215148598) (lf 10920940892388331929608))) (node (node (lf 13221601413) (lf 16980091061) (lf 2040053) (lf 123158724870216)) (node (lf 117108525703317) (lf 12175328519692063703106) (lf 3293443) (lf 117108525703317)) (node (lf 53328528777241) (lf 8120967255) (lf 86871619387416) (lf 53328528777241)) (node (lf 15906218125) (lf 9076870068535266394310) (lf 1925283) (lf 15906218125))) (node (node (lf 40133852274697) (lf 140200551866551) (lf 7986667575) (lf 123159664394326)) (node (lf 47832446984199) (lf 16040730831) (lf 3522857) (lf 47832446984199)) (node (lf 15100813457) (lf 16846151899) (lf 138548666662936) (lf 15100813457)) (node (lf 6863008549520194945170) (lf 15638257865) (lf 126455112319016) (lf 6863008549520194945170))) (node (node (lf 112710479093893) (lf 1728707) (lf 16980599003) (lf 138553901154406)) (node (lf 32437673631771) (lf 941365585509941392) (lf 3539273) (lf 32437673631771)) (node (lf 11611185285) (lf 140202833862815) (lf 10603487262) (lf 11611185285)) (node (lf 11437512784544503480342) (lf 69826572574823) (lf 13087719478) (lf 11437512784544503480342)))) (node (node (node (lf 1597573) (lf 12685107355) (lf 2023651) (lf 1925187)) (node (lf 14161240211) (lf 127008023044231) (lf 8523849825) (lf 14161240211)) (node (lf 1302559) (lf 122609976533143) (lf 3539327) (lf 1302559)) (node (lf 1433773) (lf 15906414757) (lf 13422362659) (lf 1433773))) (node (node (lf 7231862348606289805445) (lf 139100905906333) (lf 16980549845) (lf 13422690376)) (node (lf 117110136348821) (lf 1695939) (lf 3391763) (lf 117110136348821)) (node (lf 123705863954589) (lf 8120885273) (lf 98966247473176) (lf 123705863954589)) (node (lf 16040452263) (lf 9076870067985174806694) (lf 16644333688) (lf 16040452263))) (node (node (lf 110510650499207) (lf 1564861) (lf 16712130743) (lf 14362214486)) (node (lf 118209782161559) (lf 13893165199) (lf 3375413) (lf 118209782161559)) (node (lf 417827) (lf 1126021967331868826) (lf 10940022812) (lf 417827)) (node (lf 11363716799950764785684) (lf 16712016041) (lf 139649252048936) (lf 11363716799950764785684))) (node (node (lf 43432789811215) (lf 13758963909) (lf 2072701) (lf 16644923512)) (node (lf 120407194837147) (lf 14430150867) (lf 3473751) (lf 120407194837147)) (node (lf 30239724216359) (lf 122609976598687) (lf 10603749406) (lf 30239724216359)) (node (lf 1499317) (lf 1076488969238724782) (lf 123157516910646) (lf 1499317)))) (node (node (node (lf 1335443) (lf 33539064504349) (lf 2056371) (lf 16643981379)) (node (lf 46732801155093) (lf 99135754491495030974873608) (lf 8389599345) (lf 46732801155093)) (node (lf 105014032031895) (lf 1108003719927611542) (lf 13087408144) (lf 105014032031895)) (node (lf 1532067) (lf 1099008066618687652) (lf 14362001443) (lf 1532067))) (node (node (lf 13355835527) (lf 69823216672815) (lf 16443416757) (lf 117661971955796)) (node (lf 1237015) (lf 1679437) (lf 3490073) (lf 1237015)) (node (lf 15100813471) (lf 8120868937) (lf 109961363914776) (lf 15100813471)) (node (lf 62125695672361) (lf 62129454243881) (lf 17046986878) (lf 62125695672361))) (node (node (lf 110511187370117) (lf 104466222547104) (lf 16577781975) (lf 126458870415456)) (node (lf 118209782210711) (lf 1712209) (lf 3359031) (lf 118209782210711)) (node (lf 1466531) (lf 123710025195735) (lf 10469531676) (lf 1466531)) (node (lf 12685058197) (lf 1958123) (lf 116560312827956) (lf 12685058197))) (node (node (lf 113811198828687) (lf 14295801989) (lf 139105000063164) (lf 16912449648)) (node (lf 981886983818403986) (lf 14430134419) (lf 3514795) (lf 981886983818403986)) (node (lf 56627600613383) (lf 1843297) (lf 123155906297886) (lf 56627600613383)) (node (lf 1482921) (lf 958515) (lf 138550679928886) (lf 1482921)))) (node (node (node (lf 10000343173) (lf 11658900734477227884572) (lf 8121131061) (lf 17046683715)) (node (lf 117108525670547) (lf 8560226109437932765320) (lf 3162371) (lf 117108525670547)) (node (lf 18144022470673) (lf 5839167561) (lf 123154966773776) (lf 18144022470673)) (node (lf 11611185293) (lf 108203214755541699262988326) (lf 15435874339) (lf 11611185293))) (node (node (lf 7305658333200028598407) (lf 17114325175) (lf 8523800663) (lf 14227996756)) (node (lf 30238247673863) (lf 13758931085) (lf 3227941) (lf 30238247673863)) (node (lf 123705863938193) (lf 6510157849) (lf 126454038577176) (lf 123705863938193)) (node (lf 1466419) (lf 66528037642281) (lf 109962437656616) (lf 1466419))) (node (node (lf 7379454317793297612932) (lf 680003) (lf 136905708437736) (lf 138553498501216)) (node (lf 10330320810210796666888) (lf 123709085556937) (lf 3522871) (lf 10330320810210796666888)) (node (lf 29139809902597) (lf 140202833862871) (lf 117658213859356) (lf 29139809902597)) (node (lf 11437260579116744491030) (lf 16980484301) (lf 136351522422836) (lf 11437260579116744491030))) (node (node (lf 7674566190327676371080) (lf 118211393167559) (lf 1148555360443678942) (lf 139654889193596)) (node (lf 51131384569883) (lf 117112082825364) (lf 3539303) (lf 51131384569883)) (node (lf 8486322024707362447522) (lf 123709957996704) (lf 11275624488) (lf 8486322024707362447522)) (node (lf 16711590041) (lf 1007667) (lf 14227767363) (lf 16711590041))))) (node (node (node (node (lf 1106053) (lf 1116992775226982552) (lf 2056437) (lf 15033983072)) (node (lf 10403094675) (lf 127007083520135) (lf 9408965512754617893054) (lf 10403094675)) (node (lf 846764701413228692) (lf 1761367) (lf 3252619) (lf 846764701413228692)) (node (lf 10920940892388331913224) (lf 15906709701) (lf 1597475) (lf 10920940892388331913224))) (node (node (lf 11074183301) (lf 12684992669) (lf 16712114389) (lf 126457259802696)) (node (lf 117108257235077) (lf 1695949) (lf 3416479) (lf 117108257235077)) (node (lf 53328528744465) (lf 6510272537) (lf 10200834072) (lf 53328528744465)) (node (lf 1433647) (lf 8781695141208057757862) (lf 917539) (lf 1433647))) (node (node (lf 40134926016521) (lf 140200551833775) (lf 17114800375) (lf 126458199326806)) (node (lf 118207768879251) (lf 14027448463) (lf 3244331) (lf 118207768879251)) (node (lf 1335331) (lf 14967070875) (lf 139648178307096) (lf 1335331)) (node (lf 1482805) (lf 136904835915977) (lf 11275206696) (lf 1482805))) (node (node (lf 918828892453707908) (lf 1859779) (lf 16980598971) (lf 139653412798566)) (node (lf 50029859676187) (lf 1728595) (lf 3293515) (lf 50029859676187)) (node (lf 12148056197) (lf 140202699612375) (lf 10940039198) (lf 12148056197)) (node (lf 12282290327) (lf 140203773452495) (lf 109963377180726) (lf 12282290327)))) (node (node (node (lf 1204359) (lf 12819325083) (lf 2023635) (lf 1597547)) (node (lf 1220629) (lf 8486430125394151096454) (lf 8523817073) (lf 1220629)) (node (lf 86441664369572614550798358) (lf 1108007568553951430) (lf 83572547584016) (lf 86441664369572614550798358)) (node (lf 1417379) (lf 1099008067021586628) (lf 13423108168) (lf 1417379))) (node (node (lf 10134560903) (lf 1564735) (lf 16980549813) (lf 136352864600136)) (node (lf 117110136283269) (lf 1794255) (lf 3490067) (lf 117110136283269)) (node (lf 10805829785) (lf 6510256201) (lf 100065759117336) (lf 10805829785)) (node (lf 16040583343) (lf 1908841) (lf 16912449571) (lf 16040583343))) (node (node (lf 110511187370119) (lf 1564849) (lf 17114783975) (lf 136353804124246)) (node (lf 118208171532435) (lf 16040845519) (lf 3391797) (lf 118208171532435)) (node (lf 811043) (lf 53332555767837) (lf 92369446043676) (lf 811043)) (node (lf 11363716796102272647188) (lf 15638012073) (lf 12080144436) (lf 11363716796102272647188))) (node (node (lf 87420906365063) (lf 14295834821) (lf 139105000128748) (lf 16913358972)) (node (lf 837756402579759250) (lf 14698586323) (lf 3490135) (lf 837756402579759250)) (node (lf 56628003282983) (lf 140202699579551) (lf 13087522846) (lf 56628003282983)) (node (lf 1499305) (lf 111225344864161882050265136) (lf 126456051843126) (lf 1499305)))) (node (node (node (lf 1597587) (lf 33538661785629) (lf 1859795) (lf 16644595832)) (node (lf 46732801187861) (lf 128107132035209) (lf 8389599329) (lf 46732801187861)) (node (lf 8191210140627843104910) (lf 1108007568553853078) (lf 109960827043856) (lf 8191210140627843104910)) (node (lf 1053944579064430754) (lf 1892455) (lf 14362632278) (lf 1053944579064430754))) (node (node (lf 11208417415) (lf 69823216672799) (lf 8121147479) (lf 123159530176596)) (node (lf 30238247673875) (lf 14027432133) (lf 3490079) (lf 30238247673875)) (node (lf 10805813401) (lf 5704851481) (lf 116558433779736) (lf 10805813401)) (node (lf 62125695639569) (lf 66527500754985) (lf 100066832859176) (lf 62125695639569))) (node (node (lf 110511187435657) (lf 1597507) (lf 16577650871) (lf 15772418144)) (node (lf 118209782145159) (lf 123709085573321) (lf 3408183) (lf 118209782145159)) (node (lf 1859747) (lf 140202833862875) (lf 13087506460) (lf 1859747)) (node (lf 12148056213) (lf 1925347) (lf 117659824472116) (lf 12148056213))) (node (node (lf 927837191354318991) (lf 1630279) (lf 139104597409980) (lf 17046683760)) (node (lf 981886983952621714) (lf 1744981) (lf 3359079) (lf 981886983952621714)) (node (lf 56628540137479) (lf 15101313232) (lf 136350046027806) (lf 56628540137479)) (node (lf 1482905) (lf 1007735) (lf 139650191573046) (lf 1482905)))) (node (node (node (lf 11074084997) (lf 12685107357) (lf 8389566517) (lf 17047249022)) (node (lf 117110136283283) (lf 1044945627757707400) (lf 3187075) (lf 117110136283283)) (node (lf 18144022437905) (lf 8120885333) (lf 136349106503696) (lf 18144022437905)) (node (lf 15906218149) (lf 108203214782563847118569510) (lf 15436374118) (lf 15906218149))) (node (node (lf 1122313) (lf 12819226783) (lf 8523800631) (lf 136353669906516)) (node (lf 47832447000599) (lf 1062963875027648652) (lf 3375401) (lf 47832447000599)) (node (lf 15100813469) (lf 8120967193) (lf 15771828248) (lf 15100813469)) (node (lf 3691421747) (lf 62129453998121) (lf 116559507521576) (lf 3691421747))) (node (node (lf 86321394720901) (lf 811075) (lf 2056315) (lf 139653010145376)) (node (lf 720660063086346376) (lf 114912724066449) (lf 3277117) (lf 720660063086346376)) (node (lf 10773096719422698307588) (lf 123710025162911) (lf 123155772080156) (lf 10773096719422698307588)) (node (lf 11437512784544503578662) (lf 16980484269) (lf 138550545711156) (lf 11437512784544503578662))) (node (node (lf 7674638256168252850312) (lf 127007486189767) (lf 1148555360443678910) (lf 7674638256168252850312)) (node (lf 51131384602653) (lf 134154714497172) (lf 3285391) (lf 51131384602653)) (node (lf 1384489) (lf 123709957996704) (lf 12080021539) (lf 1384489)) (node (lf 1384601) (lf 811091) (lf 14228676692) (lf 1384601))))) (node (node (node (node (lf 1204357) (lf 4228358203) (lf 2007251) (lf 15435874371)) (node (lf 14161191059) (lf 127008023109831) (lf 8523849849) (lf 14161191059)) (node (lf 846764701413228684) (lf 5839052823) (lf 3416479) (lf 846764701413228684)) (node (lf 15637749927) (lf 15906709669) (lf 1335363) (lf 15637749927))) (node (node (lf 13221666949) (lf 16980091053) (lf 16712114357) (lf 13422649416)) (node (lf 117110136316053) (lf 1679555) (lf 3547567) (lf 117110136316053)) (node (lf 88521357631633) (lf 8120885321) (lf 10939990040) (lf 88521357631633)) (node (lf 16040468655) (lf 9076843046387410583718) (lf 1335408) (lf 16040468655))) (node (node (lf 40134926082057) (lf 140200551833759) (lf 16712130791) (lf 14362173526)) (node (lf 118208171548823) (lf 14966972615) (lf 3260715) (lf 118208171548823)) (node (lf 303139) (lf 14698569883) (lf 86871887822876) (lf 303139)) (node (lf 11363464594523139899412) (lf 128108608430249) (lf 136350717116456) (lf 11363464594523139899412))) (node (node (lf 17043571204103) (lf 1613893) (lf 17114816731) (lf 1925232)) (node (lf 87421711769747) (lf 5839167571) (lf 3391829) (lf 87421711769747)) (node (lf 6641602578041397330052) (lf 140202699612319) (lf 92369580261406) (lf 6641602578041397330052)) (node (lf 105015642742935) (lf 140203773452463) (lf 116560447045686) (lf 105015642742935)))) (node (node (node (lf 1335431) (lf 16845856923) (lf 2056419) (lf 917571)) (node (lf 29139004497941) (lf 8486466157489704943750) (lf 8523817057) (lf 29139004497941)) (node (lf 86441664369572614550765582) (lf 999917328870719638) (lf 10939924496) (lf 86441664369572614550765582)) (node (lf 1925293) (lf 1099008067021586596) (lf 14227767331) (lf 1925293))) (node (node (lf 11208302727) (lf 34638576148511) (lf 2007253) (lf 138551887888456)) (node (lf 6641530511650192507012) (lf 1794243) (lf 3408153) (lf 6641530511650192507012)) (node (lf 123705863954585) (lf 8120967253) (lf 10201096216) (lf 123705863954585)) (node (lf 16040452239) (lf 66528037642343) (lf 16912769148) (lf 16040452239))) (node (node (lf 110512261111943) (lf 1564833) (lf 17114783959) (lf 138552827412566)) (node (lf 118209782145171) (lf 14966972559) (lf 3473717) (lf 118209782145171)) (node (lf 1351843) (lf 1826911) (lf 98966515908636) (lf 1351843)) (node (lf 93091568025196665124454420) (lf 1117020816129196200) (lf 13087703092) (lf 93091568025196665124454420))) (node (node (lf 96216999387271) (lf 117111478853765) (lf 1139548161054703804) (lf 17047576702)) (node (lf 981871590655615122) (lf 14295916691) (lf 3539287) (lf 981871590655615122)) (node (lf 30239321546759) (lf 140202699514015) (lf 116558836432926) (lf 30239321546759)) (node (lf 1499289) (lf 974965) (lf 12214730806) (lf 1499289)))) (node (node (node (lf 873787397950718084) (lf 68723570810925) (lf 9224480056518695862450) (lf 16912449603)) (node (lf 86321931657363) (lf 1044949476249747652) (lf 8389533793) (lf 86321931657363)) (node (lf 8191210140627843072142) (lf 9076798001593970114710) (lf 116557896908816) (lf 8191210140627843072142)) (node (lf 4094009381) (lf 108203214782563847118798918) (lf 15033172003) (lf 4094009381))) (node (node (lf 13355901063) (lf 12819325087) (lf 8121147447) (lf 126458065109076)) (node (lf 30238650343447) (lf 15906513101) (lf 3522847) (lf 30238650343447)) (node (lf 123705863938201) (lf 8120868889) (lf 117657945423896) (lf 123705863938201)) (node (lf 11879702673) (lf 57731273269289) (lf 11274838056) (lf 11879702673))) (node (node (lf 110512261243017) (lf 565315) (lf 2039929) (lf 15033303136)) (node (lf 6715326495144419672198) (lf 114912858284177) (lf 3473719) (lf 6715326495144419672198)) (node (lf 1351717) (lf 123710025195679) (lf 109961632350236) (lf 1351717)) (node (lf 9002857884217955877012) (lf 2056427) (lf 123157382692916) (lf 9002857884217955877012))) (node (node (lf 1187857) (lf 56630687899719) (lf 2089087) (lf 138555109113976)) (node (lf 1286173) (lf 102762974726246480931749908) (lf 3408231) (lf 1286173)) (node (lf 127004935774343) (lf 123709957996704) (lf 138549069316126) (lf 127004935774343)) (node (lf 2039989) (lf 974899) (lf 13422362691) (lf 2039989)))) (node (node (node (lf 13221568645) (lf 16980091067) (lf 7852433461) (lf 116561655005256)) (node (lf 86321931657349) (lf 1044949476249747592) (lf 3227907) (lf 86321931657349)) (node (lf 53328528793625) (lf 5839167513) (lf 138548129792016) (lf 53328528793625)) (node (lf 12684992653) (lf 131407277777095) (lf 1925155) (lf 12684992653))) (node (node (lf 22541666164741) (lf 17114325167) (lf 7986798679) (lf 138552693194836)) (node (lf 47830836371475) (lf 14027448519) (lf 3408169) (lf 47830836371475)) (node (lf 123705863905425) (lf 8120770585) (lf 10201464856) (lf 123705863905425)) (node (lf 3959857203) (lf 66527500509225) (lf 117659019165736) (lf 3959857203))) (node (node (lf 112710479126669) (lf 1614019) (lf 8523849851) (lf 15435956326)) (node (lf 1269787) (lf 123709085556881) (lf 3547567) (lf 1269787)) (node (lf 11611218085) (lf 140202833862863) (lf 10469900316) (lf 11611218085)) (node (lf 11437512784544503578646) (lf 1135037413930401964) (lf 139650057355316) (lf 11437512784544503578646))) (node (node (lf 7674638256168252833928) (lf 113812943986823) (lf 1148555360443547838) (lf 7674638256168252833928)) (node (lf 103914386186389) (lf 1098995421161226388) (lf 3375473) (lf 103914386186389)) (node (lf 10920940892388331929636) (lf 15101198496) (lf 12080930868) (lf 10920940892388331929636)) (node (lf 2039977) (lf 811059) (lf 14362001475) (lf 2039977))))) (node (node (node (node (lf 1335429) (lf 12819341499) (lf 2056439) (lf 15436636262)) (node (lf 10403111059) (lf 118211393151111) (lf 8523849841) (lf 10403111059)) (node (lf 846764701413179532) (lf 103367511432038389123694614) (lf 3383707) (lf 846764701413179532)) (node (lf 10994736881380318609442) (lf 15637979301) (lf 1597603) (lf 10994736881380318609442))) (node (node (lf 13221798021) (lf 16980091037) (lf 2072821) (lf 15772221512)) (node (lf 117108525670533) (lf 1794253) (lf 3383707) (lf 117108525670533)) (node (lf 10805829789) (lf 5839069209) (lf 92369177608216) (lf 10805829789)) (node (lf 12819226791) (lf 9076870068535266164902) (lf 16643981347) (lf 12819226791))) (node (node (lf 84122371432583) (lf 140200551768223) (lf 16712130775) (lf 15772336214)) (node (lf 118207768879239) (lf 16040714439) (lf 3309867) (lf 118207768879239)) (node (lf 319523) (lf 16846119067) (lf 10469269532) (lf 319523)) (node (lf 11363716799950764785700) (lf 16712016073) (lf 138549740404776) (lf 11363716799950764785700))) (node (node (lf 25840603766799) (lf 117111747322053) (lf 9372081034554964132026) (lf 16643981419)) (node (lf 102815008792731) (lf 5839151123) (lf 3490133) (lf 102815008792731)) (node (lf 1368103) (lf 140202699579599) (lf 100066161770526) (lf 1368103)) (node (lf 9076653868811560468630) (lf 140203773255855) (lf 117659958689846) (lf 9076653868811560468630)))) (node (node (node (lf 1597575) (lf 1548349) (lf 2056403) (lf 1597552)) (node (lf 46731190542357) (lf 1646665) (lf 8523751521) (lf 46731190542357)) (node (lf 88521357615255) (lf 1108007568553951382) (lf 9664225296) (lf 88521357615255)) (node (lf 1532079) (lf 1099005867595432100) (lf 14228414548) (lf 1532079))) (node (node (lf 13355786375) (lf 69823216705591) (lf 2007221) (lf 139651399532616)) (node (lf 7822122132367603810436) (lf 1053962173398220994) (lf 3473689) (lf 7822122132367603810436)) (node (lf 123705863954577) (lf 6510256153) (lf 13087473688) (lf 123705863954577)) (node (lf 62125695688745) (lf 62129454243913) (lf 17046683683) (lf 62125695688745))) (node (node (lf 110510650499205) (lf 1548449) (lf 17114783927) (lf 139652339056726)) (node (lf 118208171532423) (lf 16040714383) (lf 3506485) (lf 118208171532423)) (node (lf 1368227) (lf 69825364418591) (lf 100066027552796) (lf 1368227)) (node (lf 11363716799950764670996) (lf 1941739) (lf 109963242962996) (lf 11363716799950764670996))) (node (node (lf 96217938927759) (lf 14295867589) (lf 139105000128700) (lf 16643981424)) (node (lf 981886983952629915) (lf 14698602707) (lf 3318163) (lf 981886983952629915)) (node (lf 56628540153895) (lf 9371950412022486253726) (lf 117658348077086) (lf 56628540153895)) (node (lf 2039991) (lf 958563) (lf 136351656640566) (lf 2039991)))) (node (node (node (lf 1089541) (lf 68723570810909) (lf 8121131093) (lf 16913031292)) (node (lf 117108257235091) (lf 936859236700815496) (lf 8121098337) (lf 117108257235091)) (node (lf 1318945) (lf 6510272597) (lf 117657408552976) (lf 1318945)) (node (lf 12684992677) (lf 108203214782563847118798886) (lf 15033720928) (lf 12684992677))) (node (node (lf 13356032135) (lf 17114325179) (lf 8523800679) (lf 15772319828)) (node (lf 47830836387863) (lf 15906480325) (lf 3178789) (lf 47830836387863)) (node (lf 10805813393) (lf 8120967241) (lf 123155503644696) (lf 10805813393)) (node (lf 11879686289) (lf 66528037642313) (lf 13087604776) (lf 11879686289))) (node (node (lf 6198790635083801870468) (lf 581699) (lf 16712130793) (lf 136354475212896)) (node (lf 1253401) (lf 123709085573265) (lf 3506487) (lf 1253401)) (node (lf 29140078370853) (lf 123710025162959) (lf 116558702215196) (lf 29140078370853)) (node (lf 1499191) (lf 1941613) (lf 12080513076) (lf 1499191))) (node (node (lf 6493974569610265067656) (lf 56629748359175) (lf 115457101795695841518534718) (lf 139654620758136)) (node (lf 33537319477275) (lf 134154714497220) (lf 3457383) (lf 33537319477275)) (node (lf 6715398561535624495238) (lf 15101313184) (lf 11274616867) (lf 6715398561535624495238)) (node (lf 16711590057) (lf 1007715) (lf 13423370312) (lf 16711590057)))) (node (node (node (lf 11074117765) (lf 139100906021021) (lf 16980582645) (lf 117661166649416)) (node (lf 99516339658901) (lf 1044949476249731208) (lf 3252619) (lf 99516339658901)) (node (lf 18143888220177) (lf 6510272585) (lf 85772107743256) (lf 18143888220177)) (node (lf 15906349229) (lf 131407143297191) (lf 1335403) (lf 15906349229))) (node (node (lf 22541666230281) (lf 17114325151) (lf 7986798647) (lf 139652204838996)) (node (lf 47832447049751) (lf 14966989007) (lf 3457321) (lf 47832447049751)) (node (lf 15100813465) (lf 14967070931) (lf 136349643374616) (lf 15100813465)) (node (lf 3557187603) (lf 16712016103) (lf 123156577386536) (lf 3557187603))) (node (node (lf 95118293049477) (lf 1630403) (lf 17114833147) (lf 136354877866086)) (node (lf 17044376608787) (lf 123709085524113) (lf 3375433) (lf 17044376608787)) (node (lf 11342749829) (lf 123710025097375) (lf 136349911810076) (lf 11342749829)) (node (lf 11437512780695877238806) (lf 1957999) (lf 12214362166) (lf 11437512780695877238806))) (node (node (lf 82814444134824463330082835) (lf 127008023060679) (lf 1148555359906676926) (lf 82814444134824463330082835)) (node (lf 103914654638229) (lf 1098995421161226388) (lf 3482023) (lf 103914654638229)) (node (lf 10920940888539839889416) (lf 1859683) (lf 12214255651) (lf 10920940888539839889416)) (node (lf 2039961) (lf 111830139851395718072385586) (lf 14362894422) (lf 2039961))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ee31883210c65 0x19ec196831b0c81 0x8dc11e81928cf7 0x11cc20184708cfb) (w 0x107404881c888e3 0xd9c18544738376 0x141c268467f889a 0x8c40b481da8d03)) (q (w 0x12dc261815b030e 0x126424e849b093e 0x11e224cc43b0002 0x3ca24dc40b081e) (w 0x40608081070412 0xbe6180840505f1 0x11ac180c40f05f5 0x6ec0ee44b78852))) (q (q (w 0x117c2354683817e 0xc3a343c4290d0b 0x1a2e0628689889a 0xc36186840b0625) (w 0x722346c35704f2 0x107c342468f811a 0x1a462ed85dd0d0b 0x15d2349c40708d5)) (q (w 0x64a34ac6590262 0x11ba11ac2350476 0x7ec2e2423b88be 0x4ac2b8469783fe) (w 0x10ac11d4699827e 0x107c22c469b8442 0x1a7e21184588d3b 0x1a86098836106ed)))) (q (q (q (w 0x132201cc2810071 0x141427246a38d02 0x14c41e3853e89cb 0x1a9e1e5838a8d4b) (w 0x72a354c27f0749 0xc42251c4a30996 0x7f429f46ab84fe 0xc3a356c6970a4e)) (q (w 0x99c17b46af86b6 0xdac14083128d63 0x99c17c4313889a 0x1ad60dd81ca8d67) (w 0x7160e783f10389 0x73e22184470c9d 0x13f6279850709f9 0x1096212841f0bb5))) (q (q (w 0x1ade20f84290c75 0xa8426384ef09c5 0x88423742a1830e 0x83c23744e38856) (w 0x1aee20283108d73 0x45235ec2e905f5 0x10e433b46bf847e 0x1a2e1b5868a8d83)) (q (w 0xa72361c42905f5 0x132a362c29b0566 0x184c00a46c78a0a 0x13c426746138b52) (w 0x9040c944e789ce 0x1b26221869c8483 0xdda365c13f0c81 0x141c27946cd825a))))) (q (q (q (q (w 0x1b4623083488d9f 0x8ea263c4c7030d 0xd8435f46d38852 0x101c23746bf8262) (w 0x15ac00a46d588b2 0x9ac17e45638ac6 0x1b5e02980da8ad7 0xe2a36cc44508b1)) (q (w 0x9bc17b46db856a 0x14c419585328dbb 0x132c28284bc8dbf 0xc1c25284ec8997) (w 0x9ac1c746e189b2 0x1b96211856a8dc7 0xc3c01280810029 0xba41a082f705f6))) (q (q (w 0x1ba622f84788dcf 0x142a375c48f0a79 0x140c24e46ed8086 0xf72377c0010986) (w 0x1bc61c5838f0336 0x76a379c3d90715 0x8a40c946f58376 0x13c4275421f843e)) (q (w 0x13ae21084588453 0x175a37bc4950c91 0x110434146f9892a 0x1536047854c8d07) (w 0x127624f849d0001 0x130224fc4210715 0x129426c44c1894a 0x4160738104894b)))) (q (q (q (w 0x61a26cc0910d69 0x130c0c346ef8dde 0xd9407483488987 0x2440e540e988ca) (w 0x2442a646fb883a 0x10ec05a81e08a9b 0x123c33846fd8466 0x12fe27f84be8dff)) (q (w 0x7bc2f84701895e 0x5140a486fa8be3 0x1c1622f847a8e07 0x7660f083f503b1) (w 0x179a0f0c1f50bb9 0x2dc2b343f583de 0x159e0dd81de816f 0xe3a2f3c48f0b91))) (q (q (w 0x13440ef470784e2 0x39408144a7894e 0x1c2613882f88207 0x12ea385c26b05ed) (w 0x134626885078a0e 0x174a386c2e9061d 0x1c3e29485d1063a 0x13aa388c6a30391)) (q (w 0xadc1c64713888a 0xba417e4715871e 0xeec02281808e2f 0x1c6e243866e8e33) (w 0x38c150471d8cea 0xe041d240e381c2 0xc2a150c445077e 0xd44185471f86ae)))))) (q (q (q (q (q (w 0x334309472185de 0x8e41ac847c8e47 0xfc289472588a6 0x88c0c94727808a) (w 0xd8423e421b8436 0x1cae1e385e28e53 0x13da396c2d906f9 0xd6c1bd44f789fe)) (q (w 0x1cbe1a8837689ff 0x38a279c50709e5 0x19c37740e380ce 0x43407080df00ca) (w 0xbf2032c1190216 0x139c17a4067870e 0x996132829681c3 0x69c0f2803302ed))) (q (q (w 0x17cc24585ec834f 0x18e41f0863483cb 0x139e01783a4870f 0x19d2283c4870ced) (w 0xad41be4731890e 0x1cd61ac830c8e67 0x1ea39bc4870c71 0x90c120473980d6)) (q (w 0x90e1ac86888483 0x142e28581b30a79 0x147628e81b30ce1 0x1cee28a81b30c71) (w 0x144a39ec3270c55 0x16b2289c6290366 0x8740c9473f890a 0x137425a4741844a)))) (q (q (q (w 0x13761c1846a896b 0x11f2360c4330d81 0xfe422d81dd0456 0x11ac206839087f3) (w 0x124424586788e87 0x11fc20384808e8b 0x69e0a781a688ff 0x7020bcc14f02f1)) (q (w 0xf5423341c182a2 0xa3612f828c88cf 0xa2a1f4c3d107d1 0x53c0bb428b84be) (w 0x5de1e783dc829f 0x1a7a0b2c14d02c9 0x5140ad43dd888e 0x120620c86b482b7))) (q (q (w 0x1362189c0cf0625 0x10b437144d9883a 0x1b8e21687068d6b 0x1b9a383c4270e85) (w 0xfcc1fc46e7855a 0x12660a2849887f3 0x1fa000c4a10001 0x12ac03f44a18952)) (q (w 0x61e262818680ff 0x12821ffc50107fd 0x14141ff44a18a0a 0x12a627884b087ff) (w 0x1fa255c4f10965 0x140c25c407f89e2 0x61e27d81868963 0x52000c4ef0001))))) (q (q (q (q (w 0x98400a42a98552 0x97612e801484c3 0x52259c5830029 0x94c00a44b98c16) (w 0x97e12f801484a7 0x52131c2630029 0xab400a42a5854a 0x13162db8014855b)) (q (w 0x52277c5f70029 0x185c00a44f18bf6 0x140630d801489f7 0x52281c60f0029) (w 0x178400a45058bfe 0x16de30380148b07 0x52297c52f0029 0x173400a45e18c06))) (q (q (w 0x144628880148b9b 0xaba00ac5530029 0x161c15740138026 0x2600482ae8aa7) (w 0x154a007c00f055d 0x50c25942af8b42 0x12e62cf84b88967 0x98a129c58504a5)) (q (w 0x15e4262426382a6 0x13be2c584ee898b 0x13ea278c58f09e1 0x16c428044fb8b5a) (w 0x140e2d285028a03 0x160a282c5930a09 0x166c2db45538b02 0x14be292852e8b03)))) (q (q (q (w 0x17322c1c5970bc1 0x143428845878afa 0x562a480148a1b 0x184a288c4070dcd) (w 0x19a4004800f0026 0xd4c1ae800e8a93 0x167e11986828b37 0x168618d83250c39)) (q (w 0x1a408580e30219 0x1c443414069821a 0x5c437740e38376 0x117c23e410d82d6) (w 0x6dc0da819282d7 0x16de059849c82e3 0x5aa2e6c40f0621 0x5aa2f0c44d06d6))) (q (q (w 0xae403145f7889a 0xe660b783988573 0x17ee04d80ab04a5 0x19fa2ffc27d052d) (w 0x5b40ef460384f2 0x24007850082db 0x13c03e46078cda 0x12439c407d80b6)) (q (w 0x16de05c85b68c17 0x42a307c0b503b9 0x182c30944b5896a 0x34c391407d80fa) (w 0x185e143800e8c17 0x186e0a3814502fd 0x11ba373c04502fd 0x10ac11081d50822))))))) (q (q (q (q (q (q (w 0x16ac34d85ae83ab 0x185434d86188ddf 0x1c8e13f83a08e23 0x60239cc2e90d55) (w 0x77a3a1c4af097e 0x4c12f4747816a 0x2400785048e93 0x1f23a5c6470026)) (q (w 0x182c187407d824a 0x8fc23f412588a6 0x1d360b7817e8c17 0xc323a7c4610a91) (w 0x3523a8c0b104e6 0x13e23a9c30b006a 0x4c3034755894a 0xdac2b446078cda))) (q (q (w 0x12a406c47578c32 0x9e414087488eb3 0x1d6e21f83988e93 0x1994009800f0a05) (w 0x1d7e04d825e8ebb 0xe941d081a9029d 0xa7400e82948ec3 0xbf604d82fc803b)) (q (w 0x1ba43b1c1ab07d1 0x1d4c34447658bee 0xa04069830c8d13 0x1d9e17882608ea7) (w 0x15ba3b4c44308b1 0x5cc0ef476b816a 0x131c26180010b6e 0x1dbe1b1830a8edb)))) (q (q (q (w 0xa2a3b6c43f0ed9 0x170a1cec39d058e 0xb4c1bd4771892a 0x11ea3bac35f0ee7) (w 0xa323bbc44307d2 0x113c3824779858a 0x1df624585c28ef7 0x139a3bfc0c50d5d)) (q (w 0x125c2e144e7805a 0x12c13047818b8a 0xc3c162828a8f07 0x1004204838e8f0b) (w 0x1dc63b885be8f0f 0x1e261df8381093d 0xbe23c5c2e90621 0x89c11d478d84d6))) (q (q (w 0x1e4617482f68f1f 0x42a3c9c44302d5 0xb4c1b940f981f2 0x76a3cac3570217) (w 0x10520edc1470292 0xc3a3cbc4210702 0x111c1a18345010e 0xddc19786008f33)) (q (w 0xbdc01282fa8f37 0x17e43cfc4230f3b 0xc3c06a810f0f36 0x7fc296879904a6) (w 0x43e2238343068a 0x172a3ccc3c708b1 0x4fc1bb479b83ea 0x1e8e1a183768f43))))) (q (q (q (q (w 0x94a3d2c31d0bf1 0x1e7c17d87a78106 0x14b23d4c3450846 0xc9c29647ab83fe) (w 0x1e8418b86008f5b 0x1ea42fc831d0a5a 0x43e1a1810f0bfa 0x1e9a3d4c4970c19)) (q (w 0x10b417d47a78146 0x18023d8c7a70f5f 0x43c30887a90f42 0x124430647b38686) (w 0x10c417d47b58c2a 0xd1419a85f90bf6 0x4c404380d48bf7 0xd0c1a283770486))) (q (q (w 0x1ee619485fc8f6f 0x18643d9852d0f6e 0x1ede0878611090a 0x11ba3ddc3350bf1) (w 0x9405647bd884e 0xd1417d82f70106 0x17e4214846f044e 0xd1c3db8615066a)) (q (w 0x18443d9852d0bf6 0x9b417c4025821e 0x2d42b445fb814e 0x113423e83f9047e) (w 0x18021fcc45d0c32 0x184401287b38f52 0x9ec1d04025821e 0x452087c44b07c6)))) (q (q (q (w 0x12d4276407180e2 0xe8617487b084f7 0x3b400480610201 0x3b2030c60904a6) (w 0xdda080c135025a 0xb6400444b586b6 0x3141ad868d06ea 0x1ec61ab877286eb)) (q (w 0xdd4076809d00c1 0x1863d8860904a6 0x96412b827b060d 0xdd6213846a84f7) (w 0x94a3dbc35d08fd 0x4523dfc0130012 0x722161c37b0586 0x4fc3d947c18126))) (q (q (w 0x1f1622883108f87 0x1eba3e3c19b02c9 0x114435547c985d2 0x96c12b83988d57) (w 0x1f2e1ac83768733 0x4a3e6c22708dd 0x17d403087b10e5a 0x182419683310c02)) (q (w 0x1f0c1d085f9004a 0x94c169801280c3 0x99c136813f06fa 0x17d430087a705f2) (w 0xc6c19283210bf2 0x9403085fd0c12 0x1c61af807080c3 0x109c22f822508d9)))))) (q (q (q (q (q (w 0x11f433e83a187b6 0x186422f844d06b2 0x1834248848b0c2a 0x18242c287a90c02) (w 0x186030852d0f72 0xdac077820908dd 0xe843c7867d0bee 0x10b4304858508be)) (q (w 0x20c05382528bef 0x1ee61e385f48f4f 0xdf41af82b50011 0x3cc129860906ee) (w 0x8417f47c388c6 0x17e23d3c7a7020e 0x1f0c30087a7065e 0x103c23180f3024e))) (q (q (w 0x94c20f847108de 0x940ff852d044e 0xdea3d3c0610c22 0x83423747c385ae) (w 0x943d380f10412 0x1e9e0308611083e 0x1f3e18782c50621 0x11ba3e8c447061d)) (q (w 0xf6423847d3883e 0x7fc191852c8fab 0x14b417d87a48faf 0x17e23ecc41f03fe) (w 0x14b419787db8d7a 0x1abc300841f03fe 0x3bc3ec85fd080e 0x20c23180870112)))) (q (q (q (w 0x183e0dd860e8fb3 0x134c1ff841d0fb5 0x9640ff852d0c1e 0x1f6e0dd841f04b6) (w 0xc1c27684a50d05 0x1f6c2fe80bf069e 0x1f6407285690466 0x186421d81f50b96)) (q (w 0x95c3e9845b08be 0x16d2072c08304b2 0x3840e447d98792 0x95412c841d0126) (w 0x1f6e20f86bc81c3 0x1e943eec41f05f5 0x3861a580e08f4b 0x180407087db0bf1))) (q (q (w 0x1e942fe84470d5e 0x154407785cb0376 0x7fc29682270442 0x21c072820f0412) (w 0x177c3d380830112 0x960308611004a 0x185430084950c19 0xa843024083804a)) (q (w 0x3861b387d08113 0x39621f83b50731 0x3be06a811108f9 0x446106820b08f9) (w 0x18641a5c4870c19 0x1840ff86108aa3 0x8cc1a7827a8d5f 0x18141df86d884f7))))) (q (q (q (q (w 0x106c1ff84f50732 0x7d42da85cb0376 0x108412d825903fa 0x1b6621d861508ba) (w 0x18523d2c3bf08b1 0x1f6e01287a78696 0x3ba3efc2330c1d 0x21e1218359010e)) (q (w 0x17e4043831d0bf9 0x116420184050846 0x186422186af0a5a 0x18430880830fb6) (w 0x3be1df8604810f 0xfe23dcc3270f71 0x13d425283ff08b6 0xf242da839909f2))) (q (q (w 0xeac12d8259087e 0x106c3dc85fd06b2 0x14b42e581bb0c2a 0xefc30283f98bbe) (w 0x18643578025010e 0x18430880830fb6 0x96030861103ea 0x3ca030c12f06f5)) (q (w 0x103c177847d047e 0x33c34440838222 0x2c1ac80830486 0x20e06b8447004a) (w 0xd61858035061d 0x20e04187a70c31 0x18041e383390be9 0x4041bb40838106)))) (q (q (q (w 0xa042fa832b0c02 0x2c01a830d05de 0x21e2fc80c7088e 0x1802088c3590aa1) (w 0xf1c2fa81110656 0x21e30a85f9010e 0x3b4084834b0ead 0xd41a182fb0142)) (q (w 0x14b4043842305d2 0x9400586150106 0x1b740074083888e 0x107c0638311050e) (w 0x111c17480350686 0xd6c37e8568810f 0xce42fb86010c32 0xe640b784f9094a))) (q (q (w 0x177c30283c90b6a 0x111c01a83430756 0x14b417483c70bea 0x18240128083010e) (w 0xccc2964083877e 0x17d400583770202 0xcac300803505de 0x21e22383c70bea)) (q (w 0x18642b486fd0f55 0x4260b7835906b6 0x18040ff832f0a59 0x13e425280870212) (w 0xf241d585b50732 0x20c2fc83bf0c0a 0xd2041c0250bbe 0x16d2043c44705d2)))))))) (q (q (q (q (q (q (q (w 0x804296410983fa 0x4be22384ea8223 0x107c100c44708b1 0x20e041812e8487) (w 0x3a097c2bf001d 0xc4418682bf05de 0xcc223829d0d8a 0x1014100402d805a)) (q (w 0xe041d280330622 0x18141df8289088e 0x942ef8083087e 0x111421087a48107) (w 0xcae0fc87ac850f 0x11c2094c12906ed 0x3c07883d90412 0x1b34050835f0686))) (q (q (w 0x2ec05f852d0ad2 0xe6427c84a503be 0x18241e485b502de 0x172c0dd84410016) (w 0x18341d786010656 0xd0c366434b8c0a 0x3f407880eb015a 0x1164203846f0412)) (q (w 0x107c001800b0696 0x116207ec6010656 0x12dc17c840b0706 0x107c07e832b8fba) (w 0x3f418c85f881fb 0xddc1b0855081fb 0xd2e193852d025a 0x63c106820b0eed)))) (q (q (q (w 0xd0c15f80f306de 0x63e005837706fa 0xa9c1a182e106e5 0x4f6080813d0556) (w 0x82e1a1813b01d9 0xd2c0c7813d0f59 0x2c14780fd0c2a 0x11f207ec5fd0c02)) (q (w 0x110c09ec4790ec6 0x83413d8618841b 0xb64169800f068e 0x63c08b820b06e6) (w 0x110400580dd0c12 0x2fc07e85f50c02 0x3a06ec5fd0ad2 0x4c43ba872d0f46))) (q (q (w 0x3f42fa80dd0c12 0x9404182870c02 0x1f5c2fe40dd8bbe 0x722041c0dd0106) (w 0x10b42b540dd8116 0xba421486b081fb 0x118c1a380f0831f 0x10a405082fa8417)) (q (w 0x1ea4308420d85d2 0xd1417d427b8106 0xd2e0988376868b 0x82407880eb0686) (w 0x9ec300842908de 0x3c6012800b0416 0x1844078831b0bf1 0xc6c30840f18106))))) (q (q (q (q (w 0xadc09744b78106 0x103c235837d06ee 0x2841a282fb05f2 0x4d425b85f90852) (w 0x180407880250c12 0x103c23740f184f6 0x3c4194852c825f 0x185a078c0830c22)) (q (w 0x33c1bc8315056a 0x118c1a380f306b6 0xd160058407081e 0xd1e23784290f75) (w 0x4ec1138471068a 0x3b21a2c52d0c12 0xd1a076c34306b6 0x82c1a580eb0412))) (q (q (w 0x14b41a2800b01da 0x20c30880f10bfa 0x3ae13d8601004a 0x3b6203840f0069) (w 0x824105c73308e1 0xd5c08080f3001e 0x2c304834306b6 0x3c42fe80eb0f42)) (q (w 0x9613d8601004a 0x1ed2075c1bb0391 0x960418611004a 0x1e32041c269052d) (w 0x3c3df40a5814a 0xbb407e40f18c12 0x1244245871081e7 0xd5c07841018c1a)))) (q (q (q (w 0x10a43c7420986a2 0xd4c232834884f7 0xafc160847e8687 0xd1e01a825e868b) (w 0x94a1a5c26b0529 0x31c06184010f3a 0x17f4174830d0616 0x17d419e83250a5a)) (q (w 0xdcc15f82d3057a 0x2fc370859e84a7 0x15a430c85fd06f3 0xd341af835d06ae) (w 0x10d412c825704a6 0x95c1bc42538b96 0x3c225bc43504b2 0x94c09683550e5a))) (q (q (w 0xc942fa85df0202 0x1cb22a8c3290a5a 0xd4c078856b827e 0x15442b484b70c32) (w 0xc9419485f50a5a 0x177c08082530b96 0x10a436e44b7869a 0x186407884850c2a)) (q (w 0x17f4174835906a2 0x177c0808253096e 0xbdc207846a896f 0x10a415982b50aa3) (w 0x3c417586d08b3f 0x12dc1b987b50b3e 0x177c080802504a6 0x134c11981dc84a7)))))) (q (q (q (q (q (w 0xc3c1ff85690162 0x1864203845b0efe 0x96417783430692 0x6ec21a802504b6) (w 0x177c08085cb0832 0xcd4296831b0bfa 0x3c2080c2530bf2 0xcc42fa81010216)) (q (w 0x17f410482530bf2 0x40612985f90636 0xdf225bc051052d 0xcd429685f7827e) (w 0xcc42fa810105b2 0x1842080c2530bf2 0x422129c1010e26 0x96c12b83950762))) (q (q (w 0x94c30285df087e 0x14b2084c1010c22 0x5bc0ef81ff0176 0x13e425281fd0b6a) (w 0x177c21f81bb0212 0x108422c84470bfa 0x18141f081010c22 0x404308879b04a6)) (q (w 0x42422186188213 0x404308842108b2 0x1861b080608213 0x1d1c22f87290ad1) (w 0x8ac0ff852d07f2 0xe6427c84a50dea 0x6ec221843f02de 0x4241d581f50b96)))) (q (q (q (w 0x1f642ef81010c22 0x40430881090c32 0x4041e4861084a7 0x13fc2fe43998212) (w 0x14b42b480bb0262 0x1bd40ef81ff0466 0x6ec1cc85b502de 0x13e425281010c22)) (q (w 0xeac12983e1072a 0x177c21f82570212 0x404308879b04b6 0x404308810901de) (w 0x18641bc856881df 0x96412b835306aa 0x3bc3064109869a 0xbbc288834881df))) (q (q (w 0xc9c19985fd0bf2 0xd2129c0250b0a 0xc9c2fe425b85de 0x14b2129c25304b6) (w 0x1e642fa82530f42 0x222129c1010c22 0x1b3c0c080e502ce 0xa4427084df0982)) (q (w 0xeec044c1b30086 0xaf430685f50a1e 0x95c07882d305ae 0x94c0b3c2d104aa) (w 0x177c080861101de 0x18341d886d884a7 0x110c22286190c0a 0x11a408086110bbe))))) (q (q (q (q (w 0x100c202834886f3 0x177c0b3837904a6 0x3bc0808611004a 0x17d4044850e82cf) (w 0xb4c16b82bd0c1a 0xb4412a825701e2 0x94e127846e8113 0xeac1bb808908c2)) (q (w 0x107c07785df08b2 0x40430881670c2a 0x39427e83ea8113 0x143c1dd81b307c2) (w 0xb4c16b860d0bea 0x11ac1a483d701e2 0x107c16880250bbe 0x186430281010c22))) (q (q (w 0x101c2058443088a 0x18440b386150112 0x1e5a044c0ef0202 0x5bc0dc8605088a) (w 0x13b425281d903ba 0x15a405f8233060e 0xd4c1a083550c32 0x17f40788441067e)) (q (w 0x2241a68209057e 0x18442ef825904ae 0x172a044c0ef0202 0x42622081f70212) (w 0x18440b3c3c909d5 0x6e604485b50202 0x111c2fe83270221 0xb4c1a480f08223)))) (q (q (q (w 0x3bc01281110bea 0x102c20380890b6a 0x9608086110372 0x9415f810901e1) (w 0x16d40dc84470bfa 0x40430885df0112 0x1e24302402581de 0xa4426f86cf01ca)) (q (w 0x22612a82570086 0x222072c11102cd 0x177c07285b50776 0xacc16881010c22) (w 0x183416c85f5056a 0x3bc01282dd0a1e 0x17d419c87aa804b 0x2260128601078e))) (q (q (w 0x39601287d70c01 0x22407282010bf9 0xb43b040898842 0xbc4355402d8542) (w 0x9fc223802c81cb 0xc2a016c3810786 0x943d940ef8516 0x1e42012c0890c22)) (q (w 0xbbc187408984d6 0x40622f872481e3 0x104c1c787c70715 0x25c0794109880a) (w 0x44621482f681e7 0x11e20b3c3df0e09 0x6640b241b986b2 0x2400984f08333))))))) (q (q (q (q (q (q (w 0x1d9a0eec637001e 0x1144186830f0512 0xb1c017828c83ef 0x1ce2104c295053e) (w 0x9c0b2425588a2 0x3c009852e804f 0x3a12bc53b0012 0x1dea12cc2d305b2)) (q (w 0x81c0c942918482 0x81e237846b033e 0xb4633280090eb9 0x1dba044c42d0111) (w 0x56a19fc44d05de 0x425880c102da 0xfa2000c4c70986 0x1622060c1ad059e))) (q (q (w 0x13cc1cb415b878e 0x6b61f0839682db 0xb3e0a281470dcd 0x169c1a0c4910b45) (w 0xde624b85a28693 0x122c2d143958b4e 0x169a1ebc5af0733 0xee42d143eb8732)) (q (w 0xfe61a085aa8773 0x166c00980090965 0x135427b83968963 0x3c00984b28983) (w 0xedc2d144c78012 0x11a41cc86ee876f 0xe640fa85a68733 0x137e1dd85a28733)))) (q (q (q (w 0x1652270c0bb03bd 0x8ac2f0437986f2 0x51c3a381db0ac2 0x104c35a41db8292) (w 0x112e225870489d7 0x186a279c3810e45 0x166402283e102da 0x51c1e483bf0aee)) (q (w 0x138227cc3ab0296 0x6b227ec149028e 0xfe2287c14b028e 0xe660fa85a70732) (w 0x2840e682170a8d 0x106c0a281490116 0x16220e6c3990af6 0x1b1c0e683f981fa))) (q (q (w 0xc942d341cd8b1a 0xffc17181cd03fe 0x52c1cc857b0836 0xef41fc41cd8292) (w 0x7bc19485a6877b 0x14460e6852307f3 0x162416781fd0aed 0x12fc19485a70dca)) (q (w 0x51c05d81df09aa 0xedc2d3452d8292 0x137c2bb43b783fa 0x1b942d343b7876e) (w 0x4ec1be43bd877a 0x15dc0fe834889bf 0x14b41db8589077a 0x14442bf81cb0116))))) (q (q (q (q (w 0xffc17181cd0a46 0x106c0a581450292 0x1b1c2c683990af6 0x5d414183a48297) (w 0x166435a815f0966 0x104c17685a3075a 0x72a0afc3ab0816 0x5240af80fd0116)) (q (w 0xe642bd841b028a 0x57c0fe85a682bf 0x5d6211876882bf 0x15dc0ba83b90b4d) (w 0xeac22e85af02be 0x57c1db858882bf 0x162425f82ce82bf 0x2ec0ef83c709aa))) (q (q (w 0x7fc0f785230afe 0x5240a383c90aee 0x16bc0ba815f039b 0x52c1a486c708ba) (w 0x13842bf414b8b1a 0x134c0a4814707f2 0x7fc1a4414b8296 0x52e0a5852302bf)) (q (w 0x13f21a4c50f0b31 0x15ec0a284d90d46 0xc7429143a58732 0x169a0a5c14b02be) (w 0x7fc291415f8636 0x148c0ff815e875b 0x7bc2bf43a5874a 0x57e0af83a5076f)))) (q (q (q (w 0x132434084fd0759 0x15fc107808b038a 0x102c224846f05f6 0x15ec0a2869f080e) (w 0x57c2c684290732 0xbfa1d2c14b0b56 0x128c25e43b9881e 0xe941d581cc877b)) (q (w 0xd7c1aa84c6839b 0x16741be83770b3e 0x2fc2b0812b06f2 0x16340a4814703be) (w 0x169c0a585ab02be 0xbea095c523039a 0x22c1078429025e 0x134c3638481038e))) (q (q (w 0x16340a281490256 0x10640a585ab02be 0xe642bd81cd0b4e 0x4be0e683948257) (w 0x1e841bcc2bf06f9 0x16742584395827e 0x5ac16583d906a6 0x1a1c0cf82410522)) (q (w 0x16740a1844f0476 0x7b429141438852 0xfaa095c12b0afe 0x50c2bf419f839a) (w 0x71c264868109fa 0x5140a4823b041e 0x16ac0af858d0852 0x7342d384190296)))))) (q (q (q (q (q (w 0x16bc09583990af6 0x4bc2ca412b833e 0x11041db412b8256 0x4ae09584330b4e) (w 0x4be1cc87030af5 0x108c174808b05f5 0x76a0a1c12b0b22 0x13e425d85af0d02)) (q (w 0x16ac1e38589059e 0x50c0e583ed0836 0x5140a483dd0756 0x15ec2d1812b0b22) (w 0x50e0f7857f0732 0x9fc2bf843b0691 0x5d414d81ef0b5e 0xec2c483c704d6))) (q (q (w 0x5140a3817f059e 0x1b3c09585910b46 0x50c26684bf0992 0xb40f182a08287) (w 0x16242cc825504fe 0x5ec0a183bb0762 0x168c09585910b3a 0x4ac1ee8590805b)) (q (w 0xeb401685770792 0x4ac1008590805b 0xb3c0ad41438842 0x133425f81ff0a46) (w 0x50c1d581fd0aee 0x7fc09785228287 0xb60a1802d0b1a 0x169a072c0c301c9)))) (q (q (q (w 0x1e82097c02d092e 0x122c2d7814386b2 0x4ac2c8812f0b2a 0x4be2d1802d0b4e) (w 0x83c2c6842908dd 0x5140a481c70e06 0x15ec01685a70832 0x1c942ca41458732)) (q (w 0x169c0958591092e 0xf5c22f85a3005a 0xfaa0a3c02d0b4e 0x1a8c0a24149805a) (w 0x5242d7845f03b6 0x16440a3857f086a 0x169c09785230256 0x169c1a085ab005a))) (q (q (w 0x129c264402d805a 0x4be21186bc8257 0x3820a2c2e90fa1 0x10b438540e185d2) (w 0x5262268764828f 0x52e1d18409074d 0x56e2e2804d0c25 0x57e39386ed0a61)) (q (w 0x197a0bac2b708e1 0x19ca0cfc433087a 0x7363a28671090a 0x1d7a0edc4970ce5) (w 0x125c33840ab8156 0xcdc30f41e38926 0xde41bb42418642 0xcc01b830c84ab))))) (q (q (q (q (w 0x114413f8720806f 0xb7416b80088523 0xb3e1ed846a8543 0x432032c02d00c9) (w 0xb424e410d805a 0x1a601680688683 0x61a1a4c02d0985 0xb42db4187805a)) (q (w 0xe66016876c86f3 0x13ca000c02d0001 0xf1c121402d8782 0x2400785828487) (w 0xc3a1d1c6530026 0xc3e1788453019a 0x15121d2c48b0a79 0x16e208fc11b023e))) (q (q (w 0x18ea1d3c5bb0666 0xc321d6c33d0666 0x18c21dbc1f70516 0xf5e2d0861f0662) (w 0xfae13680a305f1 0x9b417c8019052d 0xfb6248866a84db 0x1bd21fcc41f08d9)) (q (w 0x125c1d143ff82de 0x5bc05a81d88867 0xf3c1ea83f88893 0x21c17480ee87f3) (w 0x123c1d1445d888e 0x12060b7818088db 0x6020e3c4cb038d 0x9c1c5449d807e)))) (q (q (q (w 0xf4c1e7818d071a 0x6361748110804f 0xf4e21482e90f39 0xf441ea844d0371) (w 0x6f40df810c8373 0x9e2108026821b 0x107c1ea83cf08d5 0x7f401341bd8cd6)) (q (w 0x5540c1402783ea 0xf1c1938626837f 0xa2a0dcc1b90c8e 0x6e432940318062) (w 0x9241fc866b092a 0xf441ea866d08f6 0x9e332802708ae 0x199401384870379))) (q (q (w 0xd22013c1ff0a76 0x8c0b241b986f2 0xf3c1ea8374837b 0xb6228802c86eb) (w 0x19a4332837507d9 0x29c3844027804e 0xf3e1fb839686eb 0x136a1e8c03f0305)) (q (w 0x175a0c3c219030e 0x122c32a42198916 0x6ec0ab849887ab 0x6c40d7834887db) (w 0xfde213823a8693 0x9c29285410e82 0x115e0f6853c87f3 0x6661c8801f0331))))))))) (q (q (q (q (q (q (q (q (w 0x1266227823902d5 0x84e0ab82130389 0x1fa251c16f0735 0xe2a03fc0df017a) (w 0x9c33e40bd881a 0x64e013819281bf 0x87a11ac0270469 0x9c378421f804e)) (q (w 0x86e013821a894f 0x22258c0270e81 0x9c0b84009804e 0x3e013800e82e3) (w 0x166a009c0270025 0x9c3a444b3804e 0x81e01382068987 0xa8212cc02704b1))) (q (q (w 0xf042534027804e 0x4c429042a18702 0x1952263c6990a6e 0x124429e44cb8922) (w 0x1386004858689b7 0x24009800f0b01 0x136e26d854089e7 0x1386009800f09c1)) (q (w 0x1c006849109f5 0x125c2eb44f98022 0x2400984c489fb 0x147c0498528898b) (w 0x1bc03b450f8a9a 0x25404e858280df 0x14461638478812b 0x1962291c28d058a)))) (q (q (q (w 0x30423f452d8996 0x131600784c48a77 0x14fa2a2c48b0c51 0x1522047c55f011e) (w 0x152216bc2d705ba 0xf6c0c9454786ca 0x15361f384828327 0x19ba0d5c1ab040d)) (q (w 0x158633b8207891e 0x15a61a9835d0a91 0x151a2bbc4950cdd 0x121c314454786da) (w 0x121c32a457b8c5a 0x1be42ea457f8cb2 0x45406084828b03 0x45616c85488183))) (q (q (w 0x195a2c2c17b0d59 0xd4c2a44589892a 0x10f422085ea8b1b 0x4a61b081288b23) (w 0x165632b872d0c55 0x16663ba83550a91 0x166e32b86cd0a7d 0x18ac2cd85950b31)) (q (w 0x4b632b853f025a 0x11aa07cc0fb01f1 0x109c1ec8269017a 0x3ee0ca8186817b) (w 0x7220c3c20f0475 0x6ac23e45998d72 0x5641f641ab88f2 0x166e0f7852a87db))))) (q (q (q (q (w 0x166a2cec48f0c51 0xe8406f459b83fe 0x7222d1c47d0b43 0xf1c3b44187830e) (w 0x11ec165816a8b4f 0x117c3e9416b88be 0x16ae0fa852888f7 0x17ca1e1c3c308b1)) (q (w 0x107c3e645af83de 0x16de1ec846a8b6b 0x1baa2e5c3b10a79 0x7fc29c45df83fe) (w 0x7fc2e586ac8bc3 0x65c0b245cb88aa 0xf94258823a8bd7 0xe861d080df0896))) (q (q (w 0x168425883e50895 0x17d62b086568897 0x77a2fcc1f30bb1 0xfc61f883ef0982) (w 0x13ba103c2070cad 0x13060098009001e 0x1bca161c35f0585 0x11141e1435f84d2)) (q (w 0x11c423181928787 0xe420c9c21f08de 0x16542c6421f832e 0x1d3a231c37704aa) (w 0x4d42ca846f04aa 0xae209ac6570a7e 0x10843cc40218042 0x3ae20c80ea8573)))) (q (q (q (w 0x12022c6c4270b6d 0x10fc1ff44818766 0x165621f84a287ff 0x64a03fc2e700fd) (w 0x10fc1f84193884e 0x1a608c806885cf 0xf0a000c4410001 0xed432e4119883e)) (q (w 0x1a943b443f18776 0x107c36a46018a86 0x181636381c9041e 0x1802304c1ff0a6d) (w 0x107c18c831d03fe 0x18360ff85308c03 0x13d40ef83050b29 0xf84302816f09a6))) (q (q (w 0x6ec35285cb0a7a 0x46429c81ef0a56 0x1c3c2938531083a 0xc6418e830305e6) (w 0xc160ff86010872 0x10e60ec87550b29 0x1ab2182c1f50609 0xc16182817b063a)) (q (w 0x79e203841103cd 0x104616c82d30011 0xbd402982df04c9 0x7b429f40538a36) (w 0x14a132c305063a 0x4d42af80f900ca 0x55c0ac8273084e 0x12ac11481cb060e)))))) (q (q (q (q (q (w 0x134c26b86c709ca 0x2fc0718683041e 0x9942f781bb0466 0x184433382e5083a) (w 0x1b042e2862b0a7e 0x195c0968573069e 0x19dc18c831d062e 0xc7429f85f9060a)) (q (w 0xd743b94053860a 0x3e6231865680cb 0xc7429f8053027e 0xc1418c83170cae) (w 0x14da029c31d0b0a 0x7fc096c31d062e 0x99418b865684cb 0xdb4123854c84cb))) (q (q (w 0xae420385b4848f 0x143a172c1ff0a62 0xc6418e82e503fe 0x70c2d542e580a6) (w 0x7e618e82e503f2 0xb960fc831d0a7d 0x157c18c82270269 0xdc402985d90126)) (q (w 0xb9406b842704ca 0x14e17281f303f2 0xb4209ac35506ed 0xc6c02941f986a6) (w 0x46608c863a84cb 0x1b0a172c2eb0a91 0x5aa17ac09905da 0x8c17c43058472)))) (q (q (q (w 0x41a1a7c2710dc6 0xbda1b6c05b014e 0x2640814463856e 0x1116222869e8207) (w 0x9541be859f04ad 0xdc429084c7026a 0x1396194873c898f 0xabc007801304b9)) (q (w 0x1882287c27104de 0x55c000454d84d6 0x60eb80250376 0x1bd205bc0bb016d) (w 0x160a118c23102d2 0x14622c2c0970146 0x1ac03c45ab8366 0x1b6036807680f3))) (q (q (w 0x1de15982c1001d 0xabc130825d0221 0xc122e5c0090026 0x12c2ff4305889e) (w 0x3f405186130bf3 0x9ac1a2816b0816 0xbac00745ff81e6 0x1a1c17b861307b2)) (q (w 0x9ac07985ff07d6 0x19bc24786770b42 0x10a429f85a90c56 0xfae18f83210646) (w 0x7fc2a186a50d91 0x18060ff853c8bff 0xfac18f85df0bfd 0x150a1f5c3230642))))) (q (q (q (q (w 0x123c2ee45df83fe 0xbac17b45ff8bae 0x5aa30ac4290c0b 0x123c33b46178b42) (w 0x158424681da8c33 0x158604b850283b7 0x18aa30dc44b07ed 0x1482020c51b0082)) (q (w 0xbfa313c0bf0176 0x240078261015a 0xf6428782af0026 0x10a43e646378852) (w 0x194e00980ac8c8f 0x194a332c3250c41 0x103c17b46538012 0xe440de82fe8cd3))) (q (q (w 0x8f611e87b6837b 0xbfe19483250a61 0xe8c192854d0c29 0x153632d868707b2) (w 0x9ac07e85f90b09 0xca419285370c42 0x15340b583450816 0x122c32d85970b42)) (q (w 0xd161f586570caa 0x1e841a984b30b95 0x150a259c68707b2 0x11c03643a5874a) (w 0x5c4036c2ad008f 0x87425882e1012e 0x51c3ce82fb0042 0x18542378647059e)))) (q (q (q (w 0xb442a6c46105d6 0xdf42cf84290b4a 0x153430345cb827e 0x167c2e5848b0b62) (w 0x1536214813f06fa 0x150a2e5c3290a79 0x172e2e5848b0652 0xf9c11e454d8a9a)) (q (w 0x8f419483f8847b 0xbfa1f3c469072a 0x12cc31b82eb028e 0xfe6343827b0d36) (w 0x1532259c48b0b61 0x172a1fcc34507f2 0xd141fc839507ce 0xfe6175814687cf))) (q (q (w 0xb922a6c0810159 0xdca172c1470216 0x11c12e45cb85b2 0x12c40108097036a) (w 0xb3c32382fb0f3a 0x1184175861508de 0xdf42cf82e10a92 0x16a4214813f072a)) (q (w 0x84272853e8043 0x2b2010c3e7068a 0xafc162839504da 0x138c1ec82e50a92) (w 0x103c176846b0c8e 0x1e340a3826b0c2a 0xf9c1a284290042 0x188419386088043))))))) (q (q (q (q (q (q (w 0x372023c3eb0042 0x10a423782fb041e 0x74c0fe816481bb 0x127c07e802307b6) (w 0x1164204840b0f0e 0x10a4023826b078e 0x103c08840478042 0xb3e203869e857f)) (q (w 0x82172c4290655 0xc9c293432b83fe 0xb9c07143458b72 0xf840b780bf0466) (w 0x14ac29c84c70a86 0x83c3b481ef0a7a 0x10a434f840708de 0xf9e193862e87b7))) (q (q (w 0x3721f5c3270c51 0x77c17384d30d8e 0x3760dd816f07c2 0x374263c3270c45) (w 0x102c20383e707d6 0xf9e19385e281bb 0x16441ed80b701ba 0x10a434f876903de)) (q (w 0x3761938528816f 0xd541a280b70b9e 0x2b41bb82550026 0x16d41a7824f07b2) (w 0x101c204846f08d6 0xb9404582870d3e 0x137430a40b78852 0xafa1a2c42908c2)))) (q (q (q (w 0x10a4238846f0706 0x9542cf8652857f 0xafc113824f06fa 0x2de17280b7068a) (w 0x10a428786370aa1 0xd561578260869f 0xdd4207858d001e 0x143c1a7811105ea)) (q (w 0x11c19580b685eb 0xafc16740478042 0x11a05bc42908de 0xb9405b81d103fa) (w 0xec431140478042 0x17020e8c3f10c52 0x7442e185b9075e 0xeac22281fd057f))) (q (q (w 0xae2023c021008e 0x8402381470816 0x7fc19385328043 0x125c31c404784ca) (w 0xb960ff8532859f 0x1b2431f848f0c71 0x11ac1ec81dc8657 0xd3e182849906a6)) (q (w 0xc0c13283d70c75 0x11c30e43758042 0x11e132802106ea 0x7721bac2870c69) (w 0x7f431d43db86a6 0xb3e167863287d7 0x8431d83c70655 0x18cc167804704ca))))) (q (q (q (q (w 0x1e82167c02104ca 0x19409f872d07b6 0xca4299432b827e 0x11c245863f0656) (w 0x841328639059e 0x134c36385988657 0x6ec173808d03be 0x174405d83870aae)) (q (w 0xec4299863f0b6a 0x1b2420381f502de 0xf1c15c863503fe 0x1104195863b0232) (w 0x99431c85bb008e 0xd3a023c4270042 0x18ec245863f08be 0x109c02385e503de))) (q (q (w 0xb3c01082650c72 0x11c19583ea808f 0x1992010c2650042 0x19a423740478642) (w 0x158208cc26b0852 0xf2c14f42cf8146 0x1ad202ac26b00aa 0x2413042e78796)) (q (w 0x6f610f81bc8657 0x59210fc0a30211 0xd740fc401f803e 0xd3e0d983d083f3) (w 0xe1e32b831f0c55 0x6a41cf82c707d1 0x11fc20781e7062a 0xc2a0d4c44f08fa)))) (q (q (q (w 0x1c9420781e786b2 0x108c1e1431588a6 0xf0e174830a873f 0xdda1e8c4050615) (w 0x143c17b43db8276 0xbe410f82f687d3 0xfae21d87de843f 0xfc62008409094d)) (q (w 0x51c15382ab05c1 0x11843de42a785d6 0x11161bb843b849e 0x14c2227c0350515) (w 0x18c224cc3350662 0x54c20a44dd8042 0xd44222415182a2 0x174413285d28aa3))) (q (q (w 0x192c02986b68ac3 0x192c19a853480a7 0x187c16f82a68b33 0x1664318833d06fa) (w 0x7b40f785350c96 0xa9e010843b0aa2 0xc2a21dc2c504d9 0x2b4361459984f2)) (q (w 0xaba2dac2e907a6 0x89c09d817504aa 0x164c2c7818d0b6a 0x122c31c45b58022) (w 0x182612784708bf3 0x89400f461587b2 0xf6415d84710e0e 0x18fa00fc2d904d2)))))) (q (q (q (q (q (w 0x17e608082258bf2 0x18c42fc81ef0c75 0xd5c17a45f98042 0x192c17483d3024a) (w 0xf0c1878346824b 0xba41e982f506ae 0x122c324434788a6 0x49418286378c9e)) (q (w 0x496153834703de 0x11c4206840f0379 0x143c3a583d908d6 0x109c2fc8347024a) (w 0x8415381e90b6a 0xeb4315412583d6 0xc161798335037b 0x99419a81ef0c95))) (q (q (w 0xd1e09282650a6a 0x7a2ccc3570b31 0xa9c3ca85490386 0x7bc0f58125060a) (w 0x7a42ec401f868e 0x152200fc1ef003e 0xeec31580bd0f2a 0x2f61d585c50cde)) (q (w 0x7e0f7801f0a7d 0x492153c5450c5d 0x7c1d2801f066a 0x77200fc3470202) (w 0x7a080c74b04ca 0x104c1d4401f83da 0xa9a092c4510616 0x3c14542a78662)))) (q (q (q (w 0x7942f74347857a 0x60c20c81c68753 0x1c1c0ff81550c76 0x83c31c873b0776) (w 0xad415980430376 0x14542e885e50416 0x7c30e81dd0b76 0xddc1a882550bee)) (q (w 0x7fc05e41c7827e 0x2f609f837706a2 0x133438384bf037d 0x157c0d980930392) (w 0x10c10782270cde 0x18ac10582b50566 0x2f42e285490a36 0x17dc0ff81bb054e))) (q (q (w 0xddc1ac835104aa 0xea40e3841d027e 0xddc1ac81ff003e 0x8642ec40bd827e) (w 0xddc1ac80bd0bba 0x138416e81ff027e 0xddc1a882550bee 0x122c30341bf827e)) (q (w 0x2f416b82dd05a2 0x9541a88359037e 0x7fc09f85f706ee 0x9740c640bd85e6) (w 0x7740078013055e 0xb82013c2dd004e 0xd4401381c70b3e 0x2f42fb837704aa))))) (q (q (q (q (w 0xd5c3e14027827e 0x9e0f98026817b 0xf420dfc4010d25 0x7ec01341c78802) (w 0x1cb42458548804f 0x4fc01387b10aa2 0x1cb430382d103fe 0x4fc01387b10aa2)) (q (w 0x79e22681e68433 0xabc13084c30432 0x1cb4004800f0026 0x4fc01387b10aa2) (w 0x8661ad80d4804f 0x774153c3350a5d 0x77601385510222 0x111c18582190621))) (q (q (w 0x97415481dd0a92 0x15442618027003e 0x8663ca800e83bb 0x3520eec55103ba) (w 0xabc3d8868d0262 0x86413043a9801a 0x9c00f83a903ba 0xac04141dd8aa2)) (q (w 0x1732041c28105b2 0x1aec2354219880e 0xf640dfc219037e 0x1a2041c2810106) (w 0x12ac37d8473032a 0xfac26984d70d8e 0x8cc0ea85870376 0x143400a814d016a)))) (q (q (q (w 0x12e428084f10ac6 0x20c152852f0aa6 0x50409d834d015e 0x1cb416c83730262) (w 0x940ee82b1031e 0x2400ac027003e 0xc06a40698026 0x8424486748107)) (q (w 0x1ce1668072815f 0xfa20cac1ff0bb1 0x98418541d5885a 0xd8c27041dd84be) (w 0x842e9421986ce 0x165c00a85ac8563 0x1c008848d090a 0x10842d3401588ea))) (q (q (w 0xba42148150859b 0x16321d4c44d08be 0x9dc1cd43d188be 0x16a20b9c43f02e6) (w 0x7fc292427783fe 0x165a20cc5a90803 0x1244309446b8926 0xea400a85b08913)) (q (w 0xcb419b84f10b16 0x8428280270b2e 0x149400680070022 0xa2a249c73f002b) (w 0x50c29244ab857a 0x44249850108d6 0x542d6800d000e 0xd4c39682ae88d7)))))))) (q (q (q (q (q (q (q (w 0x16c2157c37706ba 0x162c09f82af090a 0x164c19083250b2e 0x149400a85ad08d6) (w 0xdea00ac52504ee 0x53438a427786b2 0xabe1c6817702a6 0x4400384970c25)) (q (w 0x8427c4321801a 0x5340c582ae86bb 0x1b1c0c3418b82a6 0x3541ce860a830f) (w 0x10040a280d70616 0x1134174800d0022 0x5441558466855f 0xba40c8844708ba))) (q (q (w 0xce419b8418871b 0xf1c210818a8803 0x99410085048317 0x1c00886b50b1e) (w 0x107c0a9814d001a 0x162c0a6c18b078e 0x1c320a9c3210802 0xd44233418b86b2)) (q (w 0xba40a88191071a 0xd641574151888e 0x16d20c8c3dd03de 0x7d40c881510aa2) (w 0x5406b83270a0a 0x54c2cb82f3050e 0x1c0a684ef0842 0xdda0a8c011001a)))) (q (q (q (w 0x4c427f419184a6 0x53419984ee8403 0x4400a81510b1e 0x122400ac00d000e) (w 0x541ae8612829b 0x5460088007001a 0x165c27c8027054d 0x141400a861302a6)) (q (w 0x34008800702a2 0x5342d641538b1e 0x54428281530752 0x12cc0088007001a) (w 0x4400380150c26 0x111c1854007801a 0x462458612801b 0xd6c18881ff01a9))) (q (q (w 0x1c130825f001a 0xaa423681ef088e 0x4400382ad054a 0x14041ac84328023) (w 0xab415282a90022 0x3541884015800e 0x70411b847d06d6 0x105422681f503de)) (q (w 0x1c130825f04c6 0x35c0088501089a 0x54624a84fa829b 0x44280814d08be) (w 0x53420f8150829b 0x361ac800c829b 0xe8c0a681ff04ad 0xaa4130825f001a))))) (q (q (q (q (w 0x140400382a5055a 0x54309414d8022 0x1404226830b029a 0x1c130825f0022) (w 0x1d2c193852e8023 0xa9415682a90022 0xae42604015800e 0x12442a48443002a)) (q (w 0x8427d84870a02 0xa9415480110e96 0x15240ff8007055a 0x1d2c01084fb0922) (w 0xab415282a90022 0x10842534011800e 0xd5c01a4015878e 0x5461a88034829b))) (q (q (w 0x129a0a9c0210ce9 0x6c14c41c18db6 0xe2c0cd82b502ca 0x24008401b894e) (w 0x964009823785a2 0xdf41a9825785b2 0x1e2131c37704aa 0x78433b40798092)) (q (w 0xa6619381ce83c3 0x19c17483270c9d 0x19e14c84230d3e 0x19e40bf841b0779) (w 0x65c331847102de 0x8c0b283bf070a 0x1a7c03383ab0116 0x70c0aa81bb0532)))) (q (q (q (w 0x19e2d785c9008a 0xf1c1358109028d 0x18bc084c78d0046 0x19e2a181c300ce) (w 0x2ec0cbc16f0acd 0x7fc03386768533 0x7f433b40678cee 0x19e31f81e100ce)) (q (w 0xfa20f0c0210c9d 0x10b4174835706a2 0xa9e044863e854b 0x732156c1db0cb5) (w 0xba417b838908e2 0xaf41db42af885a 0x2b42a6800b061a 0xa941bb837301fe))) (q (q (w 0xabc22a82ad0b62 0x19c31f81d30046 0xa943d040ff854e 0x18fc07f83370cb6) (w 0x3fe153862f00ce 0x74e16382cb0619 0x3fe07f87c90c7d 0x1c7a153c0450e99)) (q (w 0xbf2142c451050a 0x840e642ad8862 0x3fc033864f055f 0x3fe17682ac80cf) (w 0x4ec2a8825505e9 0xba436183d30a9a 0x28605082f8855b 0x10c4176809b05f5)))))) (q (q (q (q (q (w 0xb2e1e3834a8137 0xbf626182790011 0x652137c26f05f1 0x9ac00a419588aa) (w 0x102c20484210d62 0xc8604e80da802b 0x5ac19bc36307d1 0x176c22184250f26)) (q (w 0x176c2be85a105d2 0x1a421a5c5db0562 0x16843c9435d88ea 0x15842be83d90432) (w 0x8661ae85db0696 0xb0612682c106f5 0xd2e22384250f31 0x173a10cc2190bfd))) (q (q (w 0xd2e2ed82b10696 0x7dc06780cb03b9 0x33e00180ac8197 0x1f3a0eec2b10bb5) (w 0x154417482f5055a 0x7dc19985d083ef 0x176c1a581dd088e 0x8642ea81950a52)) (q (w 0x866126837683bb 0x372156c35908fe 0x121c0ee40dd832a 0x3b41ce800c832b) (w 0xd2e1ac800d881e 0xd2c09e82c108f9 0x111c21082b90ed2 0xab6156828706b2)))) (q (q (q (w 0x6562ee81950bad 0x1602160c2b90b9d 0xab62ec81dd055a 0x176415680dd0ba5) (w 0xab60d9849c81bb 0x176422180dd0581 0xa2a06ec5d9032a 0x19fa0cac33f04b6)) (q (w 0x111c1e1425b8936 0xaac1a8845c8583 0xd7622686168697 0xa5a1c2c44d0b45) (w 0xb7c03043898096 0x5261ac814880c3 0x18a16fc0510f05 0xa243e24063833a))) (q (q (w 0xbb404c80fc833b 0x514040825e8133 0x33a040c2c1010e 0x86c08240878016) (w 0x4f2067c1b502e2 0x108c17b410588ca 0x6ae22f81aa828b 0xba43cf8081025d)) (q (w 0xa261d68532836b 0xc2c39a82f101a9 0x1e206ac44d06b2 0x66415d407985b6) (w 0x14d404685588333 0x1e00385a48577 0xbde1c786e304b9 0x58c1c6c0110a05))))) (q (q (q (q (w 0x171a0b1c42f05ee 0xcf430f42f78922 0x139432582ff85fe 0x14cc1328534873b) (w 0x16ec13285bc8753 0xef60f1852c876f 0xefe33785890ce9 0xf7632484910c99)) (q (w 0x100631d82650c95 0xaa604b80a30551 0x37a05ec1410179 0x11340c540df800e) (w 0x105614583108317 0x14a073c0e70225 0x11c1c34053883e 0xe1e1a984448227))) (q (q (w 0xd7a1cec0d70739 0x4fc13b435f884e 0x546177815084ef 0x96a065c4510195) (w 0xed4153425b86ce 0x33e09b80ce854f 0x18a210fc42d043d 0x104406542ef8922)) (q (w 0x32e148820106b6 0x8060dd841b0391 0xd6e20d82170d1d 0x30e06180c70b05) (w 0x11441c083c10d51 0x17602e80788833 0x1e622683590069 0xa2a212c2270415)))) (q (q (q (w 0xdcc076830b05b2 0x3b620784070546 0x133a218c0210b8d 0x5bc38c44338eb2) (w 0xa1c338851d0cc2 0x119e0fe85c6888b 0x18b2235c4470571 0xa1c330446d8572)) (q (w 0x113e22781c6890b 0x762028c0510641 0x12d2190c71909a2 0xdc405a85750d2a) (w 0xd2c17483e88913 0x1084222863d017a 0x77c26a84bf0666 0x7d42ed81bb0912))) (q (q (w 0x150414783270c9a 0x5bc21f839303fe 0x11ac316434b88ce 0x7d40ee44458696) (w 0x11b61a5846c88cf 0x18b400a831d0c79 0x11b4222864d0696 0x17c424281ff0a82)) (q (w 0xd2c18d86748697 0x111418b8658888b 0x11941b2847c862f 0x111637f867886cb) (w 0x113a06ec49101b9 0x3742eb444f880a 0x13aa0eec1dd01bb 0x176a084c1450212))))))) (q (q (q (q (q (q (w 0x1762158c2b101ba 0x11b62ea81dd09fa 0xe12082c2ab0209 0x11b415883590afa) (w 0x3742ed85dd08be 0x7742ec85d70916 0xc6164803081bb 0xe543a5859f07b9)) (q (w 0xd0c31b41dd86fa 0x7760ee82eb0f46 0x90612083d70c82 0x77432084970c91) (w 0xe1c032810083bb 0x193432780658e5a 0x19ec32484910916 0x1d2a080c24103ba))) (q (q (w 0x193c1c3872d04aa 0x1924248848b0c9a 0x14d419d839d0c82 0x1d2a080c4550202) (w 0xdf412a82b5070e 0x85c07541dd8d0e 0x8fc224856e81d7 0xee432342418456)) (q (w 0xfdc32742b18852 0xe1c17a42c98916 0x12c411e83350c62 0x122c32785930442) (w 0x190408086cb0a6a 0x19241648649092e 0x7c60f880dc8203 0x372164c10107b9)))) (q (q (q (w 0x53400742218442 0x33c037414d82a2 0x8d4073406f8436 0x372067c171036e) (w 0x31c0ce40e783d2 0x6de0fa80dc833b 0xd2c205826b0221 0xc741ad82b90c72)) (q (w 0x5bc0ef84d30d8e 0x18e20f4c0bb0376 0x7a432e839f063a 0xb420f4c55d0a7a) (w 0xdf412a82d907f2 0x7fc29e831d0c72 0x1dcc168421b8c52 0x11040f4423583f2))) (q (q (w 0xd0e235864883d3 0x41210dc6290436 0xc8c324439f86c6 0x195429e846b0773) (w 0x86e0ff86290436 0x11da08dc11b01b1 0x4ec0f443d7869a 0x19520f4c1fd0b86)) (q (w 0x7bc2f681e90646 0x7fc29e81f501ba 0x18a41a1821b0c52 0x63c3ca82d083d3) (w 0x195431c81cd0aa2 0xca419d83350c92 0x7a4314866f0437 0x1c1ac83848647))))) (q (q (q (q (w 0x180c168434388be 0xd64174839f0b96 0x192432a8639089a 0xc8c194833b066a) (w 0xc8e0f4866f0c52 0xcee0f4833b0cdd 0xd6406a80370831 0x75c003827f0196)) (q (w 0xca4324403781ae 0x19bc19d8655006e 0xde191862903d2 0x86a065c3350c71) (w 0x7a43378629006e 0x7a40f1866e806f 0x9fc1c4838c81ab 0x12c1c6421b81ca))) (q (q (w 0x96a028c05101b6 0x1c16882fd03a6 0x11341b180f083a7 0x3c41e881d281e3) (w 0x354010864903b6 0x18e20e9c62903d2 0x84324818f065a 0x96c1ae82d084b7)) (q (w 0x843248007067e 0x9e4184813c84b7 0x117c0e9825b04fe 0x8432481db089a) (w 0x18a40f4866f01aa 0xb641cf82d081ab 0x73432a8277089a 0x1954013827f04f2)))) (q (q (q (w 0x1cb40fc87a0827b 0x4fc09e8649055e 0xcfc0e6413d8caa 0x18e418d8649004e) (w 0x8d20e9c53d07f2 0x9c0e6827705b2 0x74c09f831b0c92 0x7e632a853d027a)) (q (w 0xa5c17c804b059d 0xe5416882d904ce 0x4f40e981f90c72 0xdc29e80d50caa) (w 0xde31481e90cde 0x195206ac1f301b9 0xdc2f684570676 0x13c02d806e827b))) (q (q (w 0x16e194866e809f 0xfe421686b105a1 0x32c22982e90b32 0x3341c6406f8cde) (w 0x1bc32440cb81a6 0x7b429e85ed00b6 0x18a401b85ed027a 0xcd431e403783d2)) (q (w 0x84080405b8a82 0x336010864080df 0x1962069c57f0cb5 0x40c00841018696) (w 0xb741be401186da 0x155c13285588207 0x74e1a8850e827b 0xa720f9c4230f21)))))) (q (q (q (q (q (w 0x1de14d814b00ee 0x1a120a5c0210a69 0x12542a041f987b2 0x76208801c846b) (w 0xcaa12dc0bb0ed5 0x96616c82d304b2 0x99e14184e70535 0x1da004c00906a9)) (q (w 0x8da015c02b0066 0x40a009c013001e 0xce430e40338272 0x3c0044077865e) (w 0x40e2db80128013 0x12d211bc0070741 0x1bdc32642778262 0x9541a9801284f3))) (q (q (w 0x11fa019c03306ee 0xd64221847d001a 0x71c288844e801b 0x9620e3c3590806) (w 0xfe40a3829f05da 0x111c390429b84d6 0xabe2438100853b 0x1da2167c44d0209)) (q (w 0x71e2218287038e 0x1ab2168c4870b8d 0x16f217ec455064e 0xbf609882fd096a) (w 0x1dd409a872d0989 0x4d609882fd0b72 0x21c136c52304d9 0x4fc09d81f5015a)))) (q (q (q (w 0x103c174808506de 0x172c39686b30816 0xa1c26282d90d62 0xb2a042c423026a) (w 0xb4c1b982d3058a 0x110c1a981048597 0xfe40424105850e 0x121c21840858596)) (q (w 0x7fc0fb82d08597 0xb2c2de844703ea 0xbd20fbc5c30b92 0x8ac00642cb8c2e) (w 0xc9c34085bd0c1e 0x170421f835b0992 0xb460dd85b9050e 0xf6c1ac83270b79))) (q (q (w 0xb2c2e382d10a96 0x7fc35681f501ba 0x7dc2218769020a 0x7bc2d980850b72) (w 0x159422a85790846 0x8640064085826a 0x1ab2006c359038e 0xae40428455074e)) (q (w 0x1e541d341058886 0x116c1eb80ec838f 0x83c0e384c508de 0x1294363850908e6) (w 0x8cc233860f09a6 0x9c2d985510a4e 0x171c20f801f076e 0x2142dd81350aca))))) (q (q (q (q (w 0x4142e483e1086e 0x121c2e182870b82 0x2162e181050b92 0x1dc2082c0210b79) (w 0xcbc2df4135810a 0x71e0ff8527010a 0x16ec0fac50f03e5 0x15e41cf81c706ba)) (q (w 0x111c09a85c7050e 0x2142df85c30bce 0x21609a85c7020a 0xd9c33f82c70dd1) (w 0xcdc0d54105889a 0x16f422682e9020a 0x4d62bc80210852 0x16f20d5c0850f01))) (q (q (w 0x2142e2831b0f96 0x71e2e481ab0b7e 0x16ec09ac13505ed 0x172404285c5038e) (w 0x21419a85c4838f 0x16fc0e3813f0a4e 0x4d42e241ab8356 0x6ac2dd85c9010a)) (q (w 0x9ac10f41358b86 0x2a605480dc8357 0x2142e2877d0269 0x27e04f80dc810b) (w 0x4d615583630329 0x2b20cac7d50025 0x10bc06e40ad8386 0x7de21580dc838f)))) (q (q (w 0x592101c1c30405 0x1a6c06e41658386 0x29605280dc8433 0x37210fc4e301b9) (w 0x70c17a40ab8156 0xb460e1854c8597 0x6a04dc09b01b9 0x70c2f5401b8386)) (q (w 0x3fe07f80dc85b3 0x66206ec16301b9 0x70c04341638386 0x4260e18108810f) (w 0xccc1c30355 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(3,163),(4,981900731069595794),(6,1148554809278390472),(7,119860593524871),(8,527419282152768146927441199217),(9,14631420108),(10,1135044011872657609),(13,41875631349640630957760977750583451701),(14,8560302679977648242821),(15,16980385975),(16,2072663),(18,1491011),(19,139103322169497),(21,70126220915305778919956615),(22,130857387614409),(24,126457260597391),(25,1148541610776305809),(26,1108007568553951367),(27,917576),(28,64987179143083960426365063),(32,9150485859658302169097),(35,123158725075031),(39,497709023515165404981938495621),(40,60754426100887967289737362),(41,139104664338552),(42,959381083329470617),(45,1135023664531472505),(46,61964864567030738534408327),(48,1148541613527785617),(49,918838238302544004),(50,77078356066361485051895968),(51,139649050722388),(52,628950012817080541043446350025),(54,36391186522030295863961056291794813060),(55,16980295801),(56,68009715161149554038136982),(57,1004398385019617423),(59,116561655111705),(60,1148541614467727495),(62,5030552625516973389041000359534712),(63,129660504112334830194294803),(64,75263823593770421912248452),(65,6715326495144419672197),(66,1376296),(67,702645114753835061),(68,14430150857),(71,9150287705672744869909),(74,8264848494286016135264),(76,117111478526099),(77,14295392308),(79,86321931657268),(80,117111142981785),(82,117111478493236),(84,117108525670452),(85,7859209280796557885492),(86,5756068780064155664437),(87,1116962534630105175),(91,139104932765884),(94,123709488226449),(96,5172633493308243056721180897829014),(97,8265109703064537825376),(101,118209782145156),(102,139103255052384),(103,549698878387692532640177594510),(105,139654889996384),(106,1253428),(110,70126036425325599721046068),(111,17114325164),(112,9408960992110882447510),(113,287228385538451353318900097044),(114,1040449724912705683),(115,1499188),(116,1148538315596882077),(117,93091900341310668878880788),(118,9261301476626448179405),(119,609136020754357694537387278470),(120,140202431144086),(121,117111478493331),(124,9408956458268443279432),(125,37480611392548597034950684),(126,117112082866324),(127,117111142899764),(128,138555176222816),(129,1139548161054556366),(130,1148557007630516431),(132,75264192519638102060630069),(133,123709957988553),(134,2150190453584401461496005454520324),(135,9408884439714182586569),(136,139102516822212),(137,136354475868247),(138,74961702832839809687953528),(140,139102516748476),(141,84625951183758698876117000),(143,711654505246302225),(146,8781690632659889864870),(148,140202833338525),(149,11400619292548458135574),(150,123155503571029),(151,136903627808916),(154,9408947489558740263112),(158,1139528367697264668),(161,140202833797273),(162,136903493566660),(163,14295908553),(164,9408979014756534509774),(165,139102583455768),(166,9076811512392852275335),(167,819750800968704134),(168,1108009218089869447),(169,136347764326487),(173,74960817064825511073480744),(175,900803498021822473),(177,604186074133488020024387239989),(178,774711505958502453),(179,1148557009710727279),(181,1148557009710866622),(182,89767096033440752204529702),(184,102266460979345),(185,108202919607636518232317959),(186,139101979844796),(187,138554371571884),(188,1035927981531660455),(195,1032519071120159025257100230676),(197,1148541614467752086),(198,139102651064516),(199,1139528917520589001),(200,1139548161054613726),(201,139099899183261),(202,139102852333756),(203,93696104915636158239940630),(204,8560248627434055999541),(206,1040449725516685447),(207,136354877857879),(211,105014636109975),(212,9408839394919399743638),(214,886403455877045606638934573094),(218,1121518367436087458),(219,2039860),(220,2150098843603716468584700197396484),(222,1117009269243183129),(223,1139540462526840982),(224,9298258019017209553092),(226,1387141674136010772),(227,2007092),(230,17047715961),(231,136905774579798),(232,126457259827241),(233,8302039254097997709509),(234,119861063336142),(236,1396149973036613654),(237,17047683169),(238,77078356066361485118668886),(240,139654957023358),(241,16912425057),(242,139650191532086),(243,1148541614467727558),(244,16711024712),(248,1384500),(249,136903627808964),(250,1121516168412831950),(251,16980549684),(252,140204713124045),(256,11363757332347545362452),(257,1116992774421545013),(259,136354475270264),(260,72241878047169870420320452),(261,1139534414541717664),(262,1139528917520195737),(265,11363433064927097757716),(268,17114832948),(269,69823399119555766512722052),(271,16980590644),(272,16980090932),(274,139652204798036),(276,3514711),(280,93696437024583479422476329),(282,1134990676565172248),(283,140204713083111),(285,140204713083068),(286,140202833731759),(288,6288178391236631844900708657995801),(289,139104932782281),(291,9408965512752537133215),(297,139105000128673),(298,15101190304),(299,1013429776953229513),(300,68010121084113462272213138),(301,963857185367072791),(302,887298196832829572),(303,896305396087570564),(304,950348591616016516),(305,140202833682592),(306,16979255381),(307,74357498236005667703390343),(310,42374213577181126825615617918189486213),(311,14295867540),(315,15101255839),(316,138552827191382),(317,140204712829085),(322,1040455223410835663),(323,2040039),(324,1117009266021662793),(325,1035941177416278150),(326,1035945575865442438),(328,1040455223679312073),(332,767558491469035524589986586649),(333,8560302677228868878472),(334,1121520016971980998),(336,9298258018465977278660),(338,123710025162965),(339,89464311009554755215458329),(340,7859245309593845407878),(342,89464680084040121072164881),(343,1135044003818774624),(344,1139527816867717268),(348,16712122569),(349,7895909108658213396501),(351,126457260343401),(352,1121518367436087494),(353,8301967182756507279510),(356,14362288214),(357,9335034403127613915189),(358,17114800329),(359,1148544363716632791),(360,5756068781163868618805),(363,9150598490336890331256),(364,851272699623800885),(367,7785431311701242953865),(370,136903425425432),(371,1017930627264356516),(375,109959552376904),(380,14295793812),(383,963880281621602329),(384,138005085593748),(386,136352864313369),(390,122060220711062),(391,122060220588179),(393,1148536115969646727),(394,1148541614467629239),(395,138546787311701),(400,2292093043198753985496359578574870),(415,140202431144134),(416,1787965337157812228),(417,140204712927447),(418,139103859073237),(419,8486484173537817460935),(420,14610330271413866733609),(423,89464680084040120937947153),(429,11363757328498918924313),(430,1148557007630491810),(431,1139538264241840329),(434,1148553159608090783),(442,136903425572948),(444,14647012062339038109700),(450,9408979025751449460898),(451,140204712927451),(454,9798992004),(458,15101190297),(460,3456759802610970293228846808983953707041439748),(462,136353804779545),(463,1148553160346525911),(464,1148557009576845474),(465,1008926177124515936),(466,139648178266136),(468,1139528367697231896),(470,136353669521433),(476,117655261159449),(478,16913268857),(479,138555109933176),(481,1108007568553976006),(487,108203399286036679835312166),(489,139102651064453),(490,123153826127968),(493,15101313181),(499,900819986871140377),(500,1098998170141737166),(501,11437553313092724842521),(502,421971238626495623837783361260723659489286),(504,1135042911354323140),(506,136903559659574),(508,14698586313),(511,11437445230550093045801),(512,1139547059529613432),(522,609136020496080757307890385030),(524,127008023060646),(530,1139534414541488285),(537,11400231966485950660616),(540,2231322579062277784231813463719958),(541,8228207237958192406661),(546,139654889177185),(549,1148557008704086178),(558,75264118773201901591314632),(561,1099008615502201037),(563,16711122996),(565,16711868617),(568,16980476092),(573,140204713124028),(575,140203706269886),(576,89464975227449398050234376),(588,109961364316245),(591,1121526065158439108),(592,126033542186047456325828627),(593,886400735498763035595321565225),(594,3547447),(595,9298258019017209512132),(596,3514649),(597,1035942826683719814),(600,139100905914530),(603,7674750867053080682629),(607,3481897),(611,1035937872303808537),(613,123153691910240),(620,11363577185613537116185),(621,138548666638360),(622,139102583947348),(623,15101198493),(626,136352864329753),(633,1035947774888738918),(635,3481959),(643,1144050653183541361),(645,684626311486185496),(647,119861063303365),(649,900799095143538729),(657,77078245480481431196590214),(662,138553498476640),(669,1148544363716395151),(675,9408956492908697215096),(676,1117012568181407864),(680,139103322202327),(692,9408956494009484279928),(693,123708817088665),(699,136347831435361),(701,138551887913032),(703,138553498525792),(706,8265100695865148883040),(710,16980590797),(712,126456051982423),(714,108202919607636518030991401),(717,16710549528),(718,109959686398024),(719,139102516814029),(720,140204712648866),(723,140204444647625),(725,8264789925497070297129),(731,139105000128717),(741,123709957972169),(751,139654687866904),(752,136904633532440),(762,139654621560952),(763,15101198489),(765,117111478526085),(768,16711024664),(769,1148536116574019785),(770,134155117174980),(772,16980476065),(774,136902620020760),(777,1116972980930379896),(778,16980222113),(780,1144050652847939681),(781,140204712976546),(787,711652309847171095),(803,139104999874717),(829,123159665344633),(831,1148536116574019782),(832,3383607),(834,140204713124076),(835,140204713017557),(837,1148536116573626521),(843,10268639272),(844,88520954478622),(846,139104933036264),(847,136905708339413),(848,17114603679),(851,9003074081740625051817),(854,8053391384),(856,1098995421161300169),(857,117111747322004),(858,1044959372659728548),(863,1148541610709139598),(865,139102516822164),(866,1044947826982305928),(867,3416373),(869,963858841211764822),(871,3383655),(873,140204712829116),(875,7416311777694326096017),(879,954873082366664728),(885,83571407331352),(890,11437512784544503603238),(896,2433305),(898,1148557009711120574),(899,139104060211364),(900,14295400581),(907,1098996520874180756),(908,89464679944432381115809817),(909,136347965694072),(910,138555109138552),(912,1108009218089869510),(914,1148555359034204343),(917,1121524412534292534),(918,123708817088672),(919,123709756727456),(920,1135043454063018097),(922,1148541614467629206),(923,116556756394068),(925,954842291477291049),(929,10367538570177045381128),(931,93696104699460626340372505),(933,981902380337037398),(936,122060219670551),(937,999917328266616967),(941,108202698242201285109932073),(956,1035950524204638342),(962,609136020496080754009288392838),(963,135805256892580),(965,1108003720128938134),(966,14295834772),(970,123709488226505),(974,134154714497157),(975,136903493566597),(976,15101313177),(983,14295908500),(984,1013428127551529120),(992,93091568137790504300855325),(999,1108003719927685270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2611504,get4 s2611504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2611504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1f020d5c3750c75 0x55c0e241c38376 0xbde243864e85eb 0x125432642fd8d42) (w 0xc6e24a86408613 0x6ec0ef82310371 0x36407b84a08373 0x5cc1a483790682)) (q (w 0xf1c30f80450e32 0xe5c1fd837f071e 0x56432483b107c2 0x6ec2fe864502aa) (w 0x16f41fa816f087e 0x14c143864303fa 0x134c0db821108aa 0x12a426a84f7097e))) (q (q (w 0xec40d640f789ae 0xa9c0e581e907de 0x190c0b7843f01ee 0x6dc1fa81bb050e) (w 0x13dc25f81fd0b7a 0x11ec32740f789aa 0xf840b6817e82ab 0x72c1f786490762)) (q (w 0x5bc21f8159007a 0x6ec0aa82870c86 0x7f42de81b707ea 0x84407b81b882db) (w 0x5bc21f85fd0c8a 0x55410982870c86 0x7f42de81b707ea 0x123c32040f782da)))) (q (q (q (w 0x5ce1a683da82db 0x81424784770c82 0xfbc0e481cb01f6 0x129427b8509072e) (w 0x10fc0dd864509aa 0x116c07a846902de 0x164c0c981a308de 0x6dc32483e10762)) (q (w 0x190c1fa81fd0b7a 0x89c11d864f050e 0x5b207ac45500a6 0x15bc058812700e2) (w 0x1bd43a381df0456 0x89c11d864f0376 0x244158863080e3 0x1d2c03880f50116))) (q (q (w 0x11840c983d90c92 0x6dc2c9847108de 0x16f41fa816f087e 0x14c143864303fa) (w 0x191a038c22708aa 0x24415d86310602 0x14c0db80d70116 0x101c22c40f588aa)) (q (w 0x3ee238846f0706 0x1c12093c45500a6 0xf7c1f0864f039e 0x9240e483ef072e) (w 0x19241d88127041e 0x134c26a86c709ee 0x6ec07a816f087e 0x7f42de83f5036e))))) (q (q (q (q (w 0x4a093c2870c86 0x117c1238365056e 0x5b632781cf0d0a 0x5fc0d8803d0371) (w 0x133425f81a382fa 0x5b411783ed038a 0x164c322820f0962 0x15bc37a822b0bfa)) (q (w 0x77c05c80b30e8e 0xec40b7843f024e 0x6dc0dd80f50c92 0x16f4143864307ea) (w 0x115402980fb03fa 0x3ee11783ec81eb 0x5ac1b281f90e95 0x6ec3a382410ade))) (q (q (w 0xfd40b7843f036e 0xa1c32181fd0b7a 0xe5a093c64f039e 0x19241ef83ef0762) (w 0xaec10787050392 0x13dc03881550b42 0x49c26984d50d8e 0x35c2c9864f039e)) (q (w 0x5bc21f81b70376 0x190c0fe85bd07ea 0x3da093c0f5050e 0xfbc0e480f7841e) (w 0x19241d883e1072e 0x13dc03885590576 0x35c26984d50d8e 0x5bc21f81b70376)))) (q (q (q (w 0x190c0fe85bd07ea 0x55609380f5050e 0x156415d80f70389 0xfb407a80d700e2) (w 0x2cc09386f5045e 0x77c05c85fd0c8a 0x10fc0db81bb02aa 0x190c0fe85bd02de)) (q (w 0x68a038c3f5050e 0x12fc15381e90762 0x2e41f68071099a 0x1bd40ef822f0166) (w 0x17f4322812702aa 0x5bc21f81b70376 0x190c0fe85bd07ea 0x18418d4071850e))) (q (q (w 0x145c1cc822f0c9e 0xd3c0d881af007a 0x7a41d8817d02fe 0x17f432282a70c3e) (w 0x133425f80710c9a 0x2cc3a3856f0dea 0x6ec264868103be 0x16f40b7843f036e)) (q (w 0xfd4143864303fa 0x18615c861e807b 0x18417e83390c81 0x3ec0e787470ade) (w 0xf432285fd0dea 0x1a040ef80b30172 0x5bc21f81bb0992 0xa1c32181fd0b7a)))))) (q (q (q (q (q (w 0x6dc038864d07ea 0xcc17b403d8c92 0x145c09b84950c82 0xd6c2ac87190366) (w 0x1924038864d007a 0x6ec0ef84d5097e 0xfd40b7843f036e 0xa1c32181fd0b7a)) (q (w 0xf1c1358108807b 0x7f40db803d0c3e 0x19240388308807b 0x2cc17e86408167) (w 0x1c4326803d04b6 0x18201ec64907ea 0xf601e86310666 0x192401e8487039d))) (q (q (w 0x6e201ec0710c9a 0x5640ab86f5045e 0x82c12a801280c3 0x2ce166853e80e3) (w 0xb3a05cc2d304ad 0xd641bd80b90522 0x1cbc08a837c81eb 0xba40ea40f78f62)) (q (w 0xa5414180dc81f7 0x42607f83810782 0x2ac06e841301f9 0x3fc14a829f005e) (w 0x3fe1f983ce81bb 0x45613f84b70435 0x120a093c2b508e1 0xf8c1e28125034e)))) (q (q (q (w 0x104c207830d021e 0x43e13f84510616 0x1c22092c2e90c05 0x100c3ce41378146) (w 0x55e1fe875a82ab 0x1134232836308f1 0x5f6132831682db 0x41a057c0af0ced)) (q (w 0x7fc29a41078446 0x68e325817f807a 0x5841c881a10051 0x19c0e687308053) (w 0xa417981770722 0x192a014c42d0826 0xdc014806f0042 0x103c1748523051e))) (q (q (w 0x9f4154825f0816 0xf1c1e082a3052e 0x9ac07982df053e 0x17dc32c4029800e) (w 0xa3c01b81e30922 0x12542b5865680cf 0xf6401b80670cea 0xa400480a502c6)) (q (w 0xa3c02a829f078e 0xbac209826b085a 0xa6079800705be 0x9640cc83c7077d) (w 0x1c07982eb0052 0x57415a817680ab 0x9ac21682e70d4e 0x19da033c0290826))))) (q (q (q (q (w 0x1520aec48708f2 0x9641de405580ce 0xa407982eb000e 0x840d1402980aa) (w 0xa4174806f00ab 0x19d2014c147014a 0xbac0044067892a 0x45c1be400985da)) (q (w 0x29632b83f90172 0x4c00480e903b5 0x48c28d811700ba 0x4842af811d0ae6) (w 0x3a6014853f014a 0x461c6804f0021 0x1f406785470c31 0x1ac02e80e905aa))) (q (q (w 0x45c33780070022 0x4742b981230a36 0x14fc05281210abe 0x4842af80990052) (w 0x46014853f014a 0x195a027c49502a5 0x192c337804f04aa 0x13c325405d8112)) (q (w 0xd7c00d86b480d7 0x195a00dc26b085a 0xf6433a849506fa 0x10b400d829302c6) (w 0x184c026802f04d6 0x2a404c80a70cde 0x1814009401b8f1a 0x174135842d0036)))) (q (q (q (w 0x6c20981468037 0x195c044806a8037 0x6e337801b0276 0x192a017c04f0cdd) (w 0x362026c02f0112 0x13e05d816f0e86 0x6cc02780e70bdd 0x12432f83ab0a36)) (q (w 0x56c1c6810901ba 0x1c0458019015a 0xa429f866f04d6 0x2e400d803b0022) (w 0x195c044864b07f2 0x4613582f9009a 0xfc43bc840d02b9 0xf2c1048295094e))) (q (q (w 0x2e4337807500ae 0x2c002808907f2 0x19d421680290d62 0x9ac00882ed0222) (w 0x2e1c9804d0cae 0x141c00cc56906f5 0x19bc005851b0282 0x10b435883f90172)) (q (w 0x4417681110cea 0x2e026865704d6 0x44400582a10cbd 0x10b400882ed0d62) (w 0x55c0ef400b84d6 0x13b427484a509ee 0x2ec0b7834d060e 0x197c07385ef0b96))))))) (q (q (q (q (q (q (w 0x9f42e28009033e 0xeac1e582730156 0xa6c14b810905c6 0xfe405c81470f1a) (w 0x224325804d0cae 0xa429f826b000e 0x137c04340118016 0xdca00dc2a3051a)) (q (w 0x1e3400d8009058a 0x2240088029028e 0x2e414f83c1052e 0x9ac005865707f2) (w 0x7d2005c6750aee 0x2e41b9401b820a 0xa740a8828a8093 0x3b41a3404d888e))) (q (q (w 0x13e207830b06e6 0x13614382ab0099 0x15e1ac83870091 0x18fc19a846b0ced) (w 0x78402ec0570112 0xbb4136826080d7 0x1acc35880870816 0xe1c11e85490b3e)) (q (w 0x9ec10c83a10962 0x117c20085a90da6 0x35c02985a700a6 0x1f613282c880eb) (w 0x174035806f00e9 0x14cc09f806480bb 0x14d436581dc80cb 0xdc403e80650042)))) (q (q (q (w 0x3e2035c0b300cb 0x194035813f03fe 0x15e147837100ae 0x193c13280290c7d) (w 0x17402b8543004e 0x99403e81a280af 0x17401484dc80bb 0x90c29f40658296)) (q (w 0x19401380570916 0x1a2032c28f006e 0x1404140698aa2 0xf643ca8068800b) (w 0x1ec2035c05708ea 0x1cb203ac06b0c12 0x1ac03a80690c12 0x1bc02bc05708ea))) (q (q (w 0x194010803c80d3 0x15e02b80690802 0x1a602b82210231 0x2b2035c3f90595) (w 0x96408586470876 0x1e34035840f05da 0x1a4003814707f2 0x15e03280d700ae)) (q (w 0x93c032c0b70739 0x1a612a805706ae 0x196127805700c9 0xf4c035c2d10619) (w 0x1a41b982bd00ca 0x19612a813b072a 0x19417d840f04a5 0x1aa032c42904aa))))) (q (q (q (q (w 0xf6c1b982fb057a 0x14d41ab83d305d2 0x10a41ca80650042 0x1a60fd808480cb) (w 0xd72035c02700dd 0x19403583a90a4a 0xe6a035c06b074a 0x1a0436781df0ea2)) (q (w 0x150c1f081810976 0x14941ae853d0a16 0x14e40b7843f06ae 0x111c22c83ab050e) (w 0x15c05e815f083e 0x6ec1d4853f0d5a 0x15203ac06b00ca 0x1ae0358075004e))) (q (q (w 0x5fc13283270c39 0x1ac03280570802 0x2c409882c280eb 0xffc0ef856d0456) (w 0x1c6425d868107d6 0x6ec31c873b0c7e 0x2f4199816f087e 0x1a0403084d88107)) (q (w 0x60425e84bb0d8e 0x187431786250a26 0x57c1ae816f0106 0x2f400382bf010a) (w 0x15c0eb802503fa 0xe4c03580d700ca 0x6f40354025887e 0x1d4012805700ca)))) (q (q (q (w 0xa1c1998622804b 0x6ac182806b00ae 0x1ac0328057004a 0x18611d8224804b) (w 0x1d6012833d00d5 0x9403a83350c39 0x9602b806500d6 0x13ca032c5510595)) (q (w 0xa22035c549050e 0x187203ac4550662 0x19203ac0750932 0x19402a806f004a) (w 0x1340de4055804a 0x9402b86150026 0x15402b81bc809b 0x1414581be80cb))) (q (q (w 0xacc38382d90006 0x4c10583d906fa 0x194143855103fa 0x134012805703ae) (w 0x70a026c27700aa 0xffc28f84d30d8e 0x82c119820f044e 0x4c29085430c2a)) (q (w 0x10740a485390d5a 0x14cc143855104ee 0x154012804d0a7e 0x13602a805700ea) (w 0x99403e803d0c95 0x137402a804d0752 0x1c2026c055009a 0x4fc029846f08c2)))))) (q (q (q (q (q (w 0x134013806f004e 0x9c02e84dc80a7 0x25c036405d809a 0x4c00481710d86) (w 0x4dc2cf82e100c6 0x89c258805d06fa 0x13409f8053043a 0x2602b8025000e)) (q (w 0x7c4042402581aa 0x18ec0fb8060809b 0x14e0048221036e 0x68a02ec3d90025) (w 0x9402b853505fe 0x53412e40618042 0x6341e981750136 0x101c207800700c2))) (q (q (w 0x241108053043e 0xd5c142804e80a7 0x1052030c40f080e 0x14fa001c003000a) (w 0x652002c499060a 0x87c03080090442 0x1862a8800900ae 0x15c012800500a5)) (q (w 0x128a002c009036e 0x9fc0f3400984ea 0x14e2658656804b 0xa5a02bc3d50cad) (w 0xda031c2b7056a 0x121c0be4065892a 0x1c60fe808480db 0x1a1a03ac3c90109)))) (q (q (q (w 0x3c41b383a308c6 0x109c2db83a280fb 0x117c22680f102d6 0xffc11582330cb6) (w 0x14dc26980cd01aa 0x59a041c0b1016a 0xff432d8397089a 0x7640ef822b0466)) (q (w 0x5bc21a80cd0106 0x5fa041c4f509a6 0x1dc36f40978042 0x266143845c80ef) (w 0x4d204dc44d073d 0xd9c08740a5889a 0x2b622f83848153 0x8da019c1390065))) (q (q (w 0x56400040b38852 0x13e203804e8003 0x21205bc3c50109 0x61404240bd83d6) (w 0x33e0bd8178810b 0x59206cc17b029d 0x5ec1e640e982f6 0x1660bd805881db)) (q (w 0x3a2079c17b0405 0x127c1c780f98336 0x3e41c541058842 0xa1c2f040f9871e) (w 0x42e177862c8213 0x190205ec0bd0bdd 0xcf431083290112 0x14da087c3350c66))))) (q (q (q (q (w 0x64a088c10f0052 0x89c3828251034a 0x37c02f81068233 0x30c24886590232) (w 0x1954099844d0b2e 0x43c29b81110cf6 0x1964115811880bf 0x12ec340849107fe)) (q (w 0x146432881b30902 0x1b5c034803b01ca 0x11342cb80db00a2 0x17a4099805f0caa) (w 0x44433d80d503da 0xe4201dc10f0a6e 0x33c134818901d2 0x17a2028c1d70782))) (q (q (w 0x214028805f83da 0x11341888413080a 0xd9c00786c500c6 0x12c06380f1061a) (w 0x62403940518502 0xa5c1c882db01d2 0x1014189806304d2 0x3c22683110826)) (q (w 0xa04078830d06ce 0x1a4063804b0072 0x25404e809f00a2 0x19ec08785370076) (w 0x8ac21c400f8222 0x5bc0b6847d07be 0x32432885e90766 0x1194139827f0162)))) (q (q (q (w 0x113419f80f106c6 0x18cc106852c8073 0x188402383310c82 0x3e0878537001e) (w 0x3c01dc1ff0cad 0x14616686568097 0x3841f44063801e 0xba42118287014a)) (q (w 0x108c1b383e880e7 0x29c040408585d2 0xc8403d85aa812b 0x934125805902de) (w 0x17a423f80710456 0x194413886550196 0xc405886210a6e 0xd42558099058e))) (q (q (w 0xa1c160844305d2 0x21404a84230e2e 0x1cc14380a50b2e 0x188419986330cae) (w 0x3c025853700c6 0xd602886208063 0x190429b804b864e 0x195c0ff800f0062)) (q (w 0x4dc061400f801e 0x10b42cb80ad00fa 0xdfc07c403185d2 0x1f3c367850f0eb6) (w 0x28c07580c30992 0xc432c82fb0116 0x44c32082e9014a 0x3c2ad869f0cae)))))))) (q (q (q (q (q (q (q (w 0x1902018c42d0726 0x146221844d0226 0xc61da828f0062 0x31c02cc5850f5d) (w 0xba401882730f16 0x14434f81130c82 0x1f3c07d4031851e 0xba401885e90192)) (q (w 0x1a7c0898641014a 0xc6147839300a2 0x166174819d00b1 0x44c32080310ca2) (w 0xc614780510d3e 0xc601880290c41 0x1154018802901d9 0xa4023403180b2))) (q (q (w 0xa601d80310c82 0x35200dc2e90035 0xa1c02940298052 0x5d409381148063) (w 0xe8c01886590896 0xcc431080390152 0x165c14386570cf6 0x20a018c0290c66)) (q (w 0x6ec1d98427030e 0x35404984170a5a 0x8fc20780c08073 0x1a64345836b018a) (w 0x194422680390ae2 0x3c2ad867b00be 0xec01880290c66 0xc63c2878a8053)))) (q (q (q (w 0xe8a014c02900d1 0x1964059818f0136 0x195c32a81250922 0xb4417d4039859a) (w 0xb0433f836b0006 0x108c174844d0f16 0x21c1454003850e 0x6d2023c2a305f6)) (q (w 0xc02383a306ce 0x108c05281ef036e 0x188419e8657050e 0x14dc00785970072) (w 0x12a001c2e90052 0x14dc00186410652 0xccc01a40038052 0x14dc0018633066a))) (q (q (w 0xae431040038052 0x35c0968641088e 0x3e19a86570666 0x1954001848b0cb5) (w 0x6dc01ac6570053 0xa423586568073 0x8c0828070808f 0x9ac1e380fd0f0e)) (q (w 0x18cc01c84090816 0x19041948657001e 0xae432b4023808e 0x11c32080230652) (w 0x11dc11985708047 0x9cc160834d06d2 0x13dc284859501fe 0x2c40ef84d5094a))))) (q (q (q (q (w 0x7d40b781bb0f9e 0x7bc1a280750bd2 0xebc1f0857f08b2 0xba432884370caa) (w 0x19041438423088e 0x188419e83270cae 0x3c31980390046 0x15a007c0030cb6)) (q (w 0x196c007853703fe 0x104c07c40038006 0x8e1748030801f 0x14b2018c4550075) (w 0xc432b8303019a 0x9ac00781448063 0x40a007c423078e 0x1c21380ad06c6))) (q (q (w 0x19cc0f1806f08be 0xd740148497091a 0x19cc0f1806f000e 0xa60148497091a) (w 0x2b41b1805d0d0d 0x7c2f2403986ba 0xd0c164403b800a 0x792023c0290042)) (q (w 0x11c0148005003e 0xd6403c80ee808f 0x11c085404b889a 0x14e02384da80a3) (w 0xa40a183250591 0x15e0288047039a 0x14a02cc24d08fd 0x1460288057067a)))) (q (q (q (w 0x62c39281550195 0x24298405785d2 0x98c01440098a72 0x17602381cd00a2) (w 0x11c01b849100b5 0x17409f8051051e 0xca402940478052 0x224164805d027e)) (q (w 0xa6023802900a2 0x6a2018c0310c81 0x11e1b5824501a2 0xd7404d858d0025) (w 0x122028c00708be 0xc429b40498136 0xbc401582608063 0x9fc0128735003a))) (q (q (w 0x1c30d401d8522 0x7605b801c804b 0xe0413383e501b1 0x9a401684190782) (w 0x1c01c402b889a 0x14e41d78530805b 0x21c044802280a7 0xba4097879f05a2)) (q (w 0x74a011c447050e 0x16e0da81f306ae 0x19da02ec21505e9 0x7c2f740398072) (w 0x18e398805f800a 0x3ca034c05f0e39 0x2e40274047808e 0x178a027c3730322)))))) (q (q (q (q (q (w 0x1be00f80050666 0xec037828f0e55 0x111c34e852b0046 0x1092011c01f000a) (w 0xd5c00980230276 0xa1c20f8551009e 0x8e39b863e8027 0xe201dc00700b5)) (q (w 0x141a01cc63b091e 0x9e01386750286 0xe4337404f8cde 0x195c29f832f000e) (w 0xe6337865700ce 0x50439782d706f9 0x234219820080b7 0x2c405e806f842e))) (q (q (w 0x1040c586a1023e 0x121c02d86770a36 0xe402f86750a7e 0x14fc1d6855f0cde) (w 0xd641ed40418c56 0x19d402084870cee 0x106337803900be 0x47c03780570bdd)) (q (w 0x62c1ed80b10abe 0x19dc28d8359008e 0x17c33a848700b6 0x18ac022866f0072) (w 0x18ac02083ad0a7e 0x7402440418a7e 0x19d4243867706b2 0xe4020866f00be)))) (q (q (q (w 0x1c055401d800e 0x1260038080808b 0x46a003c00701b9 0x2d40374057807e) (w 0x174086818080b7 0x12bc36384bf0392 0x5c02b83b1095a 0x9fc1c680b10cbe)) (q (w 0xc543a9830f0352 0xfc02d85ef0472 0x157c28d82170366 0x15cc08b813b0282) (w 0x19dc1ac804701ea 0x18ec048801d090e 0x199c33780410112 0x19d420d853f0c22))) (q (q (w 0x3da00bc03900be 0x14433a401d8276 0x17d43378657092a 0x19c0128017009e) (w 0x9c33786570bea 0x18b200bc66f002e 0xce43754025892a 0x9c0288542804f)) (q (w 0x14f411a8339050e 0x1674013c0170672 0x29400d80768073 0x5c14380390c5e) (w 0x9c3148025004e 0xf4c15280488037 0x34c17480030d86 0x9c01d8016804f))))) (q (q (q (q (w 0x5a013c0170036 0x4e00d80030026 0xe624383330c7d 0x40401c83330c71) (w 0x9c00b801b0026 0x14ac03082ae8027 0x150c29e853703de 0x4e00b801b0026)) (q (w 0x7bc2f180610af5 0x6c00986210c5e 0x6c0014013802e 0x3600b8013001a) (w 0x11ac00681ff002d 0x2bc325400d802e 0x1a432b4013801a 0x195a009c6770026))) (q (q (w 0x54c325401780c6 0x14fc006839c8037 0xe62018300804f 0x18ea01dc3190c75) (w 0x34325831d0016 0x192c01080270a7e 0xbc325400b801a 0xc743254027801a)) (q (w 0x6040b48000805f 0xeec02181b30306 0xfe34b800a8003 0xddc1be82b30ad1) (w 0x5e01380168083 0x282021c2dd0bed 0x146a020c55f0082 0x1e8400085690086)))) (q (q (q (w 0x8b434084bf00fe 0x38c26484cd099e 0x3432586670402 0x106c0dd803f0016) (w 0x195c02f8675042e 0x15a43d04001804e 0x15cc000808b04de 0x9c32b800b0d42)) (q (w 0x4fc020862b0cde 0xec01386570016 0x3432580170cee 0x633785ef0c56) (w 0x600081ed0015 0x4c3d0856b0ad1 0x400580270cae 0x400680968003))) (q (q (w 0xc7c00682788017 0x7bc00040138016 0x4c0128628802f 0xc9c320400b8016) (w 0x2c00680310c42 0x4006817e8017 0x4c01084448027 0x8416680008043)) (q (w 0x121c2ef40218016 0x2c1478064804b 0x25c080400b8042 0x2c0014021801a) (w 0x861b880208017 0x131a013c0010016 0x8042648681032e 0x164404683e70176))))))) (q (q (q (q (q (w 0x85c00082870026 0x7bc000802700e2 0x84000403b8002 0xd8411f853a8043) (w 0xfe05886270d7e 0xc1c1a6803908f1 0x1d6c04583df07f6 0x13dc11482010012)) (q (w 0x134c26a84d70d8e 0x177c221803f032e 0x85c21e86ad090e 0x14c413a828700a6) (w 0x42400681a303fe 0xc6429940098002 0x7fc298852b0012 0x8400681a30002))) (q (q (w 0x18040f7800b0076 0x2004c0010076 0x5415c402180e2 0x4aa01cc469002b) (w 0x6ec0b782010176 0xfe18e86348077 0x179403682cd0be5 0x85c046803f0076)) (q (w 0xdc01c82870b22 0xb342ef4039851e 0x840098039090e 0x5c14780370002) (w 0x153a004c0270012 0x5e09e8055003e 0x147c19380150aa9 0xc742ab401583fe)))) (q (q (q (w 0x7fc28f8017002a 0x24000800d0ab2 0x17ec00740098016 0x5624a8026801f) (w 0x188200bc43d0531 0x34320800f064e 0x40048021002a 0xe600683b8803f)) (q (w 0x195201bc28f006d 0xc200fc01f0072 0x1804006801f002a 0xf200ac01f0002) (w 0x131a00fc001001a 0xc6000801f050e 0xcc0af85130301 0x135425f84870c5e))) (q (q (w 0xc40b78017064e 0x540048027003e 0x4143802103a2 0x7bc2f1401781ae) (w 0x400683f5064e 0x7fc2904017802e 0xfec0b98306803f 0x135c27b82290eb6)) (q (w 0x7c05f819709aa 0x9d424385df0252 0x18342cd8109087a 0x5c0d1828703a2) (w 0x4013800d0042 0x8200ac009002a 0x240008015001e 0x18a41938600801f))))) (q (q (q (q (w 0x3400786490002 0x8a007c00f006e 0x4ec193861d04c6 0x4006863105ca) (w 0x2c00780270012 0x3c18e8012801f 0x68c18c860c8027 0x3c000800d0026)) (q (w 0x4ec1318024801b 0x24000800d0026 0x1802004c00b004e 0xa400080090026) (w 0x19d2004c0d50003 0x2e000802908ce 0xa4005805f040d 0x340168676801b))) (q (q (w 0x40db800b0052 0x2c014801a8017 0x7042098144801b 0x18b413583c7000e) (w 0xc9c000800d038e 0x242a0800b02fe 0x2c0068097001a 0x24014853e800f)) (q (w 0x2e014866e8013 0x4026400d892a 0x360068006801f 0xa8c16380590031) (w 0x1e402583c30956 0x1c6c33b844d06b2 0xba400880070726 0xa4325800d0cae)))) (q (q (q (w 0x11439040078002 0xa140ea82fb02a2 0x195c003865f08a2 0x71c32582e9001a) (w 0x4427280010052 0x1e00080090052 0x1a006c001036d 0x1aa003c001036e)) (q (w 0x2a4015827f067e 0x88411d40118cbe 0x71c24a81db0cea 0x6dc014800b0002) (w 0xa431d40138002 0x600080e6802b 0xa005c00d0015 0x40433a40038026))) (q (q (w 0xc0098029000a 0x15a001c00b090e 0x23c28d82ad0e02 0x35c07a801d0282) (w 0x15ca002c677016a 0x5bc1d880050d42 0xa433b862b0022 0xd40078009002a)) (q (w 0x1c009800b0006 0xe0038009075a 0x240018029005d 0xe0068007002a) (w 0xc014800d0bdd 0x2 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h64 h92 h96 h110 h114 h120
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611504 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 Z1440 92),(R u121 Z2930 121),Z4085⟩,⟨(R u65 Z434 65),Z1800,(R Z3262 u128 128),(R u65 Z434 65)⟩,⟨(R Z719 u110 110),(R (R Z2169 u108 108) u110 110),Z3835,(R Z719 u110 110)⟩,⟨(R Z1014 u28 28),(R u121 (R u114 Z2516 114) 121),Z3986,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1539 96),(R u121 (R u114 Z2974 114) 121),Z4105⟩,⟨Z498,(R u37 (R Z1888 u5 5) 37),Z3325,Z498⟩,⟨Z790,(R u44 Z2229 44),Z3919,Z790⟩,⟨(R u85 Z1112 85),Z2641,Z4008,(R u85 Z1112 85)⟩⟩,⟨⟨Z159,Z1592,(R u57 Z3015 57),Z4124⟩,⟨Z532,(R u101 Z1987 101),Z3515,Z532⟩,⟨(R u96 Z823 96),(R u101 Z2316 101),Z3938,(R u96 Z823 96)⟩,⟨Z1282,(R u114 Z2676 114),Z4027,Z1282⟩⟩,⟨⟨Z291,(R u101 (R u65 Z1703 65) 101),(R u121 Z3137 121),Z4152⟩,⟨Z621,(R Z2060 u120 120),Z3660,Z621⟩,⟨(R u114 Z928 114),Z2418,Z3961,(R u114 Z928 114)⟩,⟨(R Z1366 u28 28),Z2811,Z4052,(R Z1366 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1481 85),(R u121 Z2936 121),Z4092⟩,⟨(R u65 Z450 65),Z1811,(R u64 Z3267 64),(R u65 Z450 65)⟩,⟨Z724,Z2214,Z3886,Z724⟩,⟨(R u85 Z1060 85),(R u114 Z2586 114),Z3993,(R u85 Z1060 85)⟩⟩,⟨⟨Z87,Z1546,(R u121 Z2978 121),(R Z4110 u120 120)⟩,⟨Z504,(R u101 Z1894 101),Z3403,Z504⟩,⟨Z807,(R u44 Z2233 44),Z3923,Z807⟩,⟨(R u85 Z1168 85),Z2646,Z4012,(R u85 Z1168 85)⟩⟩,⟨⟨Z174,(R u96 (R u92 Z1633 92) 96),(R u121 Z3029 121),(R Z4129 u120 120)⟩,⟨Z548,(R u101 Z1997 101),Z3563,Z548⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z2325 u110 110),Z3942,(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z1311 u28 28),(R u114 Z2688 114),Z4033,(R Z1311 u28 28)⟩⟩,⟨⟨Z309,(R u114 Z1750 114),Z3158,Z4157⟩,⟨Z648,(R u121 Z2093 121),Z3721,Z648⟩,⟨Z941,Z2426,Z3967,Z941⟩,⟨(R u96 (R u92 Z1421 92) 96),(R Z2855 u120 120),Z4056,(R u96 (R u92 Z1421 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1506,(R u121 Z2941 121),Z4097⟩,⟨Z475,Z1841,(R u64 Z3275 64),Z475⟩,⟨Z762,(R Z2220 u108 108),Z3905,Z762⟩,⟨(R u85 Z1069 85),(R u114 Z2592 114),Z3997,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1571,(R u121 Z2982 121),Z4114⟩,⟨Z512,Z1905,Z3437,Z512⟩,⟨(R u96 Z813 96),(R u44 Z2237 44),Z3928,(R u96 Z813 96)⟩,⟨Z1195,Z2654,Z4016,Z1195⟩⟩,⟨⟨Z182,(R (R u96 Z1656 96) u128 128),(R u121 Z3039 121),Z4134⟩,⟨Z557,Z2011,Z3572,Z557⟩,⟨(R u85 (R u65 Z873 65) 85),Z2409,Z3947,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u92 Z1326 92),(R u101 (R u85 Z2742 85) 101),Z4039,(R u92 Z1326 92)⟩⟩,⟨⟨Z346,(R u114 Z1758 114),(R (R Z3208 u110 110) u128 128),(R Z4163 u120 120)⟩,⟨(R Z669 u69 69),(R u121 Z2106 121),Z3763,(R Z669 u69 69)⟩,⟨Z946,Z2435,Z3972,Z946⟩,⟨(R u96 (R u92 Z1431 92) 96),(R u57 Z2918 57),Z4063,(R u96 (R u92 Z1431 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1524 u32 32),(R u57 Z2950 57),Z4101⟩,⟨Z492,Z1867,Z3317,Z492⟩,⟨Z779,(R u44 Z2225 44),Z3909,Z779⟩,⟨(R u85 Z1108 85),Z2618,Z4003,(R u85 Z1108 85)⟩⟩,⟨⟨Z139,(R u96 Z1586 96),(R u57 Z3011 57),(R Z4120 u120 120)⟩,⟨Z520,(R u101 Z1938 101),Z3491,Z520⟩,⟨Z818,(R u44 Z2241 44),Z3933,Z818⟩,⟨Z1235,Z2665,Z4022,Z1235⟩⟩,⟨⟨Z191,(R u37 (R u1 Z1677 1) 37),(R (R Z3099 u108 108) u128 128),Z4139⟩,⟨(R Z586 u28 28),Z2048,Z3579,(R Z586 u28 28)⟩,⟨Z897,Z2414,Z3951,Z897⟩,⟨(R Z1362 u28 28),(R u114 Z2796 114),Z4047,(R Z1362 u28 28)⟩⟩,⟨⟨Z401,Z1796,(R Z3258 u128 128),Z4167⟩,⟨Z681,(R (R Z2165 u108 108) u110 110),Z3792,Z681⟩,⟨Z984,(R (R Z2485 u110 110) u128 128),Z3982,Z984⟩,⟨(R u92 Z1436 92),(R u57 Z2925 57),Z4081,(R u92 Z1436 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 Z1444 92),(R u121 Z2931 121),Z4086⟩,⟨(R u65 Z437 65),Z1801,Z3263,(R u65 Z437 65)⟩,⟨(R Z720 u110 110),Z2170,Z3854,(R Z720 u110 110)⟩,⟨(R Z1015 u28 28),(R u114 Z2579 114),Z3990,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1540 96),(R u121 Z2975 121),Z4107⟩,⟨Z500,(R u101 Z1889 101),Z3331,Z500⟩,⟨Z795,(R u44 Z2230 44),Z3920,Z795⟩,⟨Z1129,Z2643,(R Z4009 u120 120),Z1129⟩⟩,⟨⟨Z160,Z1597,(R u121 Z3026 121),Z4126⟩,⟨Z542,(R u101 Z1988 101),Z3521,Z542⟩,⟨Z830,(R u101 Z2317 101),Z3939,Z830⟩,⟨Z1288,Z2681,(R Z4030 u120 120),Z1288⟩⟩,⟨⟨(R Z298 u69 69),(R u101 (R u65 Z1704 65) 101),(R u121 Z3138 121),Z4153⟩,⟨Z622,Z2064,Z3668,Z622⟩,⟨(R u114 Z929 114),Z2420,Z3962,(R u114 Z929 114)⟩,⟨(R u92 Z1375 92),Z2849,Z4053,(R u92 Z1375 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1487 85),(R u121 Z2937 121),Z4093⟩,⟨Z459,Z1814,(R u64 Z3269 64),Z459⟩,⟨Z747,(R Z2217 u108 108),Z3895,Z747⟩,⟨(R u85 Z1061 85),(R u114 Z2588 114),Z3994,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1553,(R u121 Z2979 121),Z4111⟩,⟨Z505,(R u101 Z1895 101),Z3408,Z505⟩,⟨(R u96 Z809 96),(R u44 Z2234 44),Z3924,(R u96 Z809 96)⟩,⟨(R u85 Z1170 85),Z2647,Z4013,(R u85 Z1170 85)⟩⟩,⟨⟨Z176,(R u96 (R u92 Z1637 92) 96),(R u121 Z3036 121),Z4130⟩,⟨Z551,(R u101 Z1998 101),Z3564,Z551⟩,⟨(R u21 (R u1 Z849 1) 21),Z2342,Z3943,(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1312 u28 28),(R u114 Z2689 114),Z4036,(R Z1312 u28 28)⟩⟩,⟨⟨Z331,(R u114 Z1752 114),(R (R Z3205 u110 110) u128 128),Z4159⟩,⟨(R Z665 u69 69),(R u121 Z2096 121),Z3722,(R Z665 u69 69)⟩,⟨Z943,Z2427,Z3968,Z943⟩,⟨(R u96 (R u92 Z1425 92) 96),Z2882,Z4058,(R u96 (R u92 Z1425 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1517,(R u121 Z2942 121),Z4098⟩,⟨Z478,Z1863,(R u64 Z3276 64),Z478⟩,⟨Z774,(R Z2221 u108 108),Z3906,Z774⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2594,Z3998,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1572,(R u57 Z3002 57),Z4115⟩,⟨Z515,(R u101 Z1932 101),Z3465,Z515⟩,⟨(R u96 Z815 96),(R u44 Z2238 44),Z3929,(R u96 Z815 96)⟩,⟨Z1201,Z2656,Z4018,Z1201⟩⟩,⟨⟨Z185,Z1659,(R u121 Z3041 121),Z4136⟩,⟨Z558,Z2042,Z3574,Z558⟩,⟨(R u85 (R u65 Z875 65) 85),Z2411,Z3948,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u92 Z1328 92),(R u101 (R u85 Z2745 85) 101),Z4040,(R u92 Z1328 92)⟩⟩,⟨⟨(R Z350 u69 69),Z1765,(R (R Z3210 u110 110) u128 128),(R Z4164 u120 120)⟩,⟨(R Z670 u69 69),Z2117,Z3784,(R Z670 u69 69)⟩,⟨Z956,(R (R (R Z2482 u108 108) u110 110) u128 128),Z3978,Z956⟩,⟨(R u96 (R u92 Z1432 92) 96),(R u57 Z2919 57),Z4064,(R u96 (R u92 Z1432 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1529 96),(R u57 Z2953 57),Z4102⟩,⟨Z495,(R Z1868 u108 108),Z3318,Z495⟩,⟨Z782,(R u44 Z2226 44),Z3915,Z782⟩,⟨(R u85 Z1109 85),Z2619,Z4004,(R u85 Z1109 85)⟩⟩,⟨⟨Z141,(R u96 Z1587 96),(R u57 Z3012 57),Z4121⟩,⟨Z522,(R Z1957 u110 110),Z3508,Z522⟩,⟨(R u96 Z819 96),(R u44 Z2242 44),Z3935,(R u96 Z819 96)⟩,⟨(R u57 Z1239 57),Z2666,Z4023,(R u57 Z1239 57)⟩⟩,⟨⟨Z284,(R u37 (R u1 Z1678 1) 37),Z3105,Z4140⟩,⟨(R Z613 u108 108),Z2050,Z3602,(R Z613 u108 108)⟩,⟨(R Z906 u50 50),Z2415,Z3952,(R Z906 u50 50)⟩,⟨(R Z1363 u28 28),(R u114 Z2797 114),Z4048,(R Z1363 u28 28)⟩⟩,⟨⟨Z404,Z1797,(R Z3259 u128 128),Z404⟩,⟨Z687,(R (R Z2166 u108 108) u110 110),Z3823,Z687⟩,⟨Z989,(R (R Z2486 u108 108) u128 128),Z3983,Z989⟩,⟨(R u96 (R u92 Z1437 92) 96),(R u57 Z2926 57),Z4082,(R u96 (R u92 Z1437 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1449 21),(R u121 Z2933 121),Z4089⟩,⟨(R u65 Z441 65),Z1808,(R u64 Z3265 64),(R u65 Z441 65)⟩,⟨(R Z721 u110 110),(R u44 Z2179 44),Z3875,(R Z721 u110 110)⟩,⟨(R u92 Z1024 92),(R u114 Z2580 114),Z3991,(R u92 Z1024 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1541 96),(R u121 Z2976 121),Z4108⟩,⟨Z501,(R u101 Z1890 101),Z3339,Z501⟩,⟨Z805,(R u44 Z2231 44),Z3921,Z805⟩,⟨(R u85 Z1159 85),Z2644,(R Z4010 u120 120),(R u85 Z1159 85)⟩⟩,⟨⟨Z161,Z1598,(R u121 Z3027 121),Z4127⟩,⟨Z545,(R u101 Z1995 101),Z3522,Z545⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2320 101),Z3940,(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1309 u28 28),Z2683,Z4031,(R Z1309 u28 28)⟩⟩,⟨⟨Z305,Z1712,(R u121 Z3143 121),(R Z4155 u120 120)⟩,⟨Z645,(R u57 Z2067 57),Z3708,Z645⟩,⟨Z930,Z2424,Z3963,Z930⟩,⟨Z1384,Z2850,Z4054,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1493 85),(R u121 Z2939 121),(R Z4095 u120 120)⟩,⟨Z471,Z1817,(R u64 Z3270 64),Z471⟩,⟨Z749,(R Z2218 u108 108),Z3899,Z749⟩,⟨(R u85 Z1064 85),(R u114 Z2589 114),Z3995,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1565,(R u121 (R u114 Z2980 114) 121),Z4112⟩,⟨Z506,(R u101 Z1898 101),Z3433,Z506⟩,⟨Z810,(R u44 Z2235 44),Z3926,Z810⟩,⟨(R u85 Z1171 85),Z2652,Z4014,(R u85 Z1171 85)⟩⟩,⟨⟨Z177,(R u96 (R u92 Z1638 92) 96),(R u121 Z3037 121),Z4131⟩,⟨Z554,(R u101 Z1999 101),Z3568,Z554⟩,⟨(R u85 (R u65 Z862 65) 85),Z2382,Z3944,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1313,(R Z2698 u120 120),Z4037,Z1313⟩⟩,⟨⟨Z332,Z1753,(R Z3206 u128 128),Z4161⟩,⟨(R Z666 u69 69),(R u121 Z2100 121),Z3724,(R Z666 u69 69)⟩,⟨Z944,Z2428,Z3970,Z944⟩,⟨(R u96 (R u92 Z1426 92) 96),(R u57 Z2914 57),(R Z4061 u120 120),(R u96 (R u92 Z1426 92) 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1518,(R u121 Z2945 121),Z4099⟩,⟨Z486,(R Z1865 u108 108),(R u64 Z3278 64),Z486⟩,⟨Z775,Z2222,Z3907,Z775⟩,⟨(R u21 Z1081 21),Z2615,Z3999,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1582 96),(R u57 Z3003 57),Z4117⟩,⟨Z518,(R u101 Z1934 101),Z3467,Z518⟩,⟨Z816,(R u44 Z2239 44),Z3930,Z816⟩,⟨(R u96 Z1216 96),Z2657,Z4020,(R u96 Z1216 96)⟩⟩,⟨⟨Z187,(R u37 (R u1 Z1666 1) 37),Z3052,(R Z4137 u120 120)⟩,⟨Z559,Z2044,Z3577,Z559⟩,⟨Z883,Z2412,Z3949,Z883⟩,⟨Z1339,(R u101 (R u85 Z2746 85) 101),Z4041,Z1339⟩⟩,⟨⟨Z353,Z1773,Z3211,Z4165⟩,⟨Z671,Z2142,Z3786,Z671⟩,⟨Z972,(R (R Z2483 u108 108) u110 110),Z3979,Z972⟩,⟨(R u96 (R u92 Z1433 92) 96),(R u57 Z2922 57),Z4079,(R u96 (R u92 Z1433 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 Z1530 96),(R u57 Z2956 57),Z4103⟩,⟨Z496,(R Z1869 u108 108),Z3321,Z496⟩,⟨Z784,(R u44 Z2227 44),Z3916,Z784⟩,⟨(R u85 Z1110 85),Z2626,Z4006,(R u85 Z1110 85)⟩⟩,⟨⟨Z155,(R u96 Z1588 96),(R u57 Z3013 57),Z4122⟩,⟨Z525,(R u101 Z1985 101),Z3509,Z525⟩,⟨Z821,(R u44 Z2243 44),(R Z3936 u120 120),Z821⟩,⟨(R u57 Z1242 57),Z2667,Z4024,(R u57 Z1242 57)⟩⟩,⟨⟨Z288,(R u101 (R u65 Z1692 65) 101),(R u57 Z3106 57),(R Z4150 u120 120)⟩,⟨Z618,Z2052,Z3620,Z618⟩,⟨(R u114 Z922 114),Z2416,(R Z3957 u120 120),(R u114 Z922 114)⟩,⟨(R Z1364 u28 28),(R Z2803 u120 120),Z4049,(R Z1364 u28 28)⟩⟩,⟨⟨Z405,Z1798,(R Z3260 u128 128),Z405⟩,⟨Z703,(R Z2167 u108 108),Z3826,Z703⟩,⟨(R Z1011 u28 28),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3984,(R Z1011 u28 28)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R u57 Z2927 57),Z4083,(R u96 (R u92 Z1438 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1475 85),(R u121 Z2935 121),Z4090⟩,⟨(R u65 Z443 65),Z1809,(R u64 Z3266 64),(R u65 Z443 65)⟩,⟨(R Z723 u110 110),Z2196,Z3881,(R Z723 u110 110)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u114 Z2583 114),Z3992,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1542 96),(R u121 (R u114 Z2977 114) 121),Z4109⟩,⟨Z503,(R u101 Z1891 101),Z3341,Z503⟩,⟨(R u96 Z806 96),(R u44 Z2232 44),Z3922,(R u96 Z806 96)⟩,⟨(R u85 Z1166 85),Z2645,Z4011,(R u85 Z1166 85)⟩⟩,⟨⟨Z172,Z1599,(R u121 Z3028 121),Z4128⟩,⟨Z547,(R u101 Z1996 101),Z3524,Z547⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z2322 101),Z3941,(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1310 u28 28),(R u114 Z2687 114),Z4032,(R Z1310 u28 28)⟩⟩,⟨⟨Z308,Z1749,Z3155,Z4156⟩,⟨Z647,(R u57 Z2080 57),Z3713,Z647⟩,⟨Z936,Z2425,Z3965,Z936⟩,⟨Z1393,Z2852,Z4055,Z1393⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1500,(R u121 Z2940 121),(R Z4096 u120 120)⟩,⟨Z472,Z1818,(R u64 Z3272 64),Z472⟩,⟨Z751,(R Z2219 u108 108),Z3904,Z751⟩,⟨(R u85 Z1066 85),(R u114 Z2591 114),Z3996,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1566,(R u121 (R u114 Z2981 114) 121),Z4113⟩,⟨Z507,(R u101 (R Z1904 u69 69) 101),Z3436,Z507⟩,⟨Z812,(R u44 Z2236 44),Z3927,Z812⟩,⟨Z1189,Z2653,Z4015,Z1189⟩⟩,⟨⟨Z180,(R u96 (R u92 Z1644 92) 96),(R u121 Z3038 121),Z4132⟩,⟨Z556,(R u101 Z2000 101),Z3569,Z556⟩,⟨(R u85 (R u65 Z868 65) 85),Z2401,Z3945,(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1314 u28 28),(R u101 (R u85 Z2736 85) 101),Z4038,(R Z1314 u28 28)⟩⟩,⟨⟨Z334,(R u114 Z1755 114),(R (R Z3207 u110 110) u128 128),(R Z4162 u120 120)⟩,⟨(R Z668 u69 69),(R u121 Z2102 121),Z3756,(R Z668 u69 69)⟩,⟨Z945,Z2434,Z3971,Z945⟩,⟨(R u96 (R u92 Z1427 92) 96),(R u57 Z2916 57),Z4062,(R u96 (R u92 Z1427 92) 96)⟩⟩⟩,⟨⟨⟨Z35,Z1519,(R u57 Z2949 57),Z4100⟩,⟨Z489,(R Z1866 u108 108),(R u64 Z3281 64),Z489⟩,⟨Z777,(R u44 Z2224 44),Z3908,Z777⟩,⟨(R u85 Z1107 85),Z2616,Z4000,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1583 96),(R u57 Z3010 57),Z4119⟩,⟨Z519,(R u101 Z1937 101),Z3488,Z519⟩,⟨(R u96 Z817 96),(R u44 Z2240 44),Z3931,(R u96 Z817 96)⟩,⟨(R u96 Z1222 96),Z2664,Z4021,(R u96 Z1222 96)⟩⟩,⟨⟨Z188,(R u37 (R u1 Z1672 1) 37),(R u92 Z3087 92),Z4138⟩,⟨Z565,Z2046,Z3578,Z565⟩,⟨Z894,Z2413,Z3950,Z894⟩,⟨Z1341,Z2753,(R Z4046 u120 120),Z1341⟩⟩,⟨⟨Z400,Z1775,Z3237,Z4166⟩,⟨Z674,(R (R Z2164 u108 108) u110 110),Z3789,Z674⟩,⟨Z983,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3981,Z983⟩,⟨(R u92 Z1435 92),(R u57 Z2923 57),Z4080,(R u92 Z1435 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1536,(R u121 Z2973 121),Z4104⟩,⟨Z497,(R Z1870 u108 108),Z3322,Z497⟩,⟨Z788,(R u44 Z2228 44),Z3918,Z788⟩,⟨(R u85 Z1111 85),Z2639,Z4007,(R u85 Z1111 85)⟩⟩,⟨⟨Z158,(R u96 Z1589 96),(R u57 Z3014 57),Z4123⟩,⟨Z531,(R u101 Z1986 101),Z3512,Z531⟩,⟨(R u96 Z822 96),(R u101 Z2313 101),Z3937,(R u96 Z822 96)⟩,⟨(R u57 Z1245 57),(R u114 Z2675 114),Z4025,(R u57 Z1245 57)⟩⟩,⟨⟨Z290,(R u101 (R u65 Z1698 65) 101),(R u121 Z3132 121),Z4151⟩,⟨Z619,Z2055,Z3652,Z619⟩,⟨(R u114 Z925 114),Z2417,Z3958,(R u114 Z925 114)⟩,⟨(R Z1365 u28 28),Z2806,Z4051,(R Z1365 u28 28)⟩⟩,⟨⟨Z429,Z1799,(R Z3261 u128 128),Z429⟩,⟨Z709,(R Z2168 u110 110),Z3830,Z709⟩,⟨(R Z1013 u28 28),Z2488,Z3985,(R Z1013 u28 28)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R u57 Z2929 57),Z4084,(R u96 (R u92 Z1439 92) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
