import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2612836 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1532079) (lf 1712333) (lf 2056315)) (node (lf 113810124955783) (lf 134702859460773) (lf 16980353181) (lf 3244331)) (node (lf 118209782210711) (lf 69823350956087) (lf 66527500755017) (lf 116558433779736)) (node (lf 12953329823) (lf 127008023060679) (lf 811059) (lf 12885450816))) (node (node (lf 11074183301) (lf 8707709976289488437388) (lf 102762974726246480931749908) (lf 1139548160517701820)) (node (lf 14161240211) (lf 135802505322647) (lf 17114587295) (lf 3473729)) (node (lf 87971199107208) (lf 140200551866527) (lf 16712016041) (lf 105563719991326)) (node (lf 10773132750418740527108) (lf 1044949476249747652) (lf 1859763) (lf 1925187))) (node (node (lf 22541666164743) (lf 106114751783081) (lf 1108007568553853078) (lf 8389599297)) (node (lf 117110136283283) (lf 9224227824150620029082) (lf 122060556337312) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 106115624206496) (lf 16980484301) (lf 15435874339)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 2007253) (lf 15772319828))) (node (node (lf 110512261243017) (lf 3959857203) (lf 14967070931) (lf 3408153)) (node (lf 1237015) (lf 106115557138605) (lf 61029808365639) (lf 3359103)) (node (lf 105014166282391) (lf 14295834821) (lf 140203773452463) (lf 13087703092)) (node (lf 10920940888539839889416) (lf 14966972615) (lf 16712130743) (lf 16913358972)))) (node (node (node (lf 1204359) (lf 1417261) (lf 14027399313) (lf 16980598971)) (node (lf 927837191354310790) (lf 1098981675319574676) (lf 9298154428528259072156) (lf 3424565)) (node (lf 7896026205551489900690) (lf 69823216607263) (lf 1908967) (lf 136349643374616)) (node (lf 10805780625) (lf 118211393151111) (lf 2056437) (lf 117660629778496))) (node (node (lf 1105927) (lf 16040468655) (lf 1098999269653364884) (lf 8523735103)) (node (lf 29139004465171) (lf 1107989974220161174) (lf 140202699579599) (lf 3342663)) (node (lf 32437673631771) (lf 7084410014100092207262) (lf 15638012073) (lf 117658348077086)) (node (lf 99517145063557) (lf 1044949476249747592) (lf 8121131093) (lf 16912449603))) (node (node (lf 40134926082057) (lf 11879702673) (lf 5839167513) (lf 3252619)) (node (lf 99516071190661) (lf 68723839311925) (lf 1892579) (lf 3457383)) (node (lf 121506572230805) (lf 581699) (lf 16980484269) (lf 17046683683)) (node (lf 127005338443943) (lf 15906513101) (lf 8523817079) (lf 126458199326806))) (node (node (lf 15944059559941) (lf 12550840499) (lf 9224371956933029675162) (lf 3490077)) (node (lf 87421443301523) (lf 139101174472877) (lf 108203214782563297027211302) (lf 117657408552976)) (node (lf 1318945) (lf 117111747289221) (lf 16040960177) (lf 15772057652)) (node (lf 128104447385737) (lf 14966972559) (lf 16577781975) (lf 139654889193596)))) (node (node (node (lf 872488965) (lf 12685025453) (lf 14430150867) (lf 2072701)) (node (lf 7674638256168252850312) (lf 1499191) (lf 14967070935) (lf 3408183)) (node (lf 10330320810210796666888) (lf 106115691372719) (lf 16712016103) (lf 10469531676)) (node (lf 303139) (lf 8486466154191170060422) (lf 2056439) (lf 139650862661696))) (node (node (lf 11208302727) (lf 12819226767) (lf 1761367) (lf 1148555360443678910)) (node (lf 46731190542357) (lf 94905178124558541550665754) (lf 9371950412022486253726) (lf 3162443)) (node (lf 120407194820755) (lf 11806208975238779502624) (lf 1958123) (lf 11274616867)) (node (lf 11611185285) (lf 1679555) (lf 7852433461) (lf 116561655005256))) (node (node (lf 110511187370119) (lf 12953460909) (lf 8120868937) (lf 3416479)) (node (lf 117108525670533) (lf 68723570810925) (lf 15906414757) (lf 3359091)) (node (lf 8117414157133615939732) (lf 1630403) (lf 69826438291503) (lf 116559507521576)) (node (lf 127005875298439) (lf 15906611405) (lf 8523800663) (lf 138552827412566))) (node (node (lf 112710479093893) (lf 1482805) (lf 16980353243) (lf 3178789)) (node (lf 100615985504407) (lf 139100905971869) (lf 131407143297191) (lf 85772107743256)) (node (lf 18144022437905) (lf 1630279) (lf 130857723298000) (lf 12214362166)) (node (lf 8560081976655523119240) (lf 44535388905489) (lf 991351) (lf 8560081976655523119240)))) (node (node (node (lf 11074084997) (lf 15906218149) (lf 14430134419) (lf 139104127525053)) (node (lf 10403094675) (lf 11437512780695877238806) (lf 17114587351) (lf 3391803)) (node (lf 88520954912905) (lf 140200686117039) (lf 2040041) (lf 15771861020)) (node (lf 1351717) (lf 99135754491495030974873608) (lf 2056419) (lf 14228676692))) (node (node (lf 13356032135) (lf 1450033) (lf 1108007568553951430) (lf 9408965512754617893054)) (node (lf 46732801187861) (lf 16845873339) (lf 14832771233) (lf 3539285)) (node (lf 981886983818403986) (lf 106115557105825) (lf 1639370194860736556) (lf 1597475)) (node (lf 30239724216359) (lf 1794255) (lf 16712114357) (lf 138551887888456))) (node (node (lf 110511187370117) (lf 12953460881) (lf 14967087323) (lf 3457287)) (node (lf 7822122132367603810436) (lf 139101174472891) (lf 1099005867595432100) (lf 3187075)) (node (lf 34636696870935) (lf 11953832472922519257092) (lf 17114718415) (lf 138549740404776)) (node (lf 1384489) (lf 1695823) (lf 7986667575) (lf 138553901154406))) (node (node (lf 17043571204103) (lf 11363716796102272647188) (lf 16980353237) (lf 3424553)) (node (lf 118209782161559) (lf 9298010295745849426076) (lf 9076843046387410583718) (lf 105563317338136)) (node (lf 106113677910173) (lf 98531217785703672605851654) (lf 130857454665904) (lf 15772074038)) (node (lf 10994736881380318609442) (lf 14027448465) (lf 16712122612) (lf 10994736881380318609442))))) (node (node (node (node (lf 1106053) (lf 1925295) (lf 14027432081) (lf 8523849851)) (node (lf 113811198828687) (lf 134702322458773) (lf 139103053717709) (lf 3309867)) (node (lf 118209782145159) (lf 69823350956063) (lf 66527500754985) (lf 117657945423896)) (node (lf 106113677893785) (lf 118210990497927) (lf 679987) (lf 13087801408))) (node (node (lf 13221666949) (lf 11879702695) (lf 121510330671253) (lf 9335178535360133824700)) (node (lf 7748434236364146507923) (lf 135801968320663) (lf 140202699612375) (lf 3522881)) (node (lf 87971199090824) (lf 140200551833775) (lf 15638012073) (lf 10603749406)) (node (lf 99517413531813) (lf 936859236700815496) (lf 1728691) (lf 1925315))) (node (node (lf 13745036271621) (lf 11879702697) (lf 9076798001593970114710) (lf 3162371)) (node (lf 86321931657349) (lf 1548349) (lf 14899871904) (lf 3514795)) (node (lf 85837127663781805736230924) (lf 106115489988768) (lf 16980484269) (lf 1925155)) (node (lf 56628540203047) (lf 5167947789) (lf 2007221) (lf 136353669906516))) (node (node (lf 6198790635083801870468) (lf 3557187603) (lf 14967070875) (lf 3473689)) (node (lf 30238650343447) (lf 106115557138589) (lf 108203214782563847118798886) (lf 3383707)) (node (lf 122608365592727) (lf 117111478853765) (lf 140203773255855) (lf 109963242962996)) (node (lf 10920940892388331929608) (lf 16040714439) (lf 17114783975) (lf 17047576702)))) (node (node (node (lf 1597575) (lf 3288703013) (lf 1712273) (lf 17114816731)) (node (lf 97317584773257) (lf 1098977826827436180) (lf 1826911) (lf 3506485)) (node (lf 7896026205551489900678) (lf 106115691405495) (lf 16712016103) (lf 138548666662936)) (node (lf 12953329817) (lf 127008023044231) (lf 2007267) (lf 15772155968))) (node (node (lf 79187223900077411688054791) (lf 12819226791) (lf 1098995421161226388) (lf 115457101795695841518534718)) (node (lf 46731190509587) (lf 1107986125593821334) (lf 122609976598687) (lf 3375433)) (node (lf 50029859676187) (lf 9371810785588751483038) (lf 136904835670185) (lf 136350046027806)) (node (lf 12148088997) (lf 1044949476249731208) (lf 8121131061) (lf 16913031292))) (node (node (lf 84122371432583) (lf 106114751766697) (lf 8120885321) (lf 3293443)) (node (lf 117108257235077) (lf 35738221912093) (lf 15906709701) (lf 3539303)) (node (lf 103914654638229) (lf 680003) (lf 15906480301) (lf 105564391079976)) (node (lf 100616656707719) (lf 14832738501) (lf 8121147495) (lf 14362173526))) (node (node (lf 24740957921293) (lf 12148170899) (lf 1810525) (lf 3359007)) (node (lf 100615582834835) (lf 139101174472861) (lf 131407277777095) (lf 136349106503696)) (node (lf 18144022470681) (lf 13758931077) (lf 16040927409) (lf 136351522422836)) (node (lf 128104984289417) (lf 16040714383) (lf 16577781943) (lf 128104984289417)))) (node (node (node (lf 2483200005) (lf 15906250925) (lf 14698586323) (lf 8389615677)) (node (lf 7674638256168252833928) (lf 11437260579116744491030) (lf 17114587355) (lf 3473719)) (node (lf 88520954929301) (lf 106115691372703) (lf 15638257865) (lf 13087506460)) (node (lf 319523) (lf 8486466157489704943750) (lf 2023651) (lf 13422362691))) (node (node (lf 13355786375) (lf 16040583343) (lf 103367511432038389123694614) (lf 1148555360443547838)) (node (lf 46732801155093) (lf 12819341499) (lf 14967087313) (lf 3293515)) (node (lf 837756402579759250) (lf 106115691421873) (lf 1925347) (lf 12080021539)) (node (lf 12148056197) (lf 1794253) (lf 16980582645) (lf 117661166649416))) (node (node (lf 110512261111943) (lf 11879686289) (lf 5704851481) (lf 3514795)) (node (lf 117110136348821) (lf 68723570810909) (lf 1099008067021586628) (lf 3391859)) (node (lf 8117414157133615890572) (lf 1728707) (lf 17114718439) (lf 117659019165736)) (node (lf 819750800968704134) (lf 14832738445) (lf 8523800631) (lf 139652339056726))) (node (node (lf 774704907479523460) (lf 11363464594523139899412) (lf 14832853149) (lf 3309861)) (node (lf 118208171548823) (lf 139100905906333) (lf 9076870068535266394310) (lf 10200834072)) (node (lf 35736342749201) (lf 56630687899719) (lf 130857723297968) (lf 13087719478)) (node (lf 1044928033423917192) (lf 14027448521) (lf 991337) (lf 1044928033423917192)))) (node (node (node (lf 13221568645) (lf 12684992653) (lf 14698569875) (lf 1139548161054703836)) (node (lf 14161191059) (lf 11437512784544503480342) (lf 14967038111) (lf 3375425)) (node (lf 720660063086346376) (lf 140200686117023) (lf 1908937) (lf 136349911810076)) (node (lf 29140078370853) (lf 114912455614661) (lf 2056403) (lf 14362001475))) (node (node (lf 7305658333200028598407) (lf 35737416622121) (lf 999917328870719638) (lf 8523849849)) (node (lf 99516071190675) (lf 12819325083) (lf 14899970256) (lf 3359063)) (node (lf 981886983952621714) (lf 106115624304816) (lf 2072813) (lf 13422362659)) (node (lf 56628003282983) (lf 1925327) (lf 2072821) (lf 139651399532616))) (node (node (lf 110512261111941) (lf 7084346957107568115856) (lf 14832853203) (lf 3490055)) (node (lf 7822230220957885309074) (lf 103916399665309) (lf 1099008066618687652) (lf 3391869)) (node (lf 86441664369572614550798358) (lf 117111747322053) (lf 17114718383) (lf 139649252048936)) (node (lf 26940786647049) (lf 14027448519) (lf 17114800375) (lf 139653412798566))) (node (node (lf 25840603766799) (lf 93091568025196665124454420) (lf 14832803997) (lf 3457321)) (node (lf 118208171532435) (lf 1564735) (lf 9076870068535266164902) (lf 10201096216)) (node (lf 10805829789) (lf 118211393167559) (lf 129757943038128) (lf 136351656640566)) (node (lf 1433773) (lf 14027432137) (lf 136905708437736) (lf 1433773))))) (node (node (node (node (lf 1204357) (lf 1925307) (lf 1712329) (lf 17114833147)) (node (lf 783713206245908614) (lf 846776247694688404) (lf 139103053717661) (lf 3375413)) (node (lf 6715326495144419672198) (lf 34638576148511) (lf 57731273269289) (lf 126454038577176)) (node (lf 10805813401) (lf 127007083520135) (lf 111830139851395718072385586) (lf 109964048269376))) (node (node (lf 13221798021) (lf 12819243183) (lf 1098999269653364932) (lf 1139544861982818492)) (node (lf 1220629) (lf 855784546461073558) (lf 122610245099679) (lf 3547567)) (node (lf 1269787) (lf 140200551833759) (lf 16712016073) (lf 13087522846)) (node (lf 95119098552453) (lf 8560226109437932765320) (lf 9224480056518695862450) (lf 16643981379))) (node (node (lf 22541666230281) (lf 106114751783057) (lf 5839167561) (lf 3187075)) (node (lf 99516339658901) (lf 68723570860085) (lf 14765654176) (lf 3359079)) (node (lf 88521223397525) (lf 1597507) (lf 15906480301) (lf 16643981347)) (node (lf 100617059377319) (lf 14027432133) (lf 16443416757) (lf 138552693194836))) (node (node (lf 7379382255801213173892) (lf 3959873587) (lf 14698569883) (lf 3490073)) (node (lf 47832447000599) (lf 139101174472885) (lf 108203214755541699262988326) (lf 3539327)) (node (lf 8191075032088930599054) (lf 13490495621) (lf 9372022478413690945710) (lf 116560312827956)) (node (lf 10920940892388331913224) (lf 13893165199) (lf 17114783959) (lf 138555109113976)))) (node (node (node (lf 1597587) (lf 4094009381) (lf 1728595) (lf 17114816699)) (node (lf 7674566190327676371080) (lf 9002857884217955877012) (lf 69825364418591) (lf 3522869)) (node (lf 7896026205551422750854) (lf 106115691405471) (lf 15638257865) (lf 139648178307096)) (node (lf 12953329809) (lf 7896134315035445444742) (lf 2007251) (lf 136352327729216))) (node (node (lf 9597689991) (lf 11745419407) (lf 9003002017000365523092) (lf 140203773386943)) (node (lf 15944596496389) (lf 1107989974220062870) (lf 140202699579551) (lf 3424585)) (node (lf 120407194837147) (lf 9371806279240076607646) (lf 893035) (lf 138549069316126)) (node (lf 11342749829) (lf 12175328519692063703106) (lf 8389566549) (lf 17046683715))) (node (node (lf 110510650499207) (lf 11879686313) (lf 5839069209) (lf 3326211)) (node (lf 117110136316053) (lf 68723839311901) (lf 15906709669) (lf 3178861)) (node (lf 103914654638221) (lf 811075) (lf 139104127393965) (lf 13087604776)) (node (lf 127005875314855) (lf 15906480325) (lf 8121147479) (lf 15772336214))) (node (node (lf 42333143965709) (lf 12550856883) (lf 68725718556701) (lf 3490079)) (node (lf 118207768879251) (lf 103915996946589) (lf 131407277777063) (lf 138548129792016)) (node (lf 18144022470673) (lf 14295801989) (lf 16040730801) (lf 138550545711156)) (node (lf 792726454291169416) (lf 8781650092566125265038) (lf 16577650871) (lf 792726454291169416)))) (node (node (node (lf 9463472261) (lf 12684992677) (lf 14295916691) (lf 114852565098911132447113276)) (node (lf 82814444134824463330082835) (lf 11437512784544503578662) (lf 14967070879) (lf 3506487)) (node (lf 84122774184073) (lf 140200686117047) (lf 15638257833) (lf 116558702215196)) (node (lf 417827) (lf 1646665) (lf 2023635) (lf 13423370312))) (node (node (lf 11208417415) (lf 16040452239) (lf 122609976533143) (lf 1148555359906676926)) (node (lf 29139004465157) (lf 12685107379) (lf 14967087265) (lf 3391829)) (node (lf 981871590655615122) (lf 106115691421857) (lf 2056427) (lf 12214255651)) (node (lf 810742502202318980) (lf 1925325) (lf 2040053) (lf 15772221512))) (node (node (lf 110510650499205) (lf 12953460905) (lf 8120868889) (lf 3547567)) (node (lf 117110136283269) (lf 106115557187765) (lf 1099008067021586596) (lf 3252619)) (node (lf 1302559) (lf 1859779) (lf 16040911055) (lf 15771959336)) (node (lf 1035923583082487942) (lf 15906480269) (lf 7986798679) (lf 15772467302))) (node (node (lf 918828892453732493) (lf 11363716799950764785700) (lf 139103053766869) (lf 3375401)) (node (lf 100615582834823) (lf 7084401006900703232156) (lf 9076870068535266394278) (lf 92369177608216)) (node (lf 35736342732825) (lf 47833655336967) (lf 1071986469257216176) (lf 116560447045686)) (node (lf 1044931881915957384) (lf 14027448521) (lf 136905708437736) (lf 1044931881915957384)))) (node (node (node (lf 11074117765) (lf 15906349229) (lf 8043744303020015894674) (lf 1139548161054703804)) (node (lf 10403111059) (lf 105015642841239) (lf 17114587343) (lf 3408193)) (node (lf 87971199107220) (lf 105015911309471) (lf 1908905) (lf 139648446742556)) (node (lf 29139809902597) (lf 110514274869385) (lf 2056371) (lf 14362894422))) (node (node (lf 1122313) (lf 35737416605737) (lf 1108007568553951382) (lf 8523849793)) (node (lf 117108257235091) (lf 16845889723) (lf 122060556337312) (lf 3490135)) (node (lf 1286173) (lf 106115624304800) (lf 1941709) (lf 14227767331)) (node (lf 30239321546759) (lf 1794243) (lf 16980549845) (lf 117661971955796))) (node (node (lf 92919001391241) (lf 1466419) (lf 16846135515) (lf 3358995)) (node (lf 7822230220957683957892) (lf 139100906021045) (lf 1099008067021340836) (lf 3416479)) (node (lf 86441664369572614550765582) (lf 13758963909) (lf 16040714415) (lf 105565196386356)) (node (lf 10920688686960707141640) (lf 14966989007) (lf 16712130791) (lf 16643981419))) (node (node (lf 43432789811215) (lf 11363716799950764670996) (lf 16980353229) (lf 3522857)) (node (lf 118209782145171) (lf 35738356211759) (lf 9076870067985174806694) (lf 13087473688)) (node (lf 106113677910169) (lf 127007486189767) (lf 958515) (lf 138550679928886)) (node (lf 1532077) (lf 14027432137) (lf 16712122600) (lf 1532077))))) (node (node (node (node (lf 1597573) (lf 128655344124076) (lf 14027399313) (lf 16980599003)) (node (lf 927837191354318991) (lf 1098981675319574692) (lf 139103053652125) (lf 3391797)) (node (lf 7895918115861830975622) (lf 69823216672799) (lf 66527500509225) (lf 15771828248)) (node (lf 12953329821) (lf 127008023109831) (lf 2023669) (lf 116561118134336))) (node (node (lf 7231862348606289805445) (lf 11879702671) (lf 990909030104334484) (lf 2089087)) (node (lf 15944596496403) (lf 1107989974220161190) (lf 140202699612319) (lf 3178821)) (node (lf 17044376608787) (lf 140200551768223) (lf 16712016041) (lf 116558836432926)) (node (lf 11611218085) (lf 1044945627757707400) (lf 2007157) (lf 16644595832))) (node (node (lf 40134926016521) (lf 12953460911) (lf 8120885333) (lf 3227907)) (node (lf 117108525703317) (lf 35738221977629) (lf 1859683) (lf 3408231)) (node (lf 103914654638235) (lf 565315) (lf 16980484301) (lf 16912449571)) (node (lf 96218610196615) (lf 14832771277) (lf 2023543) (lf 139652204838996))) (node (node (lf 7379454313395251101828) (lf 12282405043) (lf 16846119067) (lf 3391773)) (node (lf 47832447049751) (lf 106115557073053) (lf 108203214782563847118569510) (lf 9663963152)) (node (lf 8191210140627843072142) (lf 14295867589) (lf 16040960209) (lf 117659824472116)) (node (lf 97318121808009) (lf 16040845519) (lf 17114783927) (lf 139654620758136)))) (node (node (node (lf 106662426886276) (lf 11879686309) (lf 5839167571) (lf 16846119099)) (node (lf 7674638256168252850316) (lf 1098981675319459988) (lf 69825364353055) (lf 3359031)) (node (lf 1253401) (lf 140200686117051) (lf 15638257833) (lf 10469269532)) (node (lf 7084274890716363292816) (lf 8486430125394151096454) (lf 2007219) (lf 138551351017536))) (node (node (lf 10134560903) (lf 16040452263) (lf 1098999269653250196) (lf 1148555360443678942)) (node (lf 29139004497941) (lf 9076653868811560468630) (lf 140202699514015) (lf 3539273)) (node (lf 120407060603027) (lf 1581121) (lf 1941739) (lf 139648580960286)) (node (lf 12148121765) (lf 1695949) (lf 8389566517) (lf 17047249022))) (node (node (lf 92919001325703) (lf 106114751766673) (lf 8120885273) (lf 3350935)) (node (lf 99516339626117) (lf 33538661785629) (lf 15637979301) (lf 3482023)) (node (lf 8117288054694580748428) (lf 1614019) (lf 1957999) (lf 109962437656616)) (node (lf 127005875364007) (lf 13758931085) (lf 8121147447) (lf 136353804124246))) (node (node (lf 112711552868493) (lf 12282388627) (lf 14832853205) (lf 3522847)) (node (lf 87421443301511) (lf 139100905971885) (lf 128108608413863) (lf 139647641436176)) (node (lf 35736342749213) (lf 7822338331541218279556) (lf 15638077617) (lf 139650057355316)) (node (lf 1044931881915957412) (lf 1712209) (lf 2039929) (lf 1044931881915957412)))) (node (node (node (lf 10000343173) (lf 11611185293) (lf 14698602707) (lf 139105067180253)) (node (lf 10134659219) (lf 11437512784544503578646) (lf 14967038159) (lf 3522871)) (node (lf 88520954929289) (lf 106115691307167) (lf 128108608430249) (lf 117658213859356)) (node (lf 811043) (lf 4899528773) (lf 2023603) (lf 14227767363))) (node (node (lf 13355901063) (lf 8781505959783715618958) (lf 135804116066455) (lf 1148553160883421374)) (node (lf 46731190509573) (lf 12685107355) (lf 14966988961) (lf 3490133)) (node (lf 981886983952629915) (lf 106115691323553) (lf 1941613) (lf 12885426211)) (node (lf 1368103) (lf 1695939) (lf 16712114389) (lf 136352864600136))) (node (node (lf 92919001325701) (lf 11879653521) (lf 8120770585) (lf 3383707)) (node (lf 6641530511650192507012) (lf 106115557187741) (lf 1062977070576468132) (lf 3449251)) (node (lf 34636831121431) (lf 1613893) (lf 16040911023) (lf 136350717116456)) (node (lf 1035927981531652230) (lf 8707854109071898083468) (lf 7986798647) (lf 136354877866086))) (node (node (lf 918828892453707908) (lf 11363716799950764785684) (lf 14832804045) (lf 3408169)) (node (lf 118207768879239) (lf 9298023808194401632412) (lf 8781695141208057757862) (lf 98966247473176)) (node (lf 35736342732817) (lf 56629748359175) (lf 130857723101360) (lf 117659958689846)) (node (lf 1044931881915941000) (lf 1712335) (lf 136905708437736) (lf 1044931881915941000)))) (node (node (node (lf 13221601413) (lf 15906218125) (lf 1744981) (lf 1139548161054572732)) (node (lf 14161207443) (lf 105015642742935) (lf 14966972575) (lf 3440961)) (node (lf 84122707067016) (lf 140200551866551) (lf 16712016073) (lf 10603487262)) (node (lf 10773096719422698307588) (lf 114912455614601) (lf 1859795) (lf 15436636262))) (node (node (lf 40133315338247) (lf 35737416572945) (lf 1108003719927611542) (lf 8523817025)) (node (lf 117108525670547) (lf 12550824091) (lf 14899970208) (lf 3539287)) (node (lf 33537051025429) (lf 869299194305052832) (lf 1941677) (lf 14362001443)) (node (lf 56628540153895) (lf 1925339) (lf 16980549813) (lf 126458065109076))) (node (node (lf 110511187435657) (lf 3691421747) (lf 14832853147) (lf 3375385)) (node (lf 7822230220957885309060) (lf 139100906021021) (lf 1892455) (lf 3441021)) (node (lf 88521357615255) (lf 112713432342661) (lf 140203773452495) (lf 12080144436)) (node (lf 10920940892388331929636) (lf 16040730831) (lf 16712130775) (lf 16644923512))) (node (node (lf 113811198713999) (lf 103915996881045) (lf 14832738461) (lf 3162411)) (node (lf 118208171532423) (lf 35738356211743) (lf 1908841) (lf 109961363914776)) (node (lf 10805829785) (lf 113812943986823) (lf 974899) (lf 139650191573046)) (node (lf 1925293) (lf 114912724066449) (lf 16712106216) (lf 1925293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa9615285970559 0xa16142858f051d 0x81a156c2670551 0x1882187c30f0632) (w 0x10e2310c6250b12 0x1aea312c5e50952 0x1b8c34746bb8dc6 0x1b6e36e86da8fd7)) (q (w 0x135e26b858b09b9 0x13762ca859b0c5d 0x181c3f6c53b0c35 0x26409947ef8b7a) (w 0xadc09d4145828a 0x109a0a7c14f02a6 0x10a2213c42f0b1a 0x10be2de861b0b36))) (q (q (w 0x1fc6073825f052d 0x1fce2de86050c35 0x3a3fac5e50879 0x1b823fbc0bb0192) (w 0x165422046e18dc6 0x125c1bd843b8876 0x3541b1842a8ff3 0x1ff605782768ff7)) (q (w 0x186a3ffc53b0f89 0x5fc09048018b22 0xc3418b82069007 0xc5e0d581f2861b) (w 0x187a333c6dd0ccd 0x33421448058c0a 0x1cac0c0878c900f 0x202e36e869c9013)))) (q (q (q (w 0x176c406c5250f75 0x17f2407c5f90bfe 0x12ea2fec5ff0b0e 0x1b442c245ff880a) (w 0x14ac2fe46578cae 0x1a2636b86888a57 0x4840c5817f0e41 0xee1c1803a8da3)) (q (w 0xa54390c7eb0d09 0x179c19282a89023 0x205627f84e29027 0x134a35ac6dd0d69) (w 0x148c26948178a76 0xcc440586869033 0xaa240dc2731017 0x1a1c13c481d8bda))) (q (q (w 0xe0421f481f8ca2 0x208e2d985f89043 0x1092412c49b0879 0x181430e482786b6) (w 0x12b41c184409053 0x171440344418bca 0x20b61c1843a9057 0x16a4210482f8932)) (q (w 0x20ce3f5869a9063 0x15f434f868904f9 0x17f240dc81b0662 0x92c10348358a4a) (w 0x20e62ed85f6906f 0x20ee3e0830f0f8d 0xd0a41ec35b084d 0x1014262483f84aa))))) (q (q (q (q (w 0x210e12f82789083 0x9ce13e857d04e5 0x9f62ed85df0fa5 0x15f62dc85b30ed9) (w 0x21163b580cd0f85 0x19a2423c53b0c41 0x16f43e146538ca6 0x1b0435946698b66)) (q (w 0x1ace0fc83ad0d06 0xaaa424c5df0bf1 0x17842fc484b8396 0x20464088842909b) (w 0x10a2427c58d087d 0x173c40848518822 0x179c154481184be 0xbc42df861e90a7))) (q (q (w 0x17462e887e690ab 0x10a242bc609040d 0xea242cc4850b7a 0x81a42dc3a7078a) (w 0x1b74343485d841e 0x21863d3800e90bf 0x121c431c5410c41 0x1adc361868a90cb)) (q (w 0x219e137800e8d6f 0x81a434c1c50549 0x62c3ae486b863e 0x21be0c5878890db) (w 0x12fa438c4911059 0x10ea439c17f08f2 0x1b8c36248758936 0x21de29d85708d8b)))) (q (q (q (w 0x21e62ca85a30555 0x12ea43dc60708d1 0x14ec2b9487d88fa 0x1a0e34181f890ff) (w 0x130a440c5db0bf1 0x12fa441c17f0942 0x120442a488588be 0x221e1f1856490ab)) (q (w 0x17ac1c288670555 0xf2c1e04867839a 0x130c26283e108b2 0x222e2c7861a9113) (w 0x4be20d812f08d1 0x1a4220dc2550681 0x97c34382970ca2 0x19462e785ab1086))) (q (q (w 0xaaa392c725001d 0x3ac007488d8bda 0xbac1a1488f81ea 0x1a2436f48918306) (w 0x1b7e1b0842a8d13 0x1092449c36d0855 0xc0414a489586ce 0x22662da85fa912f)) (q (w 0x1a1e34386dd0ced 0x226e33c86d70d3d 0x1a5c21986550d7d 0x227e1b084d8913b) (w 0x1b7a307c60f0b49 0x1b5c35648a18b6e 0x228e302862e8d5b 0x434086d50c8d)))))) (q (q (q (q (q (w 0x229617782068dab 0x229233cc6d70cf1 0x97c13a46d785ba 0x229e2db85f6914b) (w 0xa52454c54709a5 0x22b62e988ab84be 0xbce16f82f3040d 0x81a326c64f0c99)) (q (w 0xa2c144831d042a 0x1af218ec267055a 0x1a9c1ac464f8d86 0xd661d686b10c8a) (w 0x22b2353c26d040d 0x17742fb46bd8602 0xc2c19e44ef89de 0x13be2da84ee915b))) (q (q (w 0x134a457c5b30bed 0x15141e048b18a7a 0xd442bc857307b6 0x15e410985709167) (w 0x1fc62ec87f0916b 0x17da45bc60d040d 0x191c00048b98b72 0x16d426946478c92)) (q (w 0x8ac111833a8c93 0x183e20b860e9177 0x1ac432286cd0a71 0x1a9c15443ad875a) (w 0x99c14346b1839e 0x19f632a867c917b 0x1a3234bc6550d2d 0x1b540fc46558caa)))) (q (q (q (w 0x1b560d788bc8d1b 0x81a340c68103f1 0xb6c10348bf85aa 0x14ec26a42ed85da) (w 0x230e10a82889183 0x135244bc5d3112d 0x38c14d48c58a92 0x190c00048c78ba6)) (q (w 0xc1c46346438c8a 0x19ee367867a8c8b 0x22da463c3150c61 0x9b416048b78a6a) (w 0x176417f829a9193 0x233630286309197 0xa4e14d857f0525 0x136214dc25f0531))) (q (q (w 0xdb4213457f86da 0x23461b083aa919f 0x19d2469c3610849 0x10a2347c68f0dc6) (w 0x104421e48d5890a 0x2366030812291af 0xbda45fc2e1117d 0x6cc14548db842a)) (q (w 0x237e390827691bb 0x15ca470c4110855 0x17da471c5790792 0x146445c48e58a32) (w 0x2132474c5e111cf 0x91445f484d8b6a 0xa1a475c341067a 0x16442cb861d099a))))) (q (q (q (q (w 0x23b62dc85fd0bf2 0xcf41a1824f061d 0x1674107828691df 0xd02478c2130c3a) (w 0x10142bb48f3848e 0x4a409586b291eb 0x23de2db85f88d67 0x1774288c5110bed)) (q (w 0x7ec0fe832a91f3 0x14001810691f7 0x23fe2dc884891fb 0x10e2480c4970871) (w 0x10fa481c4170922 0x24162f680fd0832 0xa12483c0fd10c1 0x15ea484c343041e))) (q (q (w 0x18ca276c57709da 0x17b418a890b8932 0x243e0c0833c921b 0x244617287e1117d) (w 0xb5e16b82e7040d 0xaaa489c2510685 0xeaa48ac0370072 0x16d42fc4917880a)) (q (w 0x246e26484f49233 0xa2a48ec0310241 0x247e06481230032 0x17f2490c5e11131) (w 0xc4416b49238a32 0x22b2492c3410686 0x944123820705ae 0x91c45f48ad924a)))) (q (q (q (w 0x244e1708912924f 0x11f4494c3fb0989 0xd0c128830c9257 0x1b3c364492d867a) (w 0x24be1fb84c28d93 0x130a498c49b0985 0x24d61fb8933892e 0x24de2488473097d)) (q (w 0xaa411180f503a9 0x1ec3464939854e 0x574094812700f2 0x10aa03dc16d02b6) (w 0x1adc210493b899e 0x24fe28585fc927b 0x250609080170239 0xa2c14482b311b5))) (q (q (w 0x250e111834091b7 0x81a4a2c5b90a21 0xd0c185831104a2 0x146c2bc4947867a) (w 0x18ec3854949880a 0x253618582069297 0x253e2f38315054d 0x254600b80190509)) (q (w 0x254e2f580970559 0x1f8a4aac94b0e19 0xd40e949578c76 0x18724acc22b053e) (w 0x18ec3e2495b8a76 0x2176112885c92bb 0xa2414782690686 0x257e01984f8851f))))))) (q (q (q (q (q (q (w 0x10aa4b0c18b0681 0x16841434963819a 0x168414549658b16 0x10444b1458b8b16) (w 0xf2426249678b8a 0x1936326800092d3 0x5040a1806b0d65 0x124421d496b82da)) (q (w 0xd04119857692db 0x126421d496f848e 0x14242f484f892e3 0x84c26d49738992) (w 0x16242c388c692eb 0xd0418888be918f 0x18ec3f049778686 0x23724bdc7e312f3))) (q (q (w 0x6cc14248dd8b86 0xcae159832a92fb 0x7524bfc63d0f19 0x18c4153855b0aa6) (w 0xc8c43549818bce 0x260e10082f690d7 0x3d444787f711b9 0x1f9a3d3c2670f4e)) (q (w 0x8bc15347f78c7a 0x18141918631111f 0x8ac15549858bce 0x81c4c3c267055a) (w 0xab24c4c5910c12 0x261c195498b8bd6 0x18ec3c7432b855a 0x230e461828a931b)))) (q (q (q (w 0x4324c7c4990fe9 0x16924c8c0050006 0x32446e49938572 0x1a8e35286a2932b) (w 0xcaa4cbc86b0559 0x99c1448987063a 0xcae2f38996863b 0xab24cbc97f0fcd)) (q (w 0x1b5a4ccc3150bce 0x18c24c2c267130a 0x144c1d4499b916e 0x11343db499d880a) (w 0x42c0048108933f 0x60418683408213 0x268623c84288217 0xb64103831111e5))) (q (q (w 0x18ec3b749a385d2 0xba416c8206934b 0x26a631d876c934f 0xbe24d5c5bb0c39) (w 0x13ca4d6c1fb0402 0x5640a049af8992 0x6c215415782ae 0x161c065812302b3)) (q (w 0x1a9433749b18b2a 0x1a962ed89188cdf 0x17424d9c5b51091 0xe144ce45d18b9a) (w 0x18cc2ad88b6933b 0x134414549b58c6e 0x201c213842f0b46 0x251a217c0cd08f2))))) (q (q (q (q (w 0x136a403c977124e 0x25de30d89278b32 0x22dc10383210c65 0x1674297861c936f) (w 0xb9419e8289051e 0x18d42c88636851f 0x99c135810c8c6b 0x159629885648c6f)) (q (w 0xe3a1c9c3510725 0xd441c6438f86a2 0x10761a9841c871b 0xe421b7c34f06dd) (w 0x14c4443439186a2 0x26e62f088b8910f 0xde229cc52d0a71 0x6440cf43798692))) (q (q (w 0x6860c881a0833f 0x1102421c5ab1085 0x170444f444181fe 0x23162dd88c4913f) (w 0x258a2bfc5c10afd 0x16ac40849638b8a 0x232e07388ca9023 0x23c24bbc5bb12ed)) (q (w 0xd3c44448f185de 0x1ac62f586b09113 0x219a459c1ff1165 0x192c000486786a2) (w 0x192e32d802a8003 0x252015c6590055 0x19fc0fc40958cba 0xac634c82b083f3)))) (q (q (q (w 0x19aa2c2c6d30b09 0x1b8c04a46598dc6 0xac636e82b0812b 0xaa2c2c6dd0b09) (w 0x1b0c332402b8d9e 0x1976361866c8cb7 0x7e2325c6c30c95 0x1b0400041f98db2)) (q (w 0x19963d1800e8003 0x3a1dbc3b7001d 0xd3c007435386a6 0x19ae39c800e869f) (w 0x3a1a2c345001d 0xd54007435186a2 0xec61d8800e86ab 0x3a1dec3bd001d))) (q (q (w 0x1e54007466d8e9a 0x1a663cc800e8cff 0x3a360c783001d 0x1ebc00746c38f56) (w 0x1b4e3ce800e8d9f 0x3a36cc773001d 0x1bf400746dd8f3e 0x1bf63b0800e8dc7)) (q (w 0xf02007c713001d 0x1c1e0400d801a 0x2e00583c0800f 0xa921e0c5bf11e1) (w 0x20cc19846b18d62 0x2672389c2ff0fe2 0x984346473980a2 0x9cc13b819d04c6)))))) (q (q (q (q (q (w 0x1d8628d88d08e9b 0x344304773880a 0x1e0e3ef80070016 0x146c20283650755) (w 0x3d407588608f2b 0xbfc07382968f33 0x1e7e2f584f88f3b 0x14fc17b47a3839a)) (q (w 0xa1414584d504d2 0x14740d585c30b16 0x14f420085708f57 0x124c24e800a8f5f) (w 0x23c618387f091a3 0x183446182f70511 0x9ac145499d8b3a 0x21ac42949bb8356))) (q (q (w 0x101429483a890a7 0x111c22587b0937b 0x14542a98572937f 0x18cc11983289383) (w 0x1dfa4e1c6051146 0x1fa24e2c30305fe 0x26724e3c6410c7e 0xfdc25d499d8b12)) (q (w 0xd3a4e5c49d1393 0x109c41589cd882a 0x98c0938094939f 0x1c4e1638712812b) (w 0x237e12f88df0fe1 0x72445b49d185fe 0x270431884f50a7e 0x147426485e30aa6)))) (q (q (q (w 0x914127894c93a7 0xd024a6c343067a 0x8414349d58622 0x187c109885693af) (w 0x177c47b48578c42 0x6ec0e0868c93b3 0x1a3630286328383 0x93e1278245040d)) (q (w 0x77a4edc59b087d 0x1a324eec1930322 0x128c3c149df8bca 0x278e304861e93c3) (w 0x13924f2c3cf00ed 0x3541a249e7837e 0x12943c149e98182 0x3436049eb8956))) (q (q (w 0x1b3a4f6c0070016 0x27be3f180070016 0xa5a4f8c31b067d 0x3fc41649f381c6) (w 0x27d62f28638905b 0x21823fdc5c50ff5 0x241a4fbc0fb01fe 0x150c41449078206)) (q (w 0x5e60bc89f093f3 0xa224fdc3890015 0x6440f049fd84ce 0xb944fe49ff8326) (w 0xbec14a4a018b7e 0x28162a985789407 0x22f2503c04903c1 0x18d2504c5bf05ca))))) (q (q (q (q (w 0x17143e24a0b8aa6 0x283e1c084f2941b 0x2832508c025069d 0x17b41564a0d8b7e) (w 0x17942a984fa9427 0x27b63c589ec942b 0xd4250bc5591145 0x150c1104a19801a)) (q (w 0x8ec11e86829437 0x155c0e784f48477 0x1c00586d2847b 0xcea341c7cd001a) (w 0x167c2794a1d8622 0x144c1c085530886 0x25642cc8638943f 0x154c50a8a1f09e6))) (q (q (w 0x10f231cc3810bd2 0x1b7a4acc5ed120e 0x10fa50ac5c50182 0x287e2f683830206) (w 0x266a510c30f1369 0x266e1288247061e 0x18e2511c1bf03c1 0x181c3c146398a26)) (q (w 0x144c2a988e2944b 0xea2513c5531336 0x1e0a514c5130702 0x182430e4a2b87fa) (w 0x28be2a1861c945b 0x2842518c2070dae 0xc9c4da4a338016 0x226e44d8330946b)))) (q (q (q (w 0x344f74a3783c6 0x196c08849ef8fc6 0x81a51dc6951473 0x1f8a51ec251048e) (w 0x28fe29885350c5e 0x2862520c59d0515 0x279a50cc37b0706 0x3041a849e78bae)) (q (w 0x291620887fa9487 0x13e4279822f03a5 0xea400d83a0948f 0x292e060842a9493) (w 0xe8a4ebc9d70511 0xffc1d14a4d805e 0x10ea1ffc05506be 0xd4a527c3830206))) (q (q (w 0x120c3f94a518832 0xbfc14b4a538a82 0x70c14a4a5581c6 0xa9a0e1c5d705fa) (w 0x128c21c42fd838a 0x29662a784e294af 0x13be27984ef09e9 0x13ac52dc3e3071d)) (q (w 0x297604e813a89d7 0x23c048801500ed 0x297e1f984c280ef 0xf841c94a61893e) (w 0x29962db842a94c7 0x24124c8c99101b9 0x3240914a678702 0xb844844a6980b2)))))))) (q (q (q (q (q (q (q (w 0x16fc1474909861e 0x29ae2f388cc851f 0x1fb2536c4b50c3d 0x29c63038a6f8b76) (w 0x48406e800900cd 0x251a539c941023a 0x29d60c589a39346 0xc3a53bc0f90239)) (q (w 0x154c4cd4a798a7e 0x18ec3ac4a7b8bc6 0x125c019838e94fb 0x209253fc43d087e) (w 0x1c033482581e6 0x2a0620584010016 0x15ea4afc03112bd 0xc408f4a838a7a))) (q (q (w 0x3e421e4a858556 0xcec2b48828950f 0x15a6466855b134e 0x752544c5490c41) (w 0x2a2e01c822f09e2 0x2a3607c8879087d 0xe3a547c05106a5 0xcf2548c43d07c2)) (q (w 0x48a549c913061e 0x237254ac11d005e 0x164c26c4a9784ce 0x17141444a998b0e) (w 0x2a760d782849537 0x2a7e29f81af09a9 0x168c31184d10859 0x134614282890b3a)))) (q (q (q (w 0x223a311c4c909a9 0x104421f488f8466 0x2a8e1b084269543 0x13ba552c03503a9) (w 0x13be2ee850b0992 0x16d429d880111c9 0x17ee28f85fa954f 0x18d4319888f116d)) (q (w 0xc2c42e4aa990d6 0xa9411181d49557 0x2aae55588bc955b 0x15ea557c4790c41) (w 0x29343fc4ab1880a 0x108c23b800b07e6 0x12ea211c38308de 0x2ace24b8a4d87e6))) (q (q (w 0xa5255ac4050985 0x109255bc193032a 0x8c2144ab986c6 0x2af62db8abb884a) (w 0x43c082815f097d 0x177c231843d013a 0x1eb20afc46508be 0x12fa55fc6330c7a)) (q (w 0xaec55f4ac18316 0x118c233813d0266 0x2b0e0c284be957f 0x2b043c08abf0e22) (w 0x117c23188230f52 0x2740af86fb01e6 0x177c2318465087a 0xa241358a1082bf))))) (q (q (q (q (w 0x11343c94ac5850a 0x117c2ff4ac78f36 0x2641a24ac988c6 0x16dc55e84291597) (w 0x2b1a55ec45f08ca 0x2e44e84ac79592 0x4bc09887110e46 0x4be22f846308ce)) (q (w 0x2afc098c17f097d 0x117c56087810e22 0xb240978ac308c6 0x16e42d9875f0f52) (w 0x2b043c085f90b4e 0x2b1c37d8abd0f2e 0x1e6c22f84630ee2 0x4c437d412f82be))) (q (q (w 0x4c622f84630892 0x19bc0ad8169097d 0x39c24684330d7e 0xd2c1a481310e46) (w 0x176422f8463024a 0x2af43cb41258602 0x2b0437d4125824a 0x1e0455e87970892)) (q (w 0x4bc2ed87ad024a 0x118c3b8815f0f36 0x156c31a412588be 0x4c60658aca825f) (w 0x4c40afc5c10851 0x117c2318ac08b4f 0x27a42e284288cdf 0x117c23284550f2e)))) (q (q (q (w 0x60404e81048d7f 0x118c23284bf131e 0x113c3cd4abd88be 0x19bc37d8abd157f) (w 0x4943d2863b0f5a 0x2b0e22a8796957b 0x109404c802301ad 0xbac22f84650852)) (q (w 0x11543cb85bd0c3e 0x117c2338abd0f52 0x1e9433786fb0d7e 0x2bc388466f824a) (w 0x119c3f646bf84ee 0x16ec3d48abd88be 0x19bc3c086410f52 0x13ca092c1250f4a))) (q (q (w 0x20c0b3466f86fa 0x178c2a9862e8107 0x169e20885a6958f 0x53a565c63f0f59) (w 0xd1409a800700e2 0x263c56540718f42 0x6140bf8134829f 0x12f41fd8006959b)) (q (w 0x2b3e079849b0ff2 0x12f624b83f30979 0x2b3c09a80c300e1 0x1c625e87a1068a) (w 0x186a507c5e9141d 0x18145374acf8b76 0x19043d687a915a3 0x18d2569c7810c7e)))))) (q (q (q (q (q (w 0x2b5e2ac8ad5893a 0x4d409b800d0576 0x11443c984051106 0x11e4240847d0f2e) (w 0x18fc32087ad0f52 0x1c1a24ad98f42 0x2b761fb8adb801a 0xb1c13b86b71061)) (q (w 0xd1c1a5825f0172 0x2b6456945a98b52 0xe8a35bc1250f02 0xfcc1bd883186ca) (w 0x3cc09a847f000e 0x1e6c3c980590236 0x2b343d0844708a2 0xadc15d833c95a7))) (q (q (w 0x62c04c81490272 0x256e2dd895a8293 0x2b4e0a48ad30689 0x1e4a56cc4470f35) (w 0x111c228879b0ff2 0x2b860c5811c95bf 0x26ea571c0b904ed 0x27408e49bb8b86)) (q (w 0x1e5c0c5814915a6 0xadc17181388293 0x2b960be811c95a7 0x4d2573c09d15c1) (w 0x1e4a0c1c18302fa 0xd14091844b00b2 0x5240988ae70306 0x4d2574c1250d6e)))) (q (q (q (w 0x1e6c4a080f308f6 0x2b9c1a2818315d2 0x49435b81490262 0xe042648a468293) (w 0x18ec3d641838bd2 0x2b9e10c81b4948f 0x2ba629d82eb0c41 0x1e4a575c061023d)) (q (w 0x17a44104aed88a2 0x2bbe175861e9043 0x1c425e89290019 0x4943d084510f26) (w 0x5242d340718292 0x169e30287ec897b 0x62c25e80710f2d 0xfcc00640718d6e))) (q (q (w 0xd8c0c584c5068a 0x1e4c098842706b6 0x1e84223844b0f2e 0x12f62008adc8263) (w 0x1e6a56ec4470f2d 0x1adc09280710262 0x215409c40718292 0xa342ce826904d6)) (q (w 0x4c617285bf024a 0x115c3cb86df0f25 0x127c041414988aa 0x341038181061a) (w 0x120423e8609026e 0x2743d086210c3a 0x6cc0d783450a76 0x4942df82e50262))))) (q (q (q (q (w 0xd1405081488107 0x1c437d85c30366 0x1e5c208879a813b 0x4c622a844f0292) (w 0x4ec51e8ad302f1 0xa2c134826b0272 0x2742e1863b0f5a 0x4943d080830f52)) (q (w 0x2762e189d68107 0x2b4c0678139057e 0x4940418099068a 0x156425786348107) (w 0x110c55a838e819f 0x4ec52e81870142 0xc6c2ac8553026e 0x12642f286330c5e))) (q (q (w 0x38c17d82968293 0x5e40c38723067e 0x4dc18d890e82f3 0x97c37d85cf02f2) (w 0x1afa0bcc7710ebe 0x1a140bc82c305ce 0x18042c286570d22 0x28840fe82510292)) (q (w 0xd2c3d085e50932 0x1c437d85cf069a 0x1d7c2d5877104be 0x2b0a041c1250106) (w 0x4da0a4c53b155e 0xbac1748a3d0216 0x18ec3d48149056e 0x1bec3d080830f5a)))) (q (q (q (w 0x1bec55f812500e2 0x19043c0408380e2 0x20e3d48083024b 0x1e5c0a4c5bd1341) (w 0x1bec04c80a108aa 0x2ae204cc08300e2 0x1e6c20885bd08f2 0x115c22787970f26)) (q (w 0x16f43f640a188aa 0x2841a2417988f2 0x26404180710df6 0x54c00a811a80e3) (w 0xfe426140838186 0x28629085fc8133 0x54e21e83e1087d 0x218a15fc40b0989))) (q (q (w 0x97c4f942e788fa 0x195e0bf811c867f 0x16c405c893d04ed 0x10aa35bc3470696) (w 0xeaa35fc4290796 0x1e8425e47ed87fa 0x1fc42ec889c897b 0x1c8c3cd82ff01ce)) (q (w 0xd2c1a484a10932 0x248c3d248558916 0xcfa038c07110c7 0x13fc2fe433f860e) (w 0x24f623b8426921f 0x10f24ebc5b91071 0x10ea4f9c439006e 0x2ae607f83898712))))))) (q (q (q (q (q (q (w 0x120423e81350016 0x177c2fb4abf8012 0x2bc62ef889895a7 0x2a579c5b31091) (w 0x131423183dd0802 0x118c4424af5897e 0x97c2d78276910b 0x2be62e086de95ef)) (q (w 0x2bee30484670271 0x23562de80c711a9 0xeaa57ec2d304ed 0x2af409c4aff87ea) (w 0x11e457d861f056e 0x2b7403880090b7a 0x1eb255ec9230f4a 0x12042dd863f0b4e))) (q (q (w 0x169e49187a5157a 0x12042d38ae90f01 0x166c30f45a7957a 0x110c1e489fa957b) (w 0x4ec24d80ff0982 0x16442cd860908ce 0x16f456144678012 0x188423389fb8c3e)) (q (w 0x1e84240818705d6 0x126c09a44678df6 0x60425f4add88c6 0x4cc15b89fa95d3) (w 0x2456e8afb15d2 0x2ba422f8abe95d3 0x243d0846715ba 0x277c3d644678df6)))) (q (q (q (w 0x4e4574c2bb0c7e 0x2ba257dc00915ba 0x119c3c0800915ba 0x2bec232814e95d3) (w 0x4cc07f84670f02 0x27ca099c00915d2 0x27ea0a7c5910b36 0x53c24084bf028e)) (q (w 0x169c3cd81330df6 0x4ce03889230f4a 0x1e0409984991595 0x248c3d2807108ce) (w 0x1882099c5a70f36 0x120415b814792d2 0x2b74566813b0016 0x1e84231849b092e))) (q (q (w 0x2afc25f413b8012 0xade00487a1159a 0x1eb4560863f0f01 0xadc232845f131e) (w 0x1e6c09980f70276 0x248c3d280710b4e 0x4ee12f85848267 0x10a215bc25f04ed)) (q (w 0x161c063846388f6 0x104421d843f15ba 0x4cc32087a888cb 0x1e5a233c9230f4a) (w 0x112c228879b08ca 0x11960048033005e 0x112c3cd80f70241 0x1dca232c4650316))))) (q (q (q (q (w 0x169e232879300a2 0x1e5c09080f715b1 0x11943c980510b4e 0x2b7441644658316) (w 0x2b2409a844f0f36 0x1e0423286fb0012 0x1c449187a508ce 0x2c23f8af48b4f)) (q (w 0x291a4b4c7a114c2 0x1bec227879b105e 0xd741d1482f88ca 0x126455a49fb87f6) (w 0x42431d87ad157f 0x169c417818708ca 0x4cc3d484670f02 0x42603889230f4a))) (q (q (w 0x61c084812d12d1 0x1c423387810b4e 0x42422b87928213 0x119c3c084650df6) (w 0x1c649187a500e2 0x20fa084c2e5108d 0x62c092412d85ca 0x2ac41148570824b)) (q (w 0x1ea4423853b0dae 0x2bb43d08405024a 0x1e6c22587928267 0x20ac213841106c2) (w 0x11960998797019a 0xe8420a803306a5 0xd84469889f0032 0x115c3c984050ee6)))) (q (q (q (w 0x170c23286fb1586 0x119e20888d288cb 0x113c3cb87930f36 0x12f22d3c45508ae) (w 0x10041fb84bd8016 0x14ec30d84c50c0e 0x124c523482f8f42 0x12fc20083f7097a)) (q (w 0x20aa4b4c7a1098a 0x1e5c3cd8a478822 0x2a8a561c4510896 0x25a43d44ac9819a) (w 0x11962e18465105e 0xd1402883830751 0x1e5c09984c4905f 0x1194202859f1056))) (q (q (w 0x167c415879715da 0x169c37d413388ca 0x1bea099c5c30266 0x146c3c984571586) (w 0x106405141338266 0x119607680bb04d6 0x169e3fc88710015 0x10a2438c4990975)) (q (w 0x2c56d4969882a 0x7bc11583409587 0x14ec5164acb8486 0xfdc3d084bc945b) (w 0x2b0a566c3c7097b 0x3dc1c447a18f42 0xdb41a284970713 0x11dc4b384650f42)))))) (q (q (q (q (q (w 0x1bec3cb879b08de 0x2b0e22b84510896 0x1bec20a805906a5 0xcc4f4813115f2) (w 0x170c3b983610742 0x1e52098c51b080a 0x119441789e980b2 0x115422386fb0f36)) (q (w 0x101428d81310f2e 0x1c40998ac30f26 0xe0c4fd85a68263 0x2be2099c05101ee) (w 0x132426c45a7882a 0x10442118424905f 0x61424081508847 0x124424b87a082a3))) (q (q (w 0x124c305846893f7 0xf741ef86349587 0x2b6e2098ac295b3 0xe8256ec9f306a1) (w 0xd841d04ae986fa 0x18042c2869095db 0xbec31780e1052e 0x125c31a85e5131e)) (q (w 0x2bd61a6834b0822 0x1e6c22781250df5 0x156457a849d0986 0x1ea43d0863b0f5a) (w 0x173c23c846f08ee 0x1e02092c5ab04be 0x6140c587110b52 0x1ade16986b68b53)))) (q (q (q (w 0x11f423f87a90e22 0x1644184af588d6 0xdec07b80ed068a 0x1c4423987a115be) (w 0x11443c987a90d6e 0x115437d84470f36 0x4943cb8af508d6 0x24cc3d0483184be)) (q (w 0x16a457a883108e2 0x111c22a879b0df6 0x11ac12f81250f2e 0x11441f98792824b) (w 0x11e423887970f42 0x11cc3d045a9878e 0x1adc3c9871107e6 0x1ea41e3846b08a2))) (q (q (w 0x11bc56645a98b52 0x97c09285a90f2e 0x161c55d8344824b 0x10ec21c80f701da) (w 0x112c37d879b0822 0xfcc1ed879308ae 0x1d7c09284bb07ba 0x39c44e88f0868b)) (q (w 0x1c8c3d6879b0b53 0x122c24f849d092e 0x173c1a58349068a 0xd242d443458ebe) (w 0x1e822d4c5cf0696 0x4940bf84951252 0x1dc409883450ebe 0x113c37d844b0f26))))) (q (q (q (q (w 0x1e840c589288d6f 0x1eb442a84930f02 0x1bec35b87230b52 0x494225844f0f26) (w 0x1dc409883450ebe 0x16f444a45a98916 0x1eb43d0863b0f52 0x1e6c20884990922)) (q (w 0xd143af81250b52 0x186a2d4c7710262 0xf2435bc4250b36 0x21ea388c5bd078a) (w 0x20c638887a10826 0x1eb42008adb0979 0x12ec41887a90c76 0x49403883450b52))) (q (q (w 0xd163b881310ebe 0x3843488307052d 0x209421e85850e46 0x11a43d685910c02) (w 0xd341a584171586 0x16ac12f85cf00e2 0x1dc4098875f024a 0x115437d84470f36)) (q (w 0x1e82038c3450f2e 0x1d7c0928071149a 0x11443c987710262 0x1e6c4fd83450f2e) (w 0x1c61a28797088e 0x18fc262818b0f01 0x1d7c09284990f5a 0x111c3cd87710262)))) (q (q (q (w 0x1c41fd84550df6 0xd143cb84510f26 0x1e4c03883fb0976 0x4941a2879708a2) (w 0x1c63b881310ebe 0x17d2092c18b0985 0xc0414b41318a42 0x1c60388862868b)) (q (w 0x22621a5c41713e5 0x177c2fd434d8a42 0x12f6164827488d3 0x256a2d4c4191041) (w 0x149445745f58c0a 0x1bee17888468a4b 0x2bb2391c3f50af1 0x1d7e1bd83f50a36))) (q (q (w 0x46a3b8c55d0ae5 0xe3c21c478180a2 0x1e5e06688508f27 0x10923d0c4170879) (w 0x154c26e47a988ee 0x136457384d28f5b 0x7ca418c58d0b3e 0x2f42d34855839a)) (q (w 0x218e02881208b4f 0x3d4542487b81ea 0x204c2ce8632912b 0x168c1544813864a) (w 0x11e42de84249133 0x22be0e682aa913b 0x23c606685c50515 0x17b401880331519))))))))) (q (q (q (q (q (q (q (q (w 0x27ee2f088f69267 0xa2a542c5ed11ad 0x482546c2670b86 0x12643174acd80c2) (w 0x285e24e8a1695b7 0x1a6256fc1ab1519 0x1f040058007001a 0x2ec064869895cf)) (q (w 0x10f41c58a5095db 0xa1a528c5e90876 0x20da57ac1ab04d2 0xcc1c948378482) (w 0x2bee1d083ab07c6 0x6d2580c5e309e5 0x6044f84b03804a 0x2c00686e293e3))) (q (q (w 0x4e2582c707000e 0x21ac53541398576 0x87415982068577 0x7b2535c61f0c36) (w 0x7b200ac01d002a 0x119a583c021002e 0x105c52b44678b82 0x4e40b24a578bca)) (q (w 0x59607c843a8273 0x12f2413c477104d 0x1cc225ec191032a 0x16bc25e4b098a42) (w 0x3ac4ca866a897b 0x1cea585c26701ea 0xdcc2724b0d8a3e 0x13960cb81930baa)))) (q (q (q (w 0x19aa587c0f9087d 0x133c4b14b1180a2 0x64c5034b1391e2 0x40c4254a078322) (w 0x2c5631d87449097 0x190439b4b1791d2 0x2c6258dc94f1633 0x99c58d80351332)) (q (w 0x1cea58dc8e90e8a 0x24ec1454b1d8a36 0x2c6c33580c1082a 0x171458b874904ce) (w 0x35454b4b1b8e7a 0x59254bc73d1636 0x19043a241658932 0x1bca58fc8e91637))) (q (q (w 0x1d145858b2188aa 0x1cdc4cc8a9711d2 0x2a5e58b8749163e 0x18143a1898512b5) (w 0x1bcc22b8b1c930b 0x1d143a189a30316 0x2c5e54b874711d2 0x1d2252cca590e81)) (q (w 0x1d144c28b1d8c7e 0x1cdc54b874711d2 0x18fc39b4985962e 0x2ec064866a952f) (w 0x16fc31e8746962f 0xacc3a48737050e 0xc7e133831f0616 0xbbc45f8b190e8d))))) (q (q (q (q (w 0xc7c10385c3050e 0xab44c387430356 0xc7e474874504ce 0x2c660d4801703e5) (w 0x2aac4358b1d0e6d 0x7d4141827f0346 0x2c64335802f03e6 0x23a43a28743053e)) (q (w 0x1d1a141c097130a 0x2aae26b853b0c82 0x2aac39b88bf0139 0x71433581a90046) (w 0x25c14182a7006a 0x1d141338743063e 0xc5a04ec98511d2 0xa8c58c866b005e))) (q (q (w 0xa0e04e8985012e 0x22fc151c31110d1 0x99c3a181ab050e 0x2a5c141809d0b0e) (w 0x179c3a488e90e8a 0x1d1a04ecadf013a 0x179c3a48a010c76 0x1d2454b88e90e8a)) (q (w 0xa0e47487450bce 0xa0c4c38b0b0de5 0x3f4522866a862f 0x1cec39f873d0206) (w 0x1d1422b844f08aa 0x73c48d431f91d2 0x261c18f83169237 0xc7c37942838506)))) (q (q (q (w 0x1cfa18bc9871616 0x1d1418b85ed089e 0x111c39e4aab91d2 0x2aac37980cd15bf) (w 0x1cfc47487450506 0x2522141c3170bda 0x287c03143178aa6 0x115439e8a450822)) (q (w 0x27447487450de6 0x19ac53381d4943f 0x3e402c80510556 0xa0c04e8267143e) (w 0x12cc1d5409d8bda 0x104446b836111a6 0x1d1422a831f0e7a 0x170c2f6898511d2))) (q (q (w 0x47c0998b168507 0x1d0c14186f301f2 0xe74525873c8507 0x1bcc20c890508aa) (w 0x13402a805f0cd6 0x1d142e18283013a 0x12d408e404d91d2 0x1044066882b087a)) (q (w 0x1144379873d01f2 0x17b4026873b08ae 0x1a026c8e90e8a 0x2254335805915fe) (w 0x11dc4b18595082a 0x334551836108de 0x112c379873d0e76 0x13439f844f088e)))))) (q (q (q (q (q (w 0x23a43a282670e86 0x1c335404d930a 0x127402ac8d1001a 0xa0e4998120813b) (w 0x89410382bd12b5 0x62c1a1833d0782 0x225a18fc74305ca 0x8fc3a481dd0d1e)) (q (w 0xcc39886e712e2 0x64c01e804f0096 0x12e07b8191032a 0x2c0eec5411051) (w 0x228c1a583e305ba 0x179424c89711386 0xe762df804d0e86 0x18fc474c8490e89))) (q (q (w 0x16fc401839d0e92 0xc7c39b804b01ee 0x1d02025c04d0e6a 0x141c281873b0306) (w 0x1e5a0c1c4ff0e62 0x188a1cec5bf08f2 0x14043a081ab0a76 0x270a3cbc4ff0b7e)) (q (w 0x3cc562874905ba 0x10dc21a83ab0c7e 0x1844de8405023e 0x13fc0c187970e76) (w 0x1cdc0258b170b7e 0x19aa0c1c04d063e 0x18408f80ed13d2 0x179424c868c886f)))) (q (q (q (w 0x2adc3a482fb0f2f 0x173c0ca8193112e 0x10dc31c8a589007 0x1cec2f284991146) (w 0x1b2431f84510e92 0x64c0c188030d26 0x1cf40258b17032e 0xc7c39b85cf073a)) (q (w 0x138a025c04d0e6a 0x23a20c1c6930d92 0x2c32025c5bf0096 0x1cda18fc4ff09ca) (w 0x1a5c47682e5112e 0x1d243a0831f0d96 0x208c44085fd0bba 0x1cfc2df81950326))) (q (q (w 0x10de02687350096 0x2b7a31cc5a30515 0x12c39f85bf085e 0x21ca025c4370e8a) (w 0x34335442f8942 0x21ce00384378016 0x119a474c04b1641 0x119c39d48ed88f2)) (q (w 0x11e422784570e7e 0x12c37988e90e7a 0x24ce22a873c91d3 0x1d124c2c53b155d) (w 0x1d124e1c8e90bfa 0x1d1250fc8e9121e 0x147e4e188e90a3e 0x1cfc2ec80e50531))))) (q (q (q (q (w 0x78433a87eb1092 0x64c28f873b0092 0x13439a8191032a 0x1d1402586f30b7e) (w 0x270c5848a1f11d2 0x2312025c8e90e8a 0x5f419e451f835e 0x270e2088af891d3)) (q (w 0x287e2a985e31199 0x3dc522c0ed0cd5 0x1d042e3894494b3 0x251602687350bae) (w 0x1d22533c3cd06dd 0x25843794aa38c7a 0x277417d80490472 0x1a5c33e8ab713fe))) (q (q (w 0x149c27287310d96 0x1cec3a085fd09fe 0x13439a883511f2 0x23fc39f89450b72) (w 0x220444b87488a4f 0x13439a81950326 0x13629387370b72 0xc7e285831f0e81)) (q (w 0x1b2418f88391545 0x149c39b804d0d26 0x1cfc2dc804b0e8e 0x13a43a0404d91fe) (w 0x2c6a18fc54f0aa6 0x12e0258747009a 0x1d12274c3e70015 0x16e60268527889e)))) (q (q (q (w 0x285233ec44b0e89 0x30449946cb882a 0x24ca41cc04d0e8a 0x1d1441c866b01aa) (w 0xd842114839809a 0x115422b873d0e76 0x1cfc2e188390e86 0x108e02687450b72)) (q (w 0x1cf439d84110dbd 0x1cfc211845508ae 0x1343a285c30b72 0x62c52c811c8847) (w 0x12c39b896706da 0x4745348a448b73 0x114439d81330316 0x1d143a185b90e7a))) (q (q (w 0x16e60258737009a 0x1cf422881330e75 0x1d0c2dc80cd162e 0x2c422dcc04d0e8a) (w 0x3340c5812314d2 0x111c39d873d0d96 0x1d142dc873f0896 0x12e0258737009a)) (q (w 0x12e02584230de5 0x244c45f830f11e5 0xb4c387404d9526 0x65405280c704f6) (w 0x12c39985af0322 0x9ec57c873a84f7 0x118a211c73d10be 0xb4c387867d0b6e))))))) (q (q (q (q (q (q (w 0x64413d842304ea 0x1614206885f0e7a 0x65c02587330b5e 0x4c4398427b832a) (w 0x12c25e87328263 0x1cf44fd85268847 0x4c2231c27b0de6 0x13943a085dd140e)) (q (w 0x1d142db88a10e76 0x1a4c364867b089e 0x6540c980e50532 0x274c53c89c081cb) (w 0x18ec3a0874904aa 0x1d0c48787450a02 0x1d042ee88a68263 0x1cc428385050e8a))) (q (q (w 0x1312098c4ff0262 0x12f6202847b030e 0x1c3c07281310e76 0x1cd413c80a5015e) (w 0x1bcc211873708c6 0x6542c2840d04f6 0x1ccc2d781970322 0x39642f873d0096)) (q (w 0x23da098c5590e45 0x184c13a427b8bb6 0x1ccc2d78191032a 0x39642f80e50096) (w 0x220a211c1ad03ed 0xd8457d4463880a 0x11dc237809c8a03 0x62c20284c50986)))) (q (q (q (w 0x1d2439b86f30e76 0x18ec320844f0896 0x1d0204ec73d0e86 0x20d439d84e511f2) (w 0x1d142db80e50d8e 0x1d14487873d013a 0x111c3a2409d813a 0x27604e80e59246)) (q (w 0xb0c38784810c3d 0x65413c82750172 0x12c39985b10322 0x149e40f867689cb) (w 0x161613a868713b9 0xcf41a082c30472 0x12c3998191032a 0x1af421787488b73))) (q (q (w 0x39439e809d0e8e 0x39c38f804b0e66 0x10be0ca81930532 0x1c4424f849510e5) (w 0x1d0c23c84c5097e 0x1c7c217873702fa 0x6540c9829901ce 0x2743a380e50e7a)) (q (w 0x2af44d0442f8de6 0xb0c309c5bd08f2 0x217c4218275014a 0x6440ca842f0d22) (w 0x2743a380e50e7a 0x1ccc49187450b56 0xf74262442f8096 0x1a1e0c58ac10cfb))))) (q (q (q (q (w 0xb1c1e687370016 0x181c335870f113a 0x32c06380bd0b36 0xb0c3098aaf0c3e) (w 0x16f402587330e86 0x1d0c53a461388f2 0x124c3a180548d7b 0xaec34683e70a8e)) (q (w 0x20143f9821d10d6 0x11e42de87430bce 0x1af439b8b1d00ab 0x39439e809d0e8e) (w 0x1cd437989230e8a 0x248c3a2844f085e 0x3962f5891a813b 0x2742e685b50e89))) (q (q (w 0x17342858744885f 0x17dc04e85d50e82 0x17343a285c7085e 0x2bc439f409d813a) (w 0x10da217c519013a 0x12040c284910106 0x20e04e873f0e86 0x21ca21bc0570245)) (q (w 0x1641d345c78e86 0x3b42d445d586ca 0x216c20b84e88b53 0x3dc4af88210876) (w 0x13cc2ea85a90cd6 0x1d0c2f484c90702 0xa62274c09d0e7e 0x38407c87350b9e)))) (q (q (q (w 0x27439f81950326 0x20a2eac42f0e8a 0x12040c28497028e 0x16442cd870f087a) (w 0x184c39e84e50172 0xb0c13c809d0e7e 0x1d142d5819104ea 0x6540258733085e)) (q (w 0x15ec1ef85648107 0x13a439d41478ae6 0x13a621787450a0e 0x1d240be83070e3d) (w 0xbec50f85b90bef 0x1ccc21787450b56 0xf40f045b98096 0x294349811f0cf6))) (q (q (w 0x64c2dc88111156 0x173c02587330322 0x1cd4274842f0e8a 0x17dc1a044e98d7a) (w 0x322dcc2fb143e 0x19ac528843f07c2 0x104421486bf08ea 0x47c39e804f00ae)) (q (w 0x16e440880a50172 0x1cc412a88910e1e 0x1d0c0c985e909d2 0x1cfc02587330322) (w 0x16ec2178745013a 0x2b82274c6bd0e6a 0x17942b445b9814a 0x5f438f83070e92)))))) (q (q (q (q (q (w 0x16e440882fb0682 0x6443a1819304aa 0x27439f804b0e66 0x1cd42dd842f0e8a) (w 0x179446645698d7a 0x138c2a786290e92 0x204434282fb0d8a 0x6440ca819304f2)) (q (w 0x16ac04e873f032e 0x1d142e7804b0e66 0x7742e345b9885e 0x156c2ac84a3134e) (w 0x1cfc3a188cd13be 0x18a427141dd813a 0xf44ff86750d8a 0xc1c38f817d0236))) (q (q (w 0x140c2e781970326 0x77208dc42f0e8a 0xbec08d87490bca 0x16e4052809d0e7e) (w 0x46e21787450a06 0x22ac348885f0105 0x15a4398811b02fb 0x1cd42e784e90e82)) (q (w 0x10bc3a281930d7a 0x46e2dd804b0e66 0x1d140c985cf02f9 0x5f60258733085e) (w 0x12a453583c70b8d 0x18bc25188b50646 0x18142a98a1f0576 0x17242e587490e82)))) (q (q (q (w 0x17b421787450e86 0xc7a0eec09d0e7e 0x1a141b8862f0d8a 0x181404189710932) (w 0x17b40ee863f0e92 0x65c0c9817d0e6a 0x10bc3a2809d0e7e 0x20e08d87370b76)) (q (w 0x1cfc31f87970e91 0xbec2178745013a 0x20e08d87370106 0x181c3878a5d02a1) (w 0x1cf427280b90c12 0x9d405282c30c26 0x1754348885f04f2 0x6542dd808301e6))) (q (q (w 0x16ac04e873f0322 0x12c399842f0e8a 0x46e012836e8107 0x5462a084010af5) (w 0x115c39e88ed0e75 0x1d1404e873f08aa 0x20c379817d885e 0xb1c11f85848107)) (q (w 0x62439b870f0dce 0x2ad4398818b030a 0x16ac0c881950a52 0x12c399842f0e8a) (w 0x130a041c08309fe 0x9e60c481dd8816 0x24d423e84710b8d 0xc7e04e873f097e))))) (q (q (q (q (w 0x1d2402a84510e79 0x1fac401863f0e6a 0x1d1404e873f0d0a 0x1cdc041873b085e) (w 0xb1c13a831f0316 0x62c0c287370e1e 0x16ac0c88195063e 0x12c399842f0e8a)) (q (w 0x20e208814880ab 0x1c441fb87ef0b8d 0x115439e84790976 0x10bc3a280550de6) (w 0x13140c58a9680ab 0x1d242e3847d0802 0x1bcc24c84970922 0x1cfc3a3805502fa))) (q (q (w 0x1562178745013a 0x5f602a842f1635 0xc7e02a842f1629 0xd2c3178553071d) (w 0x10042e3860b14ae 0x2ad4191c4c3126a 0x5f439b84990316 0x1cfc18f87490bca)) (q (w 0x179419144e3813a 0x27439f8499156a 0x242a191c31f0e92 0x1cfc18f87490bca) (w 0x61c38744e5813a 0xc5439a8811015e 0x1d140c8819305f6 0x13a60258733085e)))) (q (q (q (w 0x1a142bd86c51029 0x9d42e584010a8a 0x156416987410b8e 0x18d4387854f0aa6) (w 0x64c24c81871442 0x16ac0cb8191032a 0x1d1404e873f0bca 0x182c0258733085e)) (q (w 0x13a4272860d147a 0x15427186f30646 0x1cdc3a1831f0e92 0x334576404b82fa) (w 0x2762e088d280ab 0x28b20bec3c70e21 0x17b442541918b76 0x6562e18af48327))) (q (q (w 0x2520cbc4750fdd 0x17643ce40958152 0xc8e0b78712863f 0x273a217c6051339) (w 0x178c51344e3819a 0x13a61fb8a8089cb 0x2aa22b4c5bf1461 0x1406f45858bce)) (q (w 0x164c27d400581b6 0xed427240db89ee 0x139620284e881bf 0x1bea274c1a31411) (w 0x121426844f78902 0x28ca178c0d305e2 0x94c2bd4485801a 0x16542cb8b1289a3)))))))) (q (q (q (q (q (q (q (w 0x3044dd44fb8bf2 0x13541e5811a8b73 0x171e29d8aa709a6 0x17262a182ef0c41) (w 0x1b3a2eac49904f1 0x3722fbc0f701da 0x290a309c0090006 0x82c0d0466b81aa)) (q (w 0x3b405d811c8343 0x1b1e0c581228d7b 0x17362e685cf0eed 0x17343bd85d90f9d) (w 0x176633e84be8b9b 0x19f62f284990885 0x1b2601780330875 0x1b7e2f483811205))) (q (q (w 0x1b9e18380e70525 0x1ea1bcc6a906f1 0x12c359407b8096 0x1ace025896a8d53) (w 0x702379c04b0e99 0x12c32141c18096 0x1936025864c8c87 0x2323c04b0c8d)) (q (w 0x12c34040018096 0x7e602581f88d03 0x13d2025c04b0475 0x83c2ba423b8a1e) (w 0x433946fb8432 0x17743ed419f833e 0x3f421e45db8bb6 0x15ea2eec4190bda)))) (q (q (q (w 0x640f746738a76 0x1674445470f83ea 0x115c22987c28e23 0x1c7e0c584c48e27) (w 0x10ea391c0f91509 0x67a398ca51071e 0x4e13a82770026 0xbd20cfc1b109ad)) (q (w 0x1a9a100c1fb0402 0x1a9e1528853038a 0x2b8a03ac21f00e9 0x1ef210fc5b1058e) (w 0x1cce4df87b308a2 0x22ba39ac4510f69 0x5c1d147378bd6 0x13ba39dc363084e))) (q (q (w 0x9543aa44ef8a62 0x1a0c2868a0e8e7b 0x14c422884470f6a 0x14cc1df83bb076a) (w 0x14c420285708e7f 0x1d0e28687418a5e 0x1d1629785351355 0x1d1e269811b09a9)) (q (w 0x1cfe277873f0fbd 0x14cc29783b50e8d 0x1d263a287e08e8f 0x14bc29a85bd0c39) (w 0x112c3a187b48e9b 0x178c51f84990f9a 0x13bc3ef863b0fc6 0x1cfc3e0874d0fc2))))) (q (q (q (q (w 0x142427a44ef8666 0x2b142d189628e7f 0x17140668a950512 0x1e5e064897c8e87) (w 0x1f023cec0f90555 0xccc3a187ef888e 0x14439a47f3866e 0x1af433280f70242)) (q (w 0x248c3ef87f30d06 0xed43cb87430f82 0xccc19b83bf0776 0x1f3406387ee8f2f) (w 0x48416980f70e32 0x78c3a2803d0fc2 0x1a4c42f867b04ee 0x97c0df82950d22))) (q (q (w 0x2a5405285ab0b96 0x18ec3a447ef8a06 0x1fbc3bc83150fc6 0xcdc11c873d05f6) (w 0x1da427787d50666 0x18744bc473d8f2e 0x9bc3f182ab0b0e 0x14bc29a831501d6)) (q (w 0x48404b81228fdf 0x19ec0f1803d0fe7 0x1de40df88ab0d26 0x1d540ea85030fde) (w 0x172c39e866504aa 0xcdc17d82030472 0x1da427787d50666 0x1a3c0f145cb8f2e)))) (q (q (q (w 0x1d540df88ab0d1f 0x13fc11c803d03d6 0x1a3c14b473d8bae 0x1a3e2eb825f037e) (w 0x199407786a50659 0xa4439e81210fe6 0xcdc17d82050406 0x1e5c3b484ef0faa)) (q (w 0x8162e587df0bfa 0x199607580f50cc9 0xaac01881eb03a9 0x17e42c786650242) (w 0x17f410287790bc2 0xcdc10185cb0fbe 0x1d344bc420389de 0x24643ef84470f82))) (q (q (w 0x3e415087e30f9a 0x80c4a08333062a 0x2bf43f04205866e 0x1c643e087450b62) (w 0x48c05280c30196 0xa5c348885f0e7a 0x250407085d704be 0x48c01184d68187)) (q (w 0x1a3c0ef803d0332 0x30c2fe87df0a06 0x6fc14b86930cf6 0x97c2eb82550eaa) (w 0x250407082050ef2 0xbec29782390406 0x13bc3ea8333066e 0x22aa061c7970ed2)))))) (q (q (q (q (q (w 0x14643ef4203837e 0x6fc0718292840b 0x1a0c55f87b48543 0x2c1419b844f08ae) (w 0xed41dd83bf0186 0x30e199874912ae 0x30e06189230fbd 0x33435e8a951421)) (q (w 0x112c38386830316 0xeec3da874708ae 0x135426983b5077e 0x2c0c3a0852f0a66) (w 0x14bc0ff84d309aa 0x7fe49187df0a66 0x130c23c849912f5 0x1f04341818b0e3e))) (q (q (w 0x115c228844b0e0e 0x7fc2b7851b0f6a 0x1f7c1da83bf0776 0x18c44ab41ff9246) (w 0x16ec3f085310a6a 0x248c3ef81ff0b0e 0x2a9415440c38186 0x2a9415341ff854e)) (q (w 0x1b1a1dac267055a 0x95406143bb8196 0xefe06581228187 0x18c2277c18d0989) (w 0x19341bc45338bc6 0x135458184d286f3 0x172e05e811c8adf 0x24722fcc489097d)))) (q (q (q (w 0x16f430d464d806a 0x2272332c52f0a6a 0x104455d468f8822 0x10f2383c4790b7a) (w 0x18fc3ef471990f2 0x1d162fe87de8e7b 0x14c429a85e515b5 0x1d1c22587cc8e8f)) (q (w 0x18fc3f187410f6a 0x1d063a280c30f16 0x70613082630381 0x1f82131c5190e81) (w 0x111c3e0864102f2 0x1f34061878b0a6a 0x8163a082050e8e 0x30c3c582630e79))) (q (q (w 0x1f32061c2050fc6 0xe41c742058e8e 0x14d601081b484c7 0x12a0fcc1f90d99) (w 0x6f432340018002 0x11e4332404b8d02 0x1b362e08aba8ccb 0x237239ec3130681)) (q (w 0x6c213474184ba 0x15dc20287348e8b 0x1f7c061852f0a62 0x199633287c11246) (w 0x25e2068c0d1119d 0x199649187df0cca 0x15da39ac0611379 0x23d43da47478816))))) (q (q (q (q (w 0x30c29785310896 0x1f8c10289230fbe 0x8406c40c38cca 0x19ca06cca011412) (w 0xb941a142058a36 0x7840d081e28a5f 0x2c00686fc8343 0x30c1954531800e)) (q (w 0x199620283a08657 0x14436146738a26 0x1db4568876e8e93 0x1d5606189888e9b) (w 0x81a3b4c1d109f1 0x30c154830b0622 0x6bc3aa895a8ef3 0x26323aac5bf117a))) (q (q (w 0x62c297478b8c7e 0x1e5e31d87b88a5f 0x1ed6202851b0741 0x14242a984c91601) (w 0x1f360c288408f83 0xaea3eac5e7055d 0x30c43542bb8186 0x14ec28d84d68fbf)) (q (w 0x4fe09f83308fc3 0x9ca3f1c4810f99 0x14ca167c19b059e 0x154c39f47ef8aa6) (w 0x18ca39fc5e30992 0x139a401c5e7062a 0x3d436144e7837e 0x11f450b85309023)))) (q (q (q (w 0x30c3b7874d08e2 0x1d361f185708a63 0x134a40ac59909a5 0xc3a40fc4c90a12) (w 0x30c103430f8186 0x20860618888840f 0x1ac2186c0c30619 0x30c17946b18186)) (q (w 0xbb606182ec85e7 0xb5a41cc0c3117d 0x30c49242d78186 0x212e061892c9087) (w 0x2172403c0c3100d 0x30c4a3485b8186 0x42e061810a90bb 0x1b5a435c0c3134d))) (q (q (w 0x30c4db46d78186 0xc76061831c90e7 0x214a43cc0c311d5 0x30c00348538186) (w 0x2206061894c800f 0x215a444c0c311dd 0x30c12748578186 0x2e061800a849f)) (q (w 0x2342006c0c30019 0x30c4cd488b8186 0x15a60618568912f 0x2422450c0c31441) (w 0x30c27248ab8186 0x22be0618a3c89cb 0x29ea026c0c30099 0x30c4d148bf8186))))))) (q (q (q (q (q (q (w 0x22b606188ac919b 0x1612467c0c31431 0x30c09945858186 0x23460618a6a8267) (w 0x121241bc0c3106d 0x30c35344858186 0x1a9e07486c28187 0x1b0a469c0070df9)) (q (w 0xfcc4f748eb801a 0x2c36e48ed87f6 0x772477c007001a 0x90416b41dd831a) (w 0x23ce170830e85af 0xcf247ac3410686 0x9041258839061e 0x14a448b48f591ea))) (q (q (w 0x156c4a448f980c2 0x3400588d29213 0xd0c125830e9217 0x3c4409490f867a) (w 0x1f7c4da48138bce 0xb6441b491b8bce 0x1c006866c923b 0xc3c41b83408cdb)) (q (w 0x62c48782e905b2 0xcf41858836921f 0x20dc4ea49258686 0x24b649282d910d6) (w 0x59a097c327025d 0x20607780810272 0x23aa09cc50f105d 0x81a0b3c0070016)))) (q (q (q (w 0xc9e19383218642 0x22f2417c5291561 0x190436048eb8356 0x90c12682069267) (w 0x23ae2e188ea928b 0x251e0c382eb1249 0x18ba39ec91d0e79 0x1f7c061491d87c6)) (q (w 0x253610a86208187 0x15e2298c5310ed9 0x1df24abc4050a52 0x2c33648119022) (w 0x257e18582068cdb 0x1e8a4b1c33b143a 0x145e28b87370b42 0x9542948afb12ad))) (q (q (w 0x60439e89248f47 0xd0c125830c8e7b 0x20dc085424b91d2 0x92e12582e905b2) (w 0x7d2474c31112bd 0xd1c1ac495f8a3a 0xd660c588cc868f 0x1be2125c17f0495)) (q (w 0x20524b5c70b0e7a 0x29bc28e853b0b76 0x1c2c4a386f092f3 0x145e43385168de3) (w 0xb5e49282d71085 0x195a0f4c1e90245 0x2c438440f181e2 0xd7c1d146578e36))))) (q (q (q (q (w 0x1e64195484387f6 0xb5e0c382d690cf 0x2182492c1a71189 0x13d2074c0e901de) (w 0x11cc3c149478aae 0xfe4201878292f7 0x124c23f878292fb 0x22d445b4989893a)) (q (w 0x266e24f8782931b 0x81a4cec55d0aed 0x231410349a18a92 0x269e1e5836e9347) (w 0x1b5c0ca89651345 0x148c0f981f70446 0x1b0a0cac1ab00c2 0xa124d1c057009e))) (q (q (w 0x299a176c0c505da 0x26ae26c84d50046 0x26d62c985970516 0x21ca4dbc2150685) (w 0x10144104873946a 0x26ee47c87350316 0x135a4bdc47f12f5 0x1e0a4e0c53d06ba)) (q (w 0x242a4e7c493093a 0x1a9a4e9c47108fa 0xf6c1c940ef81de 0x2154353c3a70756) (w 0x1e6407a81ad06ca 0xd4242ac0610a46 0x88c0eb49d5922a 0x277e0fb81f313bb)))) (q (q (q (w 0x1f920fcc1f90a71 0x128440945398c7a 0x27fe200836e9027 0x1e0a500c1310725) (w 0x14fc2bb4a0787ee 0x131250bc559142b 0xff42bd4a198802 0x287e2498782943b)) (q (w 0x87a510c2fb0661 0x97c18f4a2790be 0x289e5138690945b 0x28c6238847d0f05) (w 0x12fc53084710f05 0xd12519c7b71256 0x24ac3db434584be 0x298424a8782946b))) (q (q (w 0x1c240bf8a32947b 0x28cc51a8a3c9467 0x28ce384817f0f6e 0x2244175824110ad) (w 0x28f64a3820690af 0x151c1ae88150c35 0x150c4b148158b76 0xf9c346496384aa)) (q (w 0x19b2318c6050c62 0x22ec0ff468d88e2 0xb3c3794a3f854e 0x1bce36b86d4859f) (w 0x36a09dc5b10275 0x16cc2e340db8aaa 0x290e2aa85788b8f 0x218242bc48110ad)))))) (q (q (q (q (q (w 0x6cc26c4a4580a2 0xfd42bd4a5986ca 0x181c457835d090a 0x22ba242c4d509a6) (w 0x62c1a14a5d8322 0x23062dd88c094cf 0x256c0c885990909 0x13d2242c53b0b76)) (q (w 0x6b409c45618ac2 0x1b4359413986ca 0x22bc29746b38286 0x1824464452f8322) (w 0x29ae189872a9193 0x812242c51b0909 0xb644578205880a 0x1c005867e94eb))) (q (q (w 0x297419d4a79801a 0x282417281af11d2 0x36e1be80da9413 0x290a454c35d1151) (w 0x15544f74a4387ea 0x1645224a5d8aa6 0x19be2aa866e948b 0x135253dc55d0ae1)) (q (w 0x7fa540c56f041e 0x120410882f50566 0x16842648a6f12b6 0x8a454085930b32) (w 0x16ec10284050ae2 0x2a063db851b0a76 0x1a32542c9d10e55 0x8f4103468d9256)))) (q (q (q (w 0x2a5e2cc86091527 0x2682311c5090c45 0x121c30d49a18c12 0x268431044878a8e) (w 0xbce17989a18c3e 0x2312551c2b305e9 0x136a462c549129a 0x97c10f494d842a)) (q (w 0xbce24082f2843f 0x2882552ca1f097d 0x66c13a46a38d46 0x187c2ec8a2484eb) (w 0x1c240c28481146a 0x18cc3188a1e9443 0x186c100854711a2 0x201630285bb100a))) (q (q (w 0x1d24f2c01f13c9 0x99c4ca407587aa 0x265628d89c087ab 0xbc206dc51301b5) (w 0x174c1a242f18b86 0x27062e18a58868b 0x8f215bc5ab056d 0x144c337423d8bd6)) (q (w 0x121e2dd84868b57 0x1c6227dc5b709f5 0x175c101466f8bda 0xd261a483788407) (w 0x22b21bcc5d709cd 0x16ec17944e7830e 0x206004808085e7 0x171a38cc5871369))))) (q (q (q (q (w 0x132c2fe45c78a32 0x11e430d8595084a 0x16ce2d988f70b22 0x171a040c3b90101) (w 0x81a2e3c8230b26 0x5fc53048238452 0x26d620f85c6915b 0x80a50fcafb0ae1)) (q (w 0x17842924a258e42 0x296641a85c68a4b 0x12544cd4a61883e 0x205e28d88169337) (w 0x256c10385990a3d 0x15c411486d70322 0x2aa6102853b0a36 0x2aae1fd83f3000d))) (q (q (w 0x16fc4c386f30655 0x1dea379c7a70bce 0x16c416389d11502 0x1f8c38d832f0ed6) (w 0x28cc39587b70e12 0x1e9e53084450892 0x36c521822303a5 0xfa45184a818a26)) (q (w 0x62413c82bf0122 0x8e411f86eb00be 0x2aa43d34091880a 0x298422287b7080a) (w 0x2a0639c8a808f4f 0xc1c46f82c30909 0x1f9c3db88cd0ef6 0x28cc39587090316)))) (q (q (q (w 0x111422487a70f1a 0x1212466c5b114c2 0x1e34466876b05ca 0x298422287b70f4e) (w 0xb1c510871a8f4f 0x176455248cd8586 0x28c424e8a5e9443 0x28863db8a351442)) (q (w 0x10841e1812b068d 0x199c35a81430282 0x206c198819d0d3a 0x28c41ec863105f6) (w 0x1dec2f3880508d6 0x1dac2d882c70646 0x28cc39587dd081e 0x8fc0c2871b02d2))) (q (q (w 0x62c3c681890dd6 0x1c2422287a71442 0xd1e53087570892 0x178c264850d0ac1) (w 0x232c0db81bf0fae 0x1b5c198869b0fd6 0x1dec17f85f50586 0x1e3411f83470de6)) (q (w 0x5a40c4818b0dd6 0x1e9c519872b1442 0x1edc22487090eae 0x2b321a3ca61088a) (w 0x233454243c390aa 0x1dec2dd85b11466 0x11143db83470786 0x1dac21884490e12)))))))))) (q (q (q (w 0x2644566456194c2 0x92c42b81230fe6 0x10c41e185610f1a 0x1edc1a38061083e) (w 0x16ec2248709088a 0x4e428b424b94c2 0x14ec3a683928273 0x4e429189bd080a)) (q (w 0x1dec42a8aeb0c26 0x1c6c3c682c713a2 0x5fc0c2818b0e56 0x1dac2d885bb0496) (w 0xd1c030841f0862 0x112438484450f6e 0x1124384819514c2 0xd1c53084450f6e))) (w 0x273 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150098845719447346883892655210500),(2,954862087519273109),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,51177630760659505729110241412768743430),(10,792726454290980997),(21,128450951049373550557331463),(29,64987179143083960426365063),(37,17613609726801645310645872814238875652),(38,140200686035104),(42,815235655193903188),(56,1491011),(58,130302598054029),(59,515044718053547161499015979150),(61,389300641935207681905832873525591345864708),(64,67103020661321796974485639),(65,139102651064468),(72,626472620695498760457076219945),(74,124824616379946375282081811),(76,122059683528849),(78,120960574963913),(80,2039977),(97,1148518521837527190),(103,140201625632927),(104,120960574529669),(108,626461740068109465145184551058),(109,127007486189734),(111,1148544912331448513),(114,1071984270166646959),(116,9150301217023463555192),(119,9297875169613139968124),(120,100615985504404),(132,139102986444981),(133,106114684649631),(141,954875284611965093),(146,122059750908057),(150,1139516820744904864),(151,140202632143007),(152,1148545462221480112),(153,118210990121095),(156,1139476682261569556),(157,1032478869355378396349382189109),(159,792301272474824569175759085589),(162,837758051981418645),(163,9372008966515296960686),(164,139102516822164),(167,138003609215111),(168,139103791849648),(169,1108003719927685270),(171,703177749932507118923143110676),(172,9002970490149545255045),(175,120960574963860),(178,1148536115768516761),(179,1135026966690889852),(188,16980590805),(190,139102516814029),(193,93998336402091954316001318),(200,16980082875),(201,968374537145360519),(202,1139521218791415961),(203,16980336853),(207,1062977068563013765),(208,732948758678933967724783665156),(224,2150190453584401461496005454520324),(225,11437445232199360462895),(238,14899749009),(244,8596943937406124630164),(252,4021867631414518071340),(255,74357424264358147099312296),(256,864795044384989340),(257,11437445230550093045801),(258,16980189360),(259,12483674284),(271,11363577191111229612061),(285,9076870067985174569126),(286,1044962122311065775),(295,106115355779217),(305,1035941177416278183),(313,1387141674136010772),(314,93091568025196665124528169),(316,14899421329),(317,17114800341),(318,136905774579798),(321,7932924198398115102855),(322,103366241058964),(327,1139516820744831124),(329,1396149973036613654),(333,11437512780696078565398),(336,93695551328666361425813529),(337,869295345141883030),(338,104465886920854),(342,1107989974220185750),(344,126035017979635242799349786),(347,11363739317949035880468),(349,1148557009173799084),(351,14765260945),(359,419247152002633912475140212972383449022470),(363,106115154387101),(371,16980222140),(374,815247201072816281),(376,139102516584605),(377,16979968157),(382,9076653868811560542377),(390,106115691282591),(391,140200686117036),(395,140203236335792),(398,628947897897755379059177734292),(399,11437373174605322534943),(400,1148522920018280607),(401,26296534901074886576562205),(403,140200551743647),(405,1148518522441531542),(415,93696437024583479422345241),(418,11437553318590417379350),(420,30830486416546749686530052),(421,1108007568822427783),(422,16712122537),(423,108311694327940),(424,109411205955716),(425,116008275722372),(426,124804368744580),(428,139101174423705),(439,954875284611965060),(444,108202919607636518030991401),(452,999917328669024391),(454,963883583378350214),(455,1035941177416278150),(456,1035945575462789254),(457,1035945575865442438),(462,1139528917520392345),(470,32947139699609123953328172),(472,112709740839044),(474,74357424264358147300638888),(475,113809252466820),(477,959372833770766469),(478,120406322233476),(479,959354691828908165),(480,139100369068205),(490,100617461899397),(511,923348437818286213),(525,106115624149152),(526,981902380739747986),(529,1044931881915711621),(531,120960574849172),(535,9408969986663605567636),(539,761196308224704645),(541,122060220711062),(544,1148536115969646727),(561,140201222725785),(562,968373436022988947),(563,120960709206217),(564,136905573982409),(578,139101711376572),(579,139104999809181),(606,117111478821021),(616,1062977069368320145),(619,129757942939812),(622,140203706269907),(625,8117526758668903694468),(626,119860794556553),(627,12953510045),(628,9334921796642577686697),(629,1076488417469587590),(630,1062976519612530855),(631,120960239280273),(635,16980025501),(637,1121524414615560345),(640,72241878047169870755922121),(648,136905708437735),(651,8523301086195570884740),(655,1139538264241643693),(658,139104932667575),(659,10957888426480662511636),(661,16711753897),(663,1139516821214765209),(664,1107984472836374580),(665,1148555359906750654),(666,810742502202318997),(668,1135043454063018049),(690,1144045712428351662),(692,1139548157161939118),(695,73753182904654541010337960),(702,136905640345652),(703,1044959372659425413),(706,1148539963052540076),(709,124806717800596),(723,117111478493331),(724,1040449724912705683),(725,1108012517094449353),(729,16980582613),(732,117110136447123),(739,139104932757704),(740,139102986346669),(741,959354691829022867),(742,136353804632183),(744,139654620700759),(746,140202162200721),(748,14765645984),(749,136905774579814),(750,122060220588179),(763,9371914347487110922366),(764,76170517971991645738238108),(765,136905708437705),(766,2040040),(767,14899970249),(775,74357940935341591244529842),(777,954862087519248519),(784,139104060407996),(785,134156258173092),(786,1148536116574019782),(794,140203706269886),(795,7896021713497137275014),(796,1098994319703179412),(801,1751936540138848260),(802,11437553313091718209561),(803,1787965337157812228),(804,1121526065158439108),(805,129659876868988179732037639),(806,91819959591047),(807,3514711),(808,36572293687334791498874900),(809,3514653),(810,3547445),(811,9150287705672744869909),(812,3383583),(813,3514649),(814,3514655),(818,127556839325892),(819,3416349),(820,139104663568468),(821,959376134184804486),(822,981897982156013608),(823,999917327058518166),(825,127007083512004),(828,3449129),(829,3481897),(830,1148536116573946006),(831,900800198816596040),(832,1783483730447679532),(833,981902380337037398),(835,120960172171417),(836,3121461),(838,76472712479357910354493480),(839,139102651064516),(843,3547447),(844,954843394345042004),(849,15975740591099454292000),(850,2089209),(851,70126184003803232857030790),(852,2150128559605231334346751075393563),(854,3449161),(856,1040435979809554582),(857,3166850113202627106908418604445470220431294481),(858,3416405),(859,9335151509363249291460),(861,3383639),(862,968373436425642131),(863,1098995421161300116),(864,864771401797632064),(865,1134987379439861884),(866,3383655),(867,106113140949128),(868,122060220211335),(869,117111478722707),(870,120960574963845),(871,1143994578694602878),(872,689133215487098910),(873,963850593599782998),(874,1098981675453817005),(875,139100905971886),(876,819735405523927094),(877,3416445),(878,1035908187637710950),(879,127008291610825),(880,3383679),(881,684627416702812184),(883,11437553330685045162015),(888,58337423065928743606517784),(893,1071984268623061157),(894,810728206269186100),(899,139102651064453),(903,1044931881915957381),(904,139104060407987),(905,136353669521433),(908,9113736524087724253348),(911,120960239280281),(912,2548021),(913,999917329071923353),(914,711649014467035166),(920,67103316016415098771914884),(921,117661972889721),(922,110514207531161),(923,1040432131183288470),(924,127007083143303),(925,8117526773515532419205),(926,1139516820879122591),(927,17114652838),(928,99515735515187),(929,959370086870941849),(930,990909025943101573),(931,130857722839185),(932,76169742915970285777748092),(938,1139514072100151446),(943,118211795869897),(944,117111948648584),(948,74357498236005667501957255),(952,1062977069301235887),(953,14295834760),(956,9076667379610442629270),(960,7416311777694326096007),(961,1117012568181407864),(965,138551351042169),(969,609136020754357694537387278470),(970,13489995909),(971,1135017065783959624),(972,9150409303414520447096),(974,9076766458802244731033),(975,8560329705973257527462),(976,1108007568822427798),(977,69521130771163961800269993),(980,1098995421161300164),(981,9298023803795214139540),(982,140203236507859),(983,15973810381),(986,13490503876),(992,17114652870),(998,120959769223321),(1002,9408695262138332397718),(1007,140200551833772),(1008,139101711401124),(1009,139101711081625),(1013,3383607),(1014,1044947826982289544),(1015,140204511649982),(1016,11437373172956055117855),(1017,87971199082632),(1018,1148539965200285846),(1019,1144050653183541313),(1020,118211393167510),(1021,959382182841196677),(1022,93091568025196665124397081),(1023,130306355986516),(1024,1139546511787262172),(1025,1148555358832697527),(1027,106115154485408),(1028,1116981226327506974),(1029,11400380605617169367072),(1030,1144051210187161672),(1031,136905573253192),(1032,76167972019532010070442038),(1033,140200014766233),(1034,1139538263839187145),(1035,1139544861311574212),(1036,9003074081740625051817),(1037,160950945671151468505186172948),(1038,968378385771675798),(1039,134156258173124),(1040,114362565566624),(1041,131404123218092),(1042,1108003719927292057),(1043,1098995421161300169),(1044,1148557009576886460),(1045,990909030104211609),(1046,999917328266420359),(1047,129755862401193),(1048,8560239617486827618436),(1049,2629943),(1050,2040009),(1051,106115355779241),(1052,106115557138606),(1053,7822288786995836600404),(1054,990909029768831124),(1055,106115489931424),(1056,14765596832),(1057,923348437818212485),(1058,9150274193224595308596),(1059,16980345020),(1060,16712106199),(1061,106115489857695),(1062,2039991),(1063,1108020212937572502),(1064,1098999269787607188),(1065,1148518522240204950),(1068,1139527817807241364),(1069,105015844151461),(1070,106115490046112),(1071,3416373),(1072,1116972980930379896),(1073,905311496300576903),(1074,139101979771037),(1075,631424380188683624285903814776),(1076,855784546259771542),(1077,139101174472878),(1078,810736453880905780),(1079,963858841211682880),(1080,140202498253008),(1081,1148553159809269919),(1082,118210788843670),(1083,139104194724048),(1084,869299193835159697),(1085,905324141154082951),(1086,139103120785613),(1087,139104194724016),(1088,869298094457749649),(1089,140201692487833),(1090,14698152091),(1091,1144045712428294318),(1092,1148524020469334161),(1093,140202699489415),(1094,968374537145335958),(1095,1108016912255041711),(1096,1139516820409262233),(1097,1098995421160833157),(1098,9076622340863711936647),(1099,1148553160883183793),(1100,1108001519562055830),(1101,10957658747848140128288),(1102,139102516822212),(1103,1044959372659728548),(1104,1148553159809441964),(1105,1148557009711120606),(1106,11363716799950899028004),(1107,136905708339413),(1108,9335151507164628623561),(1109,9408708777335462297748),(1110,113812943659161),(1111,12953534641),(1112,1099005867595505860),(1113,8781695134059420057773),(1114,130857454665901),(1115,140204578291884),(1116,136905708339381),(1117,106115489980583),(1118,1098981675453816996),(1119,140203236270257),(1120,139103792021668),(1121,1098977826827509908),(1122,1139538264241963181),(1123,1148552611127369911),(1124,9334908288592877379738),(1125,11437373174605322436639),(1127,8043748802220925706372),(1128,9335178535359059845294),(1129,65894058146388948185825332),(1130,1139527817807241369),(1131,1108007568553975958),(1132,905316444572688532),(1133,623995531359238162279860240532),(1134,99517748904069),(1135,287228385538451353318900097044),(1136,1098996520874180756),(1137,130857454641328),(1138,16712122612),(1139,16712122549),(1140,106115691372716),(1141,103366375415977),(1142,1144034166146932862),(1143,1035947774888738918),(1144,959366238378950809),(1145,1148524020670898357),(1146,1148524019999645856),(1147,16712122581),(1148,110514073313433),(1149,1144019871287582878),(1150,963857191877664901),(1151,16711868597),(1152,1108003719927685318),(1153,135254628819142),(1154,118210789040275),(1155,9150553435095270719608),(1156,140201222865071),(1157,981897982156111924),(1158,1148555358362935479),(1159,1148557006153785497),(1160,869298644079460476),(1161,106115020202144),(1162,1107994922022486151),(1163,127556839309448),(1164,2040054),(1165,140202632208556),(1166,9408965512753544028359),(1167,9002826357370088792197),(1168,16712007863),(1169,249),(1170,1139538264241578153),(1171,1130537662727880868),(1172,120960038019232),(1173,139101979877536),(1174,1139516820879122592),(1175,14899863712),(1176,118211459940511),(1177,7084207323526202368121),(1178,14430101664),(1179,120410952958109),(1180,609136019573621941037767655577),(1181,9003060563795521085588),(1182,117111747281044),(1183,2040039),(1184,87971199107205),(1185,869299193432563872),(1186,12483698857),(1187,9076843046387410395302),(1188,15973556400),(1189,1134990677504892952),(1190,9003074081740289450157),(1191,1148524020133937318),(1192,103366240837765),(1193,8523251546600475107475),(1194,1144052854018744344),(1195,130855374028969),(1196,74961592138865116760277112),(1197,16980590780),(1198,1135023662853726292),(1199,96768366002312),(1200,106115624206489),(1201,9335119960524209971369),(1202,124807187701924),(1203,968391031027835033),(1204,1098999269652856979),(1205,55314591963022110528897048),(1206,120410953269398),(1207,1062963874222170272),(1208,140202162569366),(1209,127008023036070),(1210,9003029029250066129060),(1211,1139540462862368932),(1212,139102986469545),(1213,1117014217448464504),(1214,1117012568382251128),(1215,1116998269227999352),(1216,77078245228254011124416646),(1217,9298023808193663434908),(1218,16980287676),(1219,1107986125795221654),(1220,9408956492909838049400),(1221,1040435979809628310),(1222,9408970011955795984558),(1223,140202162667670),(1225,74357940935336641697374386),(1226,13758963876),(1227,1144050657679876216),(1228,1148524020133961878),(1229,1117015316825890936),(1230,1062963875161702575),(1231,1117002666804437017),(1232,1139544860908814510),(1233,9297920205609078169724),(1234,1144013269788205108),(1235,995412079304810628),(1236,1135006070667681844),(1237,73753035303672658330419349),(1238,1135011022027219100),(1239,1108016365787996358),(1240,1112506216687542405),(1241,2040023),(1242,139104932659285),(1243,869291496716935328),(1244,136904768413877),(1245,110513871986841),(1247,116561655308375),(1248,1044959371854258309),(1249,118211795820692),(1250,1144014365272825887),(1251,139654889152577),(1252,14899970255),(1253,17114562767),(1254,959382732328190084),(1255,1148554259388268664),(1257,1139532215585505332),(1258,9076694401208206639236),(1259,140204444549301),(1260,16711868629),(1261,1130538760830238870),(1262,1035927981732978822),(1263,70126183859670450447646854),(1264,77078171589914098054824056),(1265,1139544860908814523),(1266,108313439338637),(1267,108202698242201285109932073),(1268,13490135173),(1269,9150589481488032718968),(1270,981897982156210240),(1271,1144034165945630846),(1272,1148524020469465247),(1273,1108007568553951367),(1274,9408965508355497582782),(1275,9150553421901131186296),(1276,1148557009576493229),(1277,16711852215),(1278,1098981675453816980),(1279,954878033391034500),(1280,631419546219547743431612039302),(1281,11437841578103627202598),(1282,1148545463832150192),(1283,1117012568382734456),(1284,139101174423733),(1285,140203236507838),(1286,134702322122836),(1287,8781695141208057897161),(1288,108312969494662),(1289,968378385771700374),(1290,130855843791021),(1291,1148532268081741997),(1292,14765629600),(1293,9334899274795613192332),(1294,1062977069167222960),(1295,71335183682458898539290820),(1296,9408979024647776305224),(1297,89464348038150891455676424),(1298,11400551742402673942569),(1299,11474257655553352679453),(1300,1040449725382860936),(1301,9150566960191495544952),(1302,11437373174605322559519),(1303,1139548161054310573),(1304,1139547059999326328),(1305,9335169481423849062424),(1307,2109531549725444853037173026586632),(1308,15827450544176243048456),(1309,11474018942780788867080),(1310,74357498236005666696560806),(1311,609136019684333936175377432744),(1312,1130537659036631188),(1313,1044962121036144816),(1314,9150490368207477612664),(1315,990910129817165977),(1316,1044949476249747589),(1317,9002970490152766840979),(1318,122060556329161),(1319,999917328266616967),(1320,1040453574142902404),(1321,140204712829133),(1322,93696104744499372198453273),(1323,140202431144134),(1324,16980582612),(1325,1076486768202145926),(1326,1076487319165960318),(1327,122059683864736),(1328,16980582485),(1329,1035950524204638342),(1330,1121513419298078868),(1331,106115489988761),(1332,905323041642455173),(1333,9150454360303662465054),(1334,9335178535359261147297),(1335,16980590812),(1336,16980345051),(1337,4300366066397728991315568748576912),(1338,139101711376573),(1339,968374535937269908),(1340,981897982156275784),(1341,1062977069368598703),(1342,1134999473597915176),(1343,74357424376962982666748041),(1344,8523328117689812320409),(1345,127557309145264),(1347,9076798001593969991833),(1348,139102986404013),(1349,131404995559591),(1350,100617461989524),(1351,7785431306752970793092),(1352,609136020496080754009288392838),(1353,74357498236005666696650924),(1354,87971199090823),(1355,76473819464163364680687788),(1356,135805256892580),(1357,959370086871089300),(1358,103366241132692),(1359,1099005867595309229),(1360,1108003720128938134),(1361,7084410015749225414812),(1363,16980582620),(1365,119860794826885),(1366,69520245214845237038596230),(1367,139104060350652),(1368,129757942980784),(1369,120960709157065),(1370,14899814560),(1372,999917328669073543),(1373,1098999269653364869),(1375,140202162593952),(1376,122060556214425),(1377,1148538865957093530),(1378,9002898420463094104198),(1379,140204511650014),(1380,990909029500231833),(1381,8560158541147924627616),(1383,139105000063196),(1384,17114833116),(1385,136905574121687),(1386,140203706147006),(1387,17114456254),(1388,140201759989950),(1390,74357129229057803246780548),(1392,106113140965524),(1393,93091568137790504300855325),(1394,869282149525799060),(1395,981901280825409620),(1396,8560329696078257004740),(1397,905316444102901908),(1399,9335178535359059861661),(1400,16712007895),(1401,16980582615),(1403,11363757332347545362452),(1404,117112082866324),(1405,72241878047169870420320452),(1407,1044948926493917320),(1408,9408911461862038323398),(1410,981897982155882520),(1411,792726454291046533),(1415,9076766473646994022553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c1ea88c310cd 0x12fc200899a8497 0x4fc0ad4347898a 0x1a543f5865d0d36) (w 0x1f41a4413f82de 0x1aec375815d0866 0x210434d81890cb2 0x2a041658a310662)) (q (w 0x99432387d70d02 0xc7c0de81bf0372 0x5bc048813f0dce 0x1edc3ab87a50fba) (w 0xc1c0738291091a 0x5ec4cd84c080fb 0x2cc27b876a8123 0x298409c87090cae))) (q (q (w 0x29842228a32827f 0x1eda0adc13f021e 0x61422284c5080a 0x1dac05c871b0902) (w 0x576530813f0272 0x15642bb82250c69 0x28c436b849d07ee 0x14ec2dd8ad11052)) (q (w 0x8a436b875482f7 0x10143bd85710f32 0x1f428d820513d2 0x13dc38d853b0f6e) (w 0x1f60bd85d10fce 0x1f436b84850f19 0x15c405b80ab0452 0x146c10284050e36)))) (q (q (q (w 0x4e4207853b09ee 0x5740ad872b027e 0x1f653084450f6e 0x124c445800d11a5) (w 0x14ac03e40ab893a 0x153400340b7936a 0x2e40ca876a827f 0x1edc46c81850e36)) (q (w 0x2dc22484450e12 0x1f609c80a500fa 0x12fa05bc39b13fd 0x15ba09cc471092a) (w 0x56e2648623042a 0x1dba03ec44700f9 0x278c103415d8c7e 0x186a0bdc5bf0dae))) (q (q (w 0x56c42341958c0e 0x19b20adc5090a76 0x21620dec4750906 0x109a132c0bf082a) (w 0xdb42bf82cb8042 0xe6e127808e8693 0xf0e238847d15cd 0x1436264850d113d)) (q (w 0x16f42a3836709b5 0x15262a488e88a57 0x11d623a84830f05 0x9da241c225040d) (w 0x2bbc06b426184c2 0x274213859b082a 0x267a2a6c36108f2 0x341a74561889e))))) (q (q (q (q (w 0x15be1b683670016 0x22722dfc25f14a9 0x1c0068353069e 0x17640cb84010016) (w 0x1ac22fac479098a 0x16ec311463191d2 0x13ee27d85fc8c8f 0x21fa340c3e10719)) (q (w 0x155c10346b18a2a 0x7ec0fe832c8aaf 0x150c1088576865b 0xca235dc3dd0a87) (w 0x10b2194c1fb03fa 0x1c005835301ae 0x16f42a3856f001a 0x25e4303856e8dcf))) (q (q (w 0x62c2fa46f394de 0x1d561f385768e9b 0x14d626d85350859 0xb6443588af1339) (w 0x14d42b782d987ee 0xba42cc859b0c0e 0x14ec23c8aaf0c36 0x1aec45147a78b7a)) (q (w 0x1aee2ac85e70576 0x1eea402c493158d 0x166c04e8ad10896 0x1e12414c47914de) (w 0x274414863f0896 0x20a623c8a6f0b36 0x1dec19888330405 0x1bac153830302e6)))) (q (q (q (w 0x88c12482250e56 0xfdc2bb80910472 0x81c2b783670aba 0x1d5c16182f50a6a) (w 0x12ea048c78d0ed6 0x1e0c1fb854307ce 0x1f5c04882150a56 0x182430388290fce)) (q (w 0x1c442c885990b36 0x2b44537884702b6 0x16f43d384790a76 0x4be257812e8123) (w 0x15742b884cf0515 0x166c216856f07ee 0x2b44227870c82b7 0x11e4537859b1056))) (q (q (w 0x127c124818e82e7 0x15742ec84bb0aee 0x9fc29589ed07ee 0x5cc31f817b02b6) (w 0x1c442e482f10b7a 0xb9430385990a76 0x29bc2cd882b108e 0x1c220adc4790122)) (q (w 0x20ac04e815b0ac2 0x24423c8a6f0b36 0x56e43589a08123 0x24944a28771040d) (w 0x147429d85990c12 0x5ee18c8ad482e7 0x926227844b0dfd 0x1bca13fc4930c69)))))) (q (q (q (q (q (w 0x5ce23c8a6f02e6 0x158c0bd40918122 0xbc604b80d682f7 0xc8a17ac3fb0975) (w 0x1b9c35b442d847e 0x12be23c85bd0ade 0x166c243800b06a5 0x12bc44e826501a2)) (q (w 0x242132c4790ade 0x127c26140918b66 0x1004573448787ee 0x133e2e387c2895f) (w 0x26fa295c2e50a5d 0x654573452f8122 0x5442bd83f70786 0x16ec29d851d04aa))) (q (q (w 0x1f429784ce832b 0x29d424244cf8122 0x1f7a297c4cf090b 0x15641e1455d916a) (w 0x2b44202851b0ae2 0x184431f87c70ffe 0x158c41a87c28ac7 0x24403e852f0f0e)) (q (w 0x4bc1904091899e 0x144c52140cf819e 0x23c10d8076825f 0x133e02f83a28643) (w 0x14d2297c00706a5 0x32c4184535929a 0x171e00e81b48ac7 0x17261d580330741)))) (q (q (q (w 0x1654435833505f9 0x126421c42fd8b46 0x13cc45982068c0f 0x1664305860d047a) (w 0xc542a988bf0a66 0x1ade20888928a67 0x16dc2fd46e78b6e 0x1bce20884388bf7)) (q (w 0x29223b8c8990879 0x15544d747a78a36 0x20a62c684388fff 0x1bea419c56f0849) (w 0x7ec1d783fd0aca 0x12e0dc804a90ab 0x6e621385630849 0x13d4279803903a5))) (q (q (w 0x9dc34486148ac7 0xb4c2d780b908da 0xcfe2e9833e8d13 0x212c08582d5115d) (w 0x8ac4a1410b9226 0x215e2388a709097 0x1bfa42cc9f3071d 0xd12433c45508a2)) (q (w 0xd163bd825f144e 0xaba43fc0910f79 0x124c40148998072 0x256c29d82d89007) (w 0x227641b833a85b3 0x171a459c37b0871 0xf5c310897705d2 0xba61fd835d0a8e))))) (q (q (q (q (w 0xfee1748ab315cd 0xdec21c859b05b1 0x215c1fd83c3092e 0x115c3d842d98bda) (w 0x21243e142d985b2 0x28243de870105b2 0x99216cc5bb0122 0x10443838959092e)) (q (w 0x177456e43fb8f9e 0x1c1c13284970de6 0x1eca2e3c5ed0822 0x11e4526884988ae) (w 0x1ecc39d854c919b 0xfec23c85bb08ae 0xf841ee87030b66 0xfec46688570b8e))) (q (q (w 0x215c2e387030b66 0x16642cd853487f7 0x1a0c2a3861b155e 0x11e42e383fb0ade) (w 0x215c50485bb05b2 0x5ce0b982d98122 0x13a406c80fd0ef1 0x5cc0ca43fb84ce)) (q (w 0x17b41fd417385b2 0x28c1858136832b 0x9bc20c80fd0552 0x4fc31042d98bda) (w 0x10f421f84b506a2 0x54c131413f8ff2 0x17b442b813f087e 0x1c4c3db413f925a)))) (q (q (q (w 0x28ba274c45507f7 0xcd409f859b0b1a 0x1cdc15487790556 0xb6449685ed0326) (w 0x4fe42b82d70e7a 0x14d619a886910d5 0x168c29a8a6d0879 0x17b409f859d0b1e)) (q (w 0xa7444e413f925a 0xb0441b429d84da 0x4d430e85490676 0xa7442b873d05ae) (w 0x69400a8220853b 0x12d430b843906a2 0x11543c142c18b36 0xa7c1608a888a93))) (q (q (w 0x182441b833b11d2 0x40c49685ed053a 0x1cf416b82d90b76 0x8da14ec13f10ae) (w 0xd4400383e507c6 0x8de23e84b50872 0x12ec1ed83c9000d 0x107c27442c18872)) (q (w 0x125c2a3800687cb 0xec42a442c18582 0x8dc57982c1076e 0x71415382370e22) (w 0xcd419c886b05fa 0xb6409f8103053a 0x1cf44968195000a 0x5cc20f885705ae))))))) (q (q (q (q (q (q (w 0xce4464413f8bda 0x286a11bc337106e 0x19ba00ac1a5002a 0x14d42ce858f14da) (w 0x24b408181930396 0x10ec1f18576853b 0x11f425a84b9160a 0x4d411b89630c42)) (q (w 0x107c0ca800505b2 0x4f4197896b02e6 0x24b442b86110de2 0x23a400a829f027e) (w 0x24b409a82370676 0x1416c829d0dc6 0x25ac0b9841f032a 0x4fc378813d065e))) (q (q (w 0x1c3a00ac8570c22 0x5443581c50a3a 0x1b8c4968135046e 0x65400282d9053a) (w 0xcbc4b58173083e 0x184409f86f1027a 0x14943d9401590ae 0x1f422a84530f9e)) (q (w 0x1f400a81358e06 0x1f409a401582e6 0x125c459413582e6 0x4fe504876a827b) (w 0xd5c1d180190fc1 0x44433086b50842 0x1dac37585b1008a 0xd4c06c8169031a)))) (q (q (q (w 0x177426180e1081a 0x1fe41bd813d149e 0x28c432b849707e6 0x17b420f846b0902) (w 0x2bcc00a875707ca 0xba206cc173026a 0x364559878304e2 0x540b983e510ae)) (q (w 0x2bcc09f813515e6 0x29241a940d9826a 0xdec09e8a4f0bba 0x4fe24b85ed07e6) (w 0x4d457980d90e11 0x6560b9886701b3 0x297a11bc47d05d1 0x11540b9429d892e))) (q (q (w 0x233c33940d981b2 0x3400388ef069e 0x282411b41738016 0x4fa00ac195002a) (w 0x36400a8b050a36 0xd6442b8135032a 0x3662f68b0e802b 0x4d6341807d15cd)) (q (w 0x65606e80670245 0x17a421c859f09f9 0xb062f288a2846f 0x3b40ca8935000d) (w 0x11f40c58a7301ee 0xe3a0cac4710902 0x29e216cc3db0016 0x11f4174ca3108a2))))) (q (q (q (q (w 0x12bc38f42fd88e2 0x62c25f84910bb2 0x11442008a7886b3 0x10043c143f38bb2) (w 0x176438f8af307e6 0xfce0c584bf0922 0x1004485440d86b2 0x6560ca840c895f)) (q (w 0xba217ec3f905f9 0x2bcc0c584c3092e 0x652174c47108fa 0xfcc20f8af305fa) (w 0x652174c3f305d2 0x11e41e184970132 0xd620cac2e90316 0x62c17481950bea))) (q (q (w 0x26624b8098832b 0x320cac52b0329 0x37408a838f12da 0x1d344af86b10c26) (w 0x8cc448884b025a 0x62c0ca82410682 0xba62c38800822b 0x8cc42585990475)) (q (w 0x2b3c0c582410682 0x1fcc20c82e914fe 0x5f41e480dd01da 0x4b408a847d0e3e) (w 0x62c0ca82411122 0x2e442f82b681bb 0x97c14b86990d22 0x3c37e85d30292)))) (q (q (q (w 0x17dc36c886106a6 0x47454a80e101da 0x4b4579801501ba 0xd0c1618891121e) (w 0x654120834105f6 0x2c1c21b400f8316 0x62c120884b001e 0x21ac41f400f832a)) (q (w 0x3e0ca818b001e 0x3a06ec5871051 0x181a007c18b126a 0xd3c3da41158bca) (w 0x1c006800b119e 0x215c007892b053a 0x60455a400f8316 0x146c1d4412d8936))) (q (q (w 0x8ee2c889da832b 0x8ec174884f0c35 0x157c1c38b008483 0x40c07e834e85fb) (w 0x1f0401c873e86b3 0x10362b787a887e7 0x9d2274c5c114f2 0x168c35f427585a2)) (q (w 0x162c2bf45258b1e 0x34c428452b8366 0x168c21c40d38b8a 0xd4c21c45358b2e) (w 0x111c3c4454786a2 0x11c44d81e48a93 0x9b4457454d847e 0x16460ff83410b1f)))))) (q (q (q (q (q (w 0x191a2e3c0910ecd 0xe3c22146078a76 0x18261ed838e8887 0x130a30bc4771251) (w 0x11ec213461b8932 0x188624c88d68c3b 0x41430481811261 0x12fa323c43d0872)) (q (w 0x11bc25f46b1878e 0x34a387c4910de3 0xc5431a40d388f6 0x17941c7864707c6) (w 0x3cc43a46478932 0xcf442d83428e7b 0x16142508106867b 0x25d2250c2670656))) (q (q (w 0x5fc0404585841e 0x125c4f94081893e 0x200624889f2893f 0x18f4414c0910fc9) (w 0x13be20584ee906f 0x253a41fc0cb0855 0x212e1338999006a 0x213e07580f50da5)) (q (w 0x17f2428c0cd1535 0x13ec3e3480d901a 0xe1c3ff48698ede 0x83c10c814690d7) (w 0x176c288414783f6 0x113440745118fb6 0x176e3e387e70b6e 0x1c342ed89d90fa5)))) (q (q (q (w 0x176e3e387e710d2 0x1f4a407c44d04f9 0x229c49d8411089a 0x149a434c80f0b6e) (w 0x6fc3f481e10b5e 0x133410a87db155e 0x29401081b50a16 0x203c453886909fe)) (q (w 0x124138819904be 0x27ec3bf44cd8eb6 0x1c3440684cd0a17 0x149e0df829a899b) (w 0xb2a266c4cd0fcd 0xd8441842cb804a 0x51e28c81468fb7 0x26c40da820f136d))) (q (q (w 0x83e138818b11ee 0x51a3edc7db15f1 0x51e13881b5127e 0x51a406c4a50f41) (w 0x203e23c81478596 0x11dc237848713dd 0xc7c397817f028e 0xb2445286850fd6)) (q (w 0x97c40787e90b5e 0x51e10787910332 0x27143f582030a21 0x2094452872f0d0a) (w 0x9f42d782c90822 0x203c0a387e90fa6 0x83c3c8850b0522 0x16dc0cc875b099a))))) (q (q (q (q (w 0x3fc36741478fce 0x2843f340ff81f6 0x51e3e385db028e 0x83e3bc826d040d) (w 0x41218fc4570f75 0x3fc04b85ed005e 0x23b43fc813d0746 0x209c23788cf13de)) (q (w 0x1ea44f7413d8822 0x104424b84910ade 0x17dc3fc44878b82 0x209c09e846f13de) (w 0xd8423380210822 0x4f63e385c11386 0x115c386431f863e 0x133609e81470f76))) (q (q (w 0xb62285c4870e45 0x12fc261846f08ee 0x1e440bc89c68a23 0x29440a785110316) (w 0x17dc36784870876 0x1f1c01084cd017a 0x1fa20bcc13d028e 0x5e40a381490c82)) (q (w 0x1e42266c7c70822 0x294416c84cd024a 0x10a4243846f0876 0x942fb813d0d7e) (w 0x17040bc84110856 0xf9c21d413d8f8e 0xc7c386417987c6 0x288a09ec147027a)))) (q (q (q (w 0xe1c480431f8092 0x171452543e78bd2 0x133623b8a18890f 0x24d4266870f13dd) (w 0x4f422787d28bb7 0x10542434723828e 0x1ea64e38790890f 0x27a43b980510d9d)) (q (w 0x203e22587bb0b4e 0x4f43e987230e1a 0x1f1a09ec7c7028e 0x202c15b4147901e) (w 0x8fc285877f138a 0x624163872f0dde 0x1c74052816902fe 0x23540a485f50ede))) (q (q (w 0x10443ad89c7073a 0xe763e381470fa6 0xe743c8818b0bb5 0x51e3e381470fa6) (w 0x19ca1cec4910f41 0x55c14c450b8702 0x9f613e891882af 0x18722edc363107d)) (q (w 0x304214461d818e 0x1cc2377c5c5082a 0x6c4e6471d8936 0x187454a81230852) (w 0x2872391c18508f6 0xdec003472f8a8a 0xf1c485477f919e 0x270a1eec45907ba)))))))) (q (q (q (q (q (q (q (w 0xd9c49e4791812e 0x203e237890a8f43 0xafa11ac2350111 0x3b437e42bf8312) (w 0x8cc10346fd81ee 0x20fe3bf843e904b 0x242a434c00301ad 0x215c49a89d31432)) (q (w 0x12be1fb84ae90eb 0x12ba2bec57d11c9 0x224625f84c50922 0x15ec2bc821d1049) (w 0x133440748258566 0x1592448c891126a 0x130a44dc571048e 0x163c19d489d95b2))) (q (q (w 0x226e44d857a8677 0x1dc2453c37106f1 0x1daa080c3130202 0xff454147719246) (w 0x6644ca48b38a36 0x77e459823903be 0x203a448c86d1121 0x1704233875f104e)) (q (w 0x1034485480f8822 0x17a443548c98b82 0x233629e881e90d7 0xd2c1c748cf8ade) (w 0xfac11a48d394ae 0x171c25c8874846b 0x12e62f68a8687d7 0x23563e083f30719)))) (q (q (q (w 0x269246cc46f095d 0xf74257845d158e 0x18221eec3eb0eda 0x179452b845b1002) (w 0x1db431d876f095e 0xf7620283dd07d6 0x1d921f5c4dd0c49 0xf743b3844711b2)) (q (w 0xf6c1f543dd8ee2 0x16454743df87be 0x156425482c088b7 0x21ae284886a8583) (w 0x12fa257c4af0975 0x22821eec4c307ba 0x3f415548a18bca 0x1d1a46cc5ed04de))) (q (q (w 0x32c0ac474784b2 0x1d16065874482b3 0x1bf406586e70ed5 0x1b9c32088908dcf) (w 0x1db42de88928dcf 0x1bf406584110dce 0x22444c7815c8dcf 0x5763b884110dce)) (q (w 0x2322373c5ef0ee1 0x1bf61d983af0822 0x242a3b8c00910d1 0x12ba434c491092e) (w 0x12be31d876d08f2 0x18ec25788570ed9 0x1b9c3b586fd10d2 0x234411988a2895f))))) (q (q (q (q (w 0x1daa373c6050c66 0x203c3b1845704f6 0x12bc3b7815d0dee 0xb041e18ad082bb) (w 0x1f143e380910f7a 0xdba13dc6410c7e 0x251200fc01f079e 0xf0e2bc862f0c1a)) (q (w 0xf3e15982110905 0x1c5a241c7130e01 0x12be3b38703015e 0xe162f583850ed1) (w 0x73c0728233055d 0xacc14446fd8bd6 0x27c4c5476384ce 0x1d8e2e1809b0ec6))) (q (q (w 0xae415e895313f9 0x13242f587630b4a 0x81a3b1c5c304ce 0x170c26481cf153e) (w 0x25c155480f8ec6 0x21a62f5880f04ce 0x6bc26a821d0519 0x21a451e88918b86)) (q (w 0x13242f58763101e 0x26ac46e476384ce 0x203e2e181b31382 0xa34103841d1325) (w 0xe344d5853f0772 0xc0d989c109aa 0x269c269441d8b86 0x1b5c29d8a970c3e)))) (q (q (q (w 0x7443cf80370dfa 0x170c13385eb070a 0x134a28fc4c90a3e 0x203c28f853b069e) (w 0x1d8c2e182670992 0x187e31d87c68a3f 0xd4237ec63b0d9d 0x13cc07281d1083a)) (q (w 0x99c26485eb09ea 0xd3a072c5530ec6 0x136401189ab070a 0x99c26481af1122) (w 0x1e7a011c7630b86 0x13242f581d1122a 0x18ec430441d84ce 0x21a636189b90f3f))) (q (q (w 0x147c3b1841d0d9e 0x99c264880f01ca 0x10762e18a9e81cb 0x104c2b788b10015) (w 0xdc15782bd0b4a 0x170c13384f1071a 0x132411e841d040e 0x8f62aa85eb01ca)) (q (w 0x6cc09e879f0d85 0x15fc1a742af83a2 0x26e415742bd89b2 0xaf42a9841f0a76) (w 0x1d8c11e84f903a2 0x17ac07284c90b86 0x74415e8a1109a6 0x170c264823d09f2)))))) (q (q (q (q (q (w 0x8f62f580e50ec6 0x7441a881b30579 0x170c26484f509e6 0x7462f580e50ec6) (w 0xd4426985670741 0x8f41c289c106c2 0x170c26480e503a2 0x21a452e40e58ec6)) (q (w 0xec41de8a9709e6 0xaf40d981af06a2 0x39420885a50ec6 0x170c2f584c904ce) (w 0x17ac1c5876883a3 0xdac2aa8006847b 0x14ec43442af869e 0x134c0d983b114ba))) (q (q (w 0x81c30782af09b2 0x13e427981cf0046 0x1d8c2e182670bd6 0x1324072823d03a2) (w 0x1c3078a92839f 0xd440d984d906d6 0x170c13385eb0046 0x132411e81d10ec6)) (q (w 0x142407281cf070e 0x6bc177828c8047 0x92442440e58b86 0x1b520e7c5610f9e) (w 0x7462e188e91072 0x99c46188530639 0x1c0403e8702847b 0x1f0c03e87ce855f)))) (q (q (q (w 0x2f406583b6857b 0x11bc23b866c85df 0xe16136885a863b 0x188204cc18d0131) (w 0xe3c21f438b8bca 0x64e0c985ed0e6e 0xe3e23784770f05 0x213a27cc5df1171)) (q (w 0x43c0e7451f81f2 0x159e2dd88a8839f 0x14aa17ac47705e9 0x62c30d452b81aa) (w 0x169630588028aff 0x200230dc5090ffd 0x12a41ef4417882e 0x74618881d087bf))) (q (q (w 0x9d2299c5e70a65 0xf3c41242758b5e 0xa0e07a82828c43 0x92a1f5c4a907d5) (w 0x141418f424b8b86 0x6e62e081b8863f 0xe42359c16d0d65 0x89c04443918c8e)) (q (w 0x2ac2046c093011a 0x62c55a42278a7e 0x1b561ae88cc8c8f 0x15d427a82230ac5) (w 0x15d630588048ac7 0x62c32384591081 0x1c340988b048e6f 0x1da629e8a1e8ec7))))) (q (q (q (q (w 0x13d23ffc8bf1409 0x178c2cc88b70446 0xfb61fb83ec9003 0x1d62401c9a90edd) (w 0x5ca402c7b90a0e 0x142c43586df06ba 0x7ec4c1417389be 0xd4c06c86d88dbf)) (q (w 0x3f422140d986a2 0xa9a004c5ed0012 0x15243c3444391d2 0xb4c3fe45498f1a) (w 0x148427c47fd8b5e 0x179424c89f289f3 0x11bc23b8a78901f 0x2fe05f8968904b))) (q (q (w 0x6cc0d580b70ac5 0x188c26485e909e6 0x2de2e18509103e 0x158e24d86b11261) (w 0x250409080330e39 0x1ac6079873d02fe 0x1c3238ec4971391 0x2443ac4147828e)) (q (w 0x1f1422387d08e1b 0x125624a86f09093 0x130a378ca390d15 0xf1c261484f87be) (w 0x216406e485b897e 0x21a623d84be90b3 0x272448c821122d 0x2122449c41308de)))) (q (q (q (w 0x45c4d185b90d7a 0xbdc13488dc9093 0x6a414281ed0422 0x7da454c32f0192) (w 0x1a6c19882390a2a 0x1b7c14981d70fd6 0x22a414281b70586 0xbfc06480030352)) (q (w 0xa5a28ac78f0efa 0xcc434d87eb0e82 0xbfc2e782850586 0x14543ac823f0366) (w 0x111c3e880f90efa 0x624376816901c2 0x62c3c7817f0e5a 0x14560648123030a))) (q (q (w 0x1f9236fc17f0245 0x1b0a3a0c923088e 0x22ea454c0c90176 0x1643a448b1935a) (w 0x182c25386328e93 0x20460758810894f 0x1f943d588490d8d 0x2b843d548499246)) (q (w 0x144c1c947ab9092 0xfe403f808e9093 0x9144f2846f0ade 0x1b0c03384e3090e) (w 0x10c40aa8637123e 0x2a543d58ae1141a 0x1f143a182e11222 0x1fe0c581230e82))))))) (q (q (q (q (q (q (w 0x9160ac85a3123d 0x1fc39680ef81de 0x1d0450687c50246 0x1df203fc18b15c2) (w 0x2a5436147439022 0x1fc408c6cb14d2 0x1fe3a087c50316 0x13ee3a084fb0f89)) (q (w 0x9e4237849d0add 0x19c2718487138e 0x1f140918a950d86 0x1eac27d87e50e82) (w 0x13ee0b987d089c7 0x59a45bc4051009 0x1b5445b889315d2 0x1d043e285c106c2))) (q (q (w 0x140c3ec880509fe 0x140c3ec84fb0eb2 0x1b0a27dc759100a 0x20aa36ac0f701da) (w 0x1e823ecc41308de 0xbfc2a64805819a 0x6243be872d0dda 0x225404087b902d2)) (q (w 0xd843ac84fb09c6 0x6641658a110586 0x23c442887ab0f1e 0x1f942e2872300fe) (w 0x1f6440281671246 0x165406684270dde 0x291c3e8882b0b46 0x896112825a8103)))) (q (q (q (w 0x8942bb84cb0af1 0x18d426e83290856 0xfdc24e855904f2 0x59c2e280cd0522) (w 0x8960aa87d9100a 0x99c07a88db1301 0x8943be85e7047a 0x11ec066842f0b8a)) (q (w 0x3bc08e42258102 0x1714066817f0dbe 0x62c455889c81df 0x59c066849d044a) (w 0x3bc39687d9100a 0x1fc271878e81df 0x204412286d50fa2 0x1714066811d0246))) (q (q (w 0x1e2a03fc08108f6 0x3bc3f4807f0316 0x11ec3d589230fca 0x18e203fc0cd0102) (w 0x171406681590032 0x32405d89d48103 0x15b450740ef84ce 0x14a44ef8a4903ee)) (q (w 0x5641c089de82b3 0x1b540d4858b0a52 0x1f4457580f901ee 0x18403f87c50e82) (w 0x1b0c1c1873482b3 0x1d043e880c90176 0x5660ac807f0f8a 0x14520d4c5891481))))) (q (q (q (q (w 0x1f42112c6d5022e 0x1fc3e2874109f2 0x91422887e4848b 0x1fc3e281590f72) (w 0x91622887b882b3 0x218a165c07f0f8a 0x99c446432981ee 0x1f4419482ca8707)) (q (w 0xb2e03f87c50e82 0x48c35e87490489 0x1fc3e287410fa2 0x263a165c2cb1152) (w 0x1f92217c0ed0832 0x1f4416584cb91fe 0xb2e03f87c50e82 0x1f143a084cb0fa1))) (q (q (w 0x8943e844cb80fe 0xb2c03f87c50e82 0xec12242258996 0x236c04388a90232) (w 0x18cc54581790466 0x25c42cd85a309ba 0x12640c28225131e 0x132c0ac82cb0312)) (q (w 0x1f143a087d10bca 0x1e3c4e385c300fe 0x62c165817f0996 0x2ac1ee403b8596) (w 0x19043b5407f899a 0x2ae1b48426810f 0x18ba0acc88f03fd 0x163442c41798b12)))) (q (q (q (w 0x20c400c889e844b 0x14fc26842cb8b3e 0x132e2e0862286d3 0x1daa268c1811081) (w 0x138e3ae89230c7e 0x6d227cc5090a65 0xd744f4885511f2 0x1d9a27dc51b132a)) (q (w 0x16c211415d82ba 0x1d9c24c83dc8847 0x1dac03f8765088e 0x21d42e3407f9246) (w 0x21e491808687bb 0x1db42e385e50a61 0x1d74271876f010e 0x138e01881d6810f))) (q (q (w 0x1154227815d0ec9 0x200a0aec9230ed6 0x1bdc436807f07ba 0x1dac043832f02ba) (w 0x4e4341407f9246 0x118c3e940879256 0x22b404387d10c76 0x1a1c2008682810f)) (q (w 0x12744974139898a 0x1a0c31d87d302bb 0x4e423c84770fa2 0x18ec0cb87d08273) (w 0x104c4428ac30fa6 0x1ccc09cc13908de 0x225c2b58afa832f 0xf7618a85e70682)))))) (q (q (q (q (q (w 0x1fac32981570529 0x97c15b86850d16 0xb4c1ee8777037e 0x1c5c026807f0172) (w 0x11fc1e587d10f92 0x1274341847d01be 0x11ac2028737156a 0x55e4dd87531082)) (q (w 0x1f4c31d84850fa1 0x1ca43de85f102ae 0x21e0cb8139010e 0x24ac55a849d0269) (w 0x1f442fa88570e66 0x1e2431f86410fa6 0x12743e94087810e 0x11bc3e886830c76))) (q (q (w 0x133442084c308f2 0x1ef42f781cf080a 0x21e043870308aa 0x15da09cc5590d05) (w 0x15641fb8635079e 0x11c423e8683093a 0x1814537853b12b6 0x136026807e82af)) (q (w 0xbec18d82a10e51 0x282c4a48680832f 0x154c45f87c107e6 0x163c49c431b8f92) (w 0x124c56043dd8682 0x20e403f451588de 0x62c22a87028a63 0x10c03d4533810e)))) (q (q (q (w 0xadc088848b041a 0x217c32d865d0bfe 0x19443488695039e 0x38c2f780af067e) (w 0x42403f4043860e 0x1e6c3e580430213 0x1ba40c3871702d2 0x1c0c0c08729031a)) (q (w 0x543bb80870316 0x10e29987bd08f2 0xc642ad827f0d05 0x10c3e9817b14a6) (w 0x1ef42de847902b6 0x144c3ff40438a66 0x28ec0cb417b880a 0x65e18a8777008a))) (q (q (w 0x15142ff846f0d05 0x255c41785590c5a 0x5ec3e481970ea6 0x63437485ef039e) (w 0x1ef4071830f066e 0x1f4c18a877708aa 0x1c0c0c087290c76 0x10c3e8832f10de)) (q (w 0x12ba0cbc08702d2 0xc3c0cb80a5153a 0x21bc31d87d3066a 0x10c3e88187065e) (w 0x11bc09c4197810e 0x4e62ff82f50c6a 0x1274213835b0d05 0x73c09c8493096a))))) (q (q (q (q (w 0x29405887bd041b 0x1c5c31d87d30bde 0x21bc3818197030e 0x21c19780430fa2) (w 0x9fe2f781ce8163 0x77a15bc4050f45 0x44433181df8cf6 0xadc3a98045037e)) (q (w 0x124c24e868306b6 0x17cc22a87bd0272 0x5a407180b104fe 0x21bc381863b0fa6) (w 0x1ba40c08729065e 0x21c02187d1031a 0x1282058c4df032e 0xed442580c103f6))) (q (q (w 0x1cec031427f8bce 0x9fc3b883930746 0x1274341835b056e 0x1ef41068139096a) (w 0x6340c385ef08aa 0x21c197886f0e06 0x1ddc2d284df032e 0x101431d87d30162)) (q (w 0x17bc0e780430fa2 0x21c197886f0e06 0x18ec3e981970636 0x9da043c0430fa2) (w 0x2c612f82c71016 0x55c3e841398172 0x1e2431f86410fa6 0xb9403f4157810e)))) (q (q (q (w 0x124c24e8682832f 0x105c24f800a841b 0x1324284841c84ef 0x16342ca823c84ff) (w 0xc6e25489e085cb 0xcd62e088cf13d9 0x2aa011c02300fd 0x1d043e240ab88ee)) (q (w 0xcc48b435b8fa2 0xe8e202882114c6 0x21a20b8c1710221 0x11dc41e43b5830e) (w 0x12861bf83a0893f 0x108e12a85290845 0x83a257c4991235 0x17b450982a51162))) (q (q (w 0xad40ff420f91d2 0x28fa0ffc9ad05f2 0x99c0ff42b58676 0x2ac42bb851302b2) (w 0xcee20280150672 0xe0628983811491 0x101409f85650af1 0x2acc3798488896b)) (q (w 0xebc1dc8533892e 0x15dc2b5c565110e 0x23a41888333043a 0xcce2f68405002a) (w 0xce612383390b21 0x15dc19d81fb0ad5 0xd042f68405002a 0x139c2f683330672))))))))) (q (q (q (q (q (q (q (q (w 0x18d42ce81588667 0x17b418a8499121a 0x1e5400b8a8c82b3 0xccc10e81ff0366) (w 0x139c2f68015056a 0x108c202838102b2 0x22bc28d84b48367 0x5640d9830b0622)) (q (w 0x6ce20283810846 0x7fe38584550f89 0xebc1dc837b0a65 0xc2e128872e856b) (w 0x18ec3e984470279 0x10141d2839302f6 0xd7c0018019075e 0x6cc1ad851b132a))) (q (q (w 0x111c3814311802a 0x212442143338e02 0xebc0018059122e 0x11543de405986be) (w 0x111c30f4339889e 0xe4a1afc1570677 0x134439d84b101be 0xecc18882f508ee)) (q (w 0x6cc0018405075e 0x169456b80068623 0x144c48b437b862a 0x1cec2138393002e) (w 0xc202800708de 0xdf433943a586c6 0x252419b8aac896b 0x191c261818111fa)))) (q (q (q (w 0xc2028a6307c6 0xd8c1d284b50846 0x13121d2c4050f4e 0xd7a211c4c308b2) (w 0xdee00a835b06f6 0x12d63e984470f8d 0x6cc18883a506f5 0x1c5c22387148367)) (q (w 0xd7e1af835a8623 0x111c573437b802a 0x169456b83a58d06 0xf72299c37b062a) (w 0xadc2278b050316 0x2c006817b069e 0x179c18a85a515ae 0x15ae31d89ee87bb))) (q (q (w 0x15b61ee801502ce 0x1ed22c7c80700fd 0x130c1f0859186c2 0xbc15245c7880a) (w 0xdfc031402f8062 0x10141b087730742 0xdfe0c6851b021e 0x14064ab812f0a01)) (q (w 0x101428d837f04aa 0x14a4280437f8ada 0xdfc2e3450184aa 0x252a1bfc5330ada) (w 0x4722e3c0150316 0x1c2c3a1887b05de 0xa440a385c70c76 0xdfc280841f002a))))) (q (q (q (q (w 0x14cc1ee84050ada 0x6cc0ab85331126 0xd641a883a0828f 0xe82177c10301fa) (w 0x1dfc005800d069e 0x17b409f82ef073a 0x24141ce877e86b3 0xd621bfc5ed01fa)) (q (w 0x6cc0a384050a36 0xc2c177820e828f 0x101400a852905ae 0x15dc0ac856485af) (w 0x94439785450a26 0x54273820f03f6 0x26520acc3af080a 0xbbe28d830b036a))) (q (q (w 0xec20acc2d702b1 0x5660ac810301fa 0xb5e3e484470f7d 0xbc4258884b020d) (w 0x127c268818b012e 0x12f417a84770c2e 0xcca083c3b3075e 0xce607a83338672)) (q (w 0xce41d880eb0665 0x30c2b24107820e 0x145c15189570616 0x30e1d782550a52) (w 0x30c1bd899905dd 0x8bc46342a3820e 0x37c3ea882703aa 0x1dc413784150186)))) (q (q (q (w 0x12c418a899901ae 0x185c24f84d10316 0xa8c25e82f508ee 0xebc1d98159020e) (w 0x922061c1b3028e 0x37e3d984cd0316 0x37a083c63b0f75 0xc5408340df8186)) (q (w 0x169456b8a78828f 0x543dc8147020e 0x29e206fc0c301be 0x51e49a84cd0e1e) (w 0x12442ee86cd0cfd 0x17b413b882514f2 0xe4408341598822 0x125c1f385dd0de6))) (q (q (w 0x543dc827702b2 0x51c0c584110bda 0xebc1d984e8828f 0x30c06f8411028e) (w 0x53c1c8843881bf 0x24342ee8a0b0b36 0x41c2f683150932 0x1ee43d884470f66)) (q (w 0x51e06180df002a 0x236420084ed14fd 0x29e4128821d0832 0x4841ce820f01b2) (w 0xa0c49a885d1282 0x51c0c584e701f2 0x1ec422387b30bda 0xa4400a80c301be)))))) (q (q (q (q (q (w 0x30e2b4807e802b 0x10a06cc03b0e15 0x101444840438122 0x9ac060828c81bf) (w 0x5662af8ad4828f 0x6ce44488f310f1 0x14ba151caab1491 0x6042b142ef8016)) (q (w 0x37448e822485eb 0x122206ec4990b12 0xebc25d84c3030a 0x3ec21e42258772) (w 0x11e42ff40fb8832 0x67e109819e8673 0x1fa109c2e300fd 0xf8c45141b38366))) (q (q (w 0xb8e2f284a90c4a 0x1b9c21284a30add 0x179420882e3037a 0x6f604885bd0ea6) (w 0x2282171c0f315c9 0x127418e43598a7e 0x12fa1bdc4c3098a 0xfdc18e866d0926)) (q (w 0x1bd21c8c4cd06f6 0x1d5c1c8818b08ae 0xece3a7875b1246 0x1d5c3a884510e9d) (w 0x1d421d9c3b31246 0x15fc1c88753088e 0x1d6c49187570316 0x1d4a1c8c3b3080a)))) (q (q (q (w 0xdec3a88447157e 0x115437a437b880a 0xf7649187570722 0x17942ff82b50639) (w 0x113c3a9449f8932 0xf743a881bd093e 0xe4437a837b030e 0x248c3ab875b0766)) (q (w 0x1d4c31d870c837b 0xdee4918757037a 0x1014262868d14f9 0xe464918757037a) (w 0x276208831d0139 0xdec04e84550ea1 0x62c37a89230eae 0x11543ab409d8722))) (q (q (w 0x1d4218ec6f51246 0x24d40c5831d0ebe 0x6e204ec37b013a 0x34c03f41b986c2) (w 0x6f40078a7c81a7 0x21f218ec9230eae 0xb04336837b8802 0x1d643ad88570932)) (q (w 0x248c3ab86410c7e 0x27422b874e8723 0xe443a5831d0dea 0x1d2a04ec9230eae) (w 0x6f6320863b037a 0x1d64048809d0ea5 0x2764918757037a 0x1fa0dec4ad10e5))))) (q (q (q (q (w 0x128c46940c5818a 0x9ac03f431d8772 0xe462c4892684d7 0x15fa055c0cb0155) (w 0x25c4c743b387be 0x68c03f40978136 0x68e143807e8137 0x1fa143c28b00fd)) (q (w 0xa2403f428b855a 0xab616a807e8513 0x1fa16ac2e100fd 0xa3403f40cd819a) (w 0xa16142807e851b 0x1fa06bc27101ad 0x2ec03f42e18b86 0x306060807e8177))) (q (q (w 0x1fa064c0c900fd 0x171403f40d581aa 0x99e133807e87bb 0x1fa17cc27105f1) (w 0xb6c03f426984d2 0xb7616e807e85b7 0x1fa0d5c1ab00fd 0x9c40da41af835e)) (q (w 0xa06140807e836b 0x1fa24fc8bd00fd 0x254403f44a99226 0x13464b3807e895b) (w 0x1fa1e0c3c100fd 0xcac03f44e98dae 0x13b64c3807e8657 0x1fa280c8dd00fd)))) (q (q (q (w 0x259403f451790f2 0x14ce2c5807e8a5f 0x1fa2afc2711359 0x18dc03f428f851e) (w 0x15b6365807e8ad3 0x1fa2c5c7fb00fd 0x29a403f45c39156 0x171e564807e8b8b)) (q (w 0x1fa2f8cac500fd 0x15403f446588ca 0x17ce478807e80ab 0x1fa302c2711061) (w 0x291c03f461f951a 0x13de27b807e8c4b 0x1fa316c6bd00fd 0x19ac03f45b98b72))) (q (q (w 0x18e64eb807e8c6f 0x12309c2710c25 0xf5403f400584e2 0x806138820087ab) (w 0x1fa328c8eb00fd 0xbb403f466391ea 0x19ae38c807e85db 0x1fa125c24b00fd)) (q (w 0x9c4551466d9382 0x99613882648ce7 0x1fa295c52b00fd 0x9c4178410b8216) (w 0x1a0647f807e85e3 0x1fa243c48700fd 0x8f403f41d183a2 0x107620e807e847b))))))) (q (q (q (q (q (q (w 0x1dc2072c0e500fd 0x1f6403f468384e2 0x13ee13884fa8d1b 0x1fa05bc0b700fd) (w 0xec03f43838706 0x6a60d4807e8077 0x1fa165c2710595 0x20403f40ef81de)) (q (w 0x36606c807e8103 0x1fa172c2e500fd 0x9c43ed4147828e 0x9fe13f807e8d7b) (w 0x6e203fc8e700fd 0x55c3e741b984e2 0x1b2e22287b684e3 0x97c57146cd8f9e))) (q (q (w 0x65620281948daf 0xa320cdc19b04e5 0x1c6a16dc26905b6 0x117c09b46df830e) (w 0x2e416988de826f 0x28ac262445f8b5a 0x1b9e14e897b126e 0x1ba620885c11065)) (q (w 0x1712376c497071d 0x14e43f345c58316 0x11a62db84688ddf 0x9dc082839d107d) (w 0x343c887f884ef 0x16de233847708de 0x59c1a881150ad5 0x1d7c1c7800b000e)))) (q (q (q (w 0x11bc23b85b708d2 0x456208846708f2 0x265454c839d000d 0x119e3ca83650032) (w 0x165c2d1826b04ed 0x11a603e874084ef 0x15ae23b846f13d9 0xb9625c80f905c9)) (q (w 0x12e62c38597050d 0x1c6a2cbc499109d 0x1bc1cd43118622 0x64c3c180670806) (w 0xe7409081530112 0x7f40fd84190316 0x17b4430826f0ef2 0x1be0aa839501f2))) (q (q (w 0x1be037818b0505 0x62c03780f91281 0x1be222877b0f9e 0xebc1dc84890bb1) (w 0x15fc1e38ac08113 0x28c426241938932 0x146c269439b926a 0x6d21d7c35d0a7a)) (q (w 0x192453280210432 0x862c985951532 0x1f3a03fc4b900fd 0x100e0ab83b99246) (w 0x1f3a085c1810215 0x116c3b0457f8122 0x146c0dc45b78b4e 0xf1c1fa82ee8373))))) (q (q (q (q (w 0x16dc2d38413078f 0xf6c17741b98372 0x148c40c83a70792 0x104c2cf83610b82) (w 0xe9e2db85a708b6 0x6e21e4c0910771 0xf1c2e341b9874e 0x169c20985b70372)) (q (w 0xe8402883508373 0x176c28d84050756 0xd842e085a70372 0x79c1f185788373) (w 0x86406b81b5001a 0x2a642698af90032 0xd842e085930b2a 0x224c202851b0372))) (q (q (w 0x18a1d0c77308ee 0xb2c0c68af9002e 0xd8453182b70986 0x1dcc202851b0372) (w 0x640068350856f 0xe9e264850d0b56 0xf0c1e3c78b0f51 0x22c2bc445b880a)) (q (w 0x116c03185238986 0x101457d8a630372 0xe9c15b83610a36 0x224c23b84790742) (w 0x2be21d0c5910ee6 0xd8402d80170596 0x146c3b983a10597 0x79c4ab43a1822a)))) (q (q (q (w 0xb2c1f186fb036a 0xd843538393073e 0x79e08a85910a36 0x16440f3837d071d) (w 0xf0c3f341e78742 0x1e3429180630c7a 0xe7c16583e3056e 0x1a9c53183930fca)) (q (w 0x79c54c850d0fc2 0x164428d81b906c2 0x17ea031c1150742 0x146c1b080a10042) (w 0x14c3b9402180c6 0x8400186830d7a 0x35a010c51b0372 0x109c2cf84150692))) (q (q (w 0xd842e08021084a 0x2a010c51b0372 0xd4c1d7805315fe 0x2fc2cf84130c0a) (w 0xd842e0842501a2 0x1282031c0210a36 0x18a050c00b07ea 0x1992010c02108f6)) (q (w 0x84243851b06a2 0xff42e4406386c2 0x167c2c540a18142 0x28403140bf8cda) (w 0x146c01080bf06c2 0x104c17740219126 0xdc44c4063882a 0x2fe06082868143)))))) (q (q (q (q (q (w 0x6dc0df873f0fad 0x34653d84e88183 0xfaa0f3c63d08d1 0x27ba15bc77f0ab2) (w 0xb2e42b829d1256 0x1f41dc807d010d 0x12142d981ce80fb 0xbc421d4087892e)) (q (w 0x11e404389c8839f 0x10a41ed81ce810f 0x1c1c20883b50976 0x21c0488703092e) (w 0x21e23c85bd0d0e 0x121437f84510e01 0x3c02141cf810e 0x1c220e7c1cf0087))) (q (q (w 0x73c04382af1366 0xbbc00783c885df 0x248c15e41cf839e 0xfea1a4c08705df) (w 0x21c242834915e6 0x115c0e74349839e 0x11543d843538692 0x21c0e7834906a6)) (q (w 0x215c1324087890a 0x1e0c49f88ee839f 0xd262fa82bc84cb 0xfea1a9c4910f05) (w 0xf240078709090a 0x15dc275824086c3 0xbc40be854102a2 0xbac12387830d06)))) (q (q (q (w 0x26140ad88570292 0xd842de87070822 0x3c04384851462 0x56e1e489b30792) (w 0x5f62f784510905 0x5f60be88670f61 0x56c021815b090a 0x10c3a681ce8087)) (q (w 0x33443f4043810e 0x3c0c5807d051e 0x1c4c3d840878086 0x21fc34080870e02) (w 0x4220adc4850086 0x4260ad804308f2 0x219c0adc3e50e11 0x4240218681039f))) (q (q (w 0x422021c485010e 0x17d2021c04300fa 0x5c470407d82fe 0xbae328809c8213) (w 0xd863ba84470eed 0x29621bec18b086d 0x2721cfcaa708f2 0xe7c13843a18356)) (q (w 0xed60c48840874f 0x84c156813708c9 0x18941ee85f1069e 0xf0e06682e309a2) (w 0xf26066818b1529 0x13441e4836d0785 0x7dc04e43c38806 0xf2631d803a83ef))))) (q (q (q (q (w 0xfae24c85c30c65 0x97614b825d0a01 0x240c2b985090c11 0x25bc1a084e50466) (w 0x1b6c30a8537115e 0x11b42e9825d0d22 0x1c6c3bd8603060e 0x1a0422887e70e56)) (q (w 0x14c415682130586 0x6a425c83eb095a 0x1eda119c5ad0032 0xfac3408233020e) (w 0x41e00c81a90972 0x1f1c119c63b0f85 0x6a425c83eb020e 0xec17180e10032))) (q (q (w 0x171453b811d0246 0x1a041be818b051e 0x661e184030192 0x218437e818b0099) (w 0x62c007862d0076 0xb8414440c98d02 0x100c00c80c8820f 0x13141e8896e8033)) (q (w 0xd0a064c53109ca 0x25cc44d41a9848e 0xe5c210424789fe 0xa542c0858313ce) (w 0x19d435a87eb0d8a 0x6640df81e50cee 0xb844b981a30fae 0x1c6c23685ad014a)))) (q (q (q (w 0xf441348247018a 0xd0c26282070472 0xc1c27281a90952 0x1dec39587e70ba6) (w 0x193434087c30f6e 0x32404e8033007a 0x124424c84970016 0xa0c02786c90936)) (q (w 0xec54a80f70242 0xce0c5800f0652 0x3263e384510f75 0x48436484990c76) (w 0x3c194803b01ee 0xf0c00c80330316 0x9ac14340198806 0x3e427640338176))) (q (q (w 0x3b407b88608347 0x7961a6809c8353 0x10c419d86cd0f85 0xcf41348106848f) (w 0x12c2083c2850316 0x15b4026825d8112 0x65c00c8431021a 0x1cdc323818b0426)) (q (w 0x2a54083811d0216 0x17cc41d42838316 0xfe4190413d827a 0xa0421586bf0ade) (w 0x4f2140c68d0be6 0x65c01d82d50466 0xa2622386cc827b 0x145c1188281027a)))))))) (q (q (q (q (q (q (q (w 0x27c29881b3049e 0x64218810d0ad2 0xa0c08382ad0426 0x62c08e8a951246) (w 0x9640b18340813f 0x62c08e809f03ba 0x8cc02687c6813f 0x62c08381970076)) (q (w 0x2a54033413d9246 0x2060c586c70102 0x10c449182890279 0xa0c04f80810032) (w 0x27e21882888103 0x62c2fe81e900fd 0x4f6565853080ff 0x10c408685b9048d))) (q (q (w 0xc340cb803b0032 0x6ac09e81eb0682 0xb5454a8123023a 0xa0c040807f0316) (w 0x62c0408663020e 0x1fe01087c28077 0xee01d818b0b1d 0x206323873704b9)) (q (w 0x12d2043c0870791 0x3342188087009a 0x21e0c580190076 0x13404389230fcd) (w 0x20404f404d8316 0x248c15e88450216 0x33406280190862 0x189c043818b0076)))) (q (q (q (w 0x13c04e4019809a 0x11fc200871e8077 0x13e2068264809b 0x272040c0c70e45) (w 0x7cc04e40878a42 0x42e20d809c820f 0x100a086c2510441 0x5d43844123888e)) (q (w 0x146c43b413d8e36 0x10242674163880a 0x65e2dd881682eb 0x1b0a0d5c84d0f3d) (w 0xd3c34741b38122 0x6ce0d986d30d86 0xd541a781970d85 0x776294809c832f))) (q (q (w 0xedc228819714f1 0x6cc34c83b1077a 0x51e1ee8146832f 0x2ae20f4c4990419) (w 0x179418e41eb8956 0x8362e7829a83e7 0x22109c2670885 0x16c436b40098832)) (q (w 0x6f62f281bc8443 0xb920fcc52d03f1 0x14b41d642318032 0x3762f280dc8467) (w 0x119a123c45f08d1 0x1864068424f8a36 0x13e2e0804e81a3 0x272126c24d0139))))) (q (q (q (q (w 0x26c04e41a5834a 0x95612a809c8137 0x27212ec51d0139 0x95c04e42818a1e) (w 0x90e121809c84af 0x27202ec05d0139 0x15c04e406180c2 0x14e029809c80af)) (q (w 0x2720e2c1c50139 0x72404e41c7838e 0x7360e6809c8393 0x2720d3c1a70139) (w 0x16c04e41ad835a 0x72e0e5809c80b7 0x2720f7c1ef0139 0x7d404e41ed83da))) (q (q (w 0x2760f8809c83eb 0x7520e9c1d903a5 0x7640da41d583b2 0x7c60ec825a836b) (w 0x2182033c1d900cd 0xedc09a819715e6 0x1b0c0d983b1077a 0x151c0f486fc826b)) (q (w 0x179421883b1026a 0x65e09a863b0d9e 0x76628c81b390c2 0xd4439e84570dc5) (w 0x199433f41e98e4a 0x7641a8834f03d2 0xb841d084d883d3 0x7a4578886084b7)))) (q (q (q (w 0x190443041e983b2 0x764170813515a6 0x1b642f682128507 0x6dc4b986dd063e) (w 0x66420e835103c2 0xd3c1aa82e109b2 0x64371804903b2 0x4d20f0c2830d82)) (q (w 0x25cc36e41ab8356 0xc1c32282a1036e 0x6437181ab0db2 0x18e422b88608357) (w 0x19d43f581ab0d9e 0x1b0400c86e303c2 0x7a40ec83510506 0x136410c81b48357))) (q (q (w 0x6ac0d985b50c92 0x6ae1aa834f03b2 0x21820d9c25503e9 0x6449941d99366) (w 0x65e0cb81d883c3 0x76612e85c109b1 0xd040f4c2b305f1 0x95430e818b0686)) (q (w 0x7640d386410d82 0x4d43088355069e 0x6ae36981ab034f 0x6ae0d581b90cfd) (w 0x6ac28380210cfd 0x112c33f41a7834e 0x74a0d3c1a70042 0x69c0f041ab8456)))))) (q (q (q (q (q (w 0x97412d4135826a 0x111c0cb86d2834f 0x17f209ac1350d32 0x17f44304087810e) (w 0x4d44308519026a 0x65c22786d2826b 0x248c43081350dc6 0x7862f6879c83b3)) (q (w 0x13cc27e81d30501 0x96e56385530b32 0xd742c989eb0879 0x10f2141c4d709aa) (w 0x27dc14189eb0b0e 0xa0e26b835d06ca 0xa261268243040d 0xea2147c2c915ed))) (q (q (w 0xd4a14dc06103ba 0xd9c26b42ad892e 0x9742bd42c98a7a 0xb8e200853d04aa) (w 0xb6049802d011d 0xf5c10b801d0369 0x76200853d09b6 0x762049c0570775)) (q (w 0x4863f9812101ea 0x76210bc0eb0b95 0x762172c121005e 0x16fa186c1210076) (w 0xa9a18ec6850fd6 0x280c4fa432183aa 0xde44f3854f0b02 0x6fc2eb87eb0d8a)))) (q (q (q (w 0xcee1b684d08653 0xbc219eca911541 0x88c0e942f19576 0xd0e01d86d083a7) (w 0xd361ae851b0fd9 0xa1a090c3bf0241 0x104419e434f8742 0x42600d8108867b)) (q (w 0xd3e1ee826b069d 0xd460fb89dd020d 0xa94155838503e9 0xa940e2820683eb) (w 0xa9642987df04da 0x187a1a9c24d03ed 0xb1413043558742 0x7d60fa810684c3))) (q (q (w 0x7ba162c1cb00a6 0x84a1b3c2a7079e 0x84e16a8531038a 0xdb600584a306b1) (w 0x14c0ee81cb0365 0x81c04d81f680a7 0x15e20d9c1c70062 0x1fd21bcc55907be)) (q (w 0x1664460437d8daa 0xa040e48946870b 0x15dc14085648393 0x2c0068196872f) (w 0x65e23e8471000e 0x55c160c2c115a2 0x54408d43ad8122 0x166414484d31182))))) (q (q (q (q (w 0x14ec4238a6f0572 0x32208dc25d0b76 0x63a064c63f075a 0xa8c07f85f70116) (w 0x221c17987f90752 0x215c43b82290aca 0x5cc28d82050596 0x2440ab80c9080a)) (q (w 0x22e1d6863f065e 0x212064c0ef0461 0xe2439e8237045a 0x125c1c383ed04f2) (w 0x150c0f88576810b 0x10c3c340ef8aca 0x3c3c2845101ff 0x5f4045809102ae))) (q (q (w 0x34429788c083e3 0x1e12068c25d0742 0x940da422d88a2 0x1324303881f118a) (w 0x14ec2dd811b0a12 0x27b428d88148237 0x55c55988570116 0x7c424281f10122)) (q (w 0x3b44f486c08463 0x3b63fc84970712 0x3b411bc4550df1 0x55c0f8819701fe) (w 0x1214118808b0122 0x1c742b7408b83e2 0x3b642b868f08f2 0x22e04881570116)))) (q (q (q (w 0x97429f824d0af5 0x1904122827a81ff 0x8b43c341f18116 0xfdc11241f183e2) (w 0x12644078792844b 0x4cc0ec422d8bca 0x916217823193d2 0x7c604583c703e2)) (q (w 0x7c4045864103fd 0x7fc11b878683ff 0x19042a441f183e2 0x22c2f781f106b6) (w 0xdf408986b683e3 0x115c38541ff8822 0xe2c06e87b903fe 0x454208822d0b2e))) (q (q (w 0x22c1e3849903e2 0x44c35b81d883ff 0xe2c208880f085e 0x115c37c41138b2e) (w 0x7fc32087850226 0x104408a822d01ba 0x7fe0f8808b078e 0x7fe0ff844b02ad)) (q (w 0x1ee20bcc58702f1 0x8de045864103fe 0x7fe11b81ff0f09 0x167c039801d01fd) (w 0x14f421283d7019a 0xafc2e0856f0f42 0x13340c284010156 0x7c401081fe803b))))))) (q (q (q (q (q (w 0x21ac3d7816680e7 0x8ac4c641678a12 0x1cfc0b3838d07b6 0x15d428483f30f82) (w 0xf1c2a98635158e 0x59e32080730116 0x7fe24c849d11a9 0x22c1e3807302ce)) (q (w 0x1264010835a82cf 0xc5c45a88010c5e 0x19040b384050a26 0xf1c03985e30aa6) (w 0x14243d741678116 0x27b420084ba8457 0x1cc0f885750ad6 0x7c60b3808b078e))) (q (q (w 0x154c50288b51001 0xfdc13dc509046f 0x1cc1e38ac703e2 0xf1c03981ff0116) (w 0xcd42a441f18116 0x8dc3178499093a 0x59c0f884050a26 0x1cc2ba85530bc6)) (q (w 0x1ce04585ef078e 0xe420b3c01700c9 0x6c62a581b106d6 0x1bcc31a83e30459) (w 0x7620f8c4990822 0x1e003800d0016 0x2e0c983b303e6 0x36039873302fa)))) (q (q (q (w 0x28520bec3f7142d 0xc3c3048559066e 0x7c4407822d0a22 0x12642f284110de6) (w 0x55a0c9c00d00e6 0x1920f8c1930492 0x6cc0f741c7838e 0x133428a80068367)) (q (w 0x2b5c12481ff8316 0x64c0ab800d00e6 0x9440be81fe8327 0x1cc0c9830f03e2) (w 0x124c260400d801a 0xfdc003419388de 0xa0412a8a0511c6 0x23520f8c5530aea))) (q (q (w 0x3450581590932 0x13f401a867c83ff 0x154c26e85e304b6 0x92624c8ac70b32) (w 0x96e20085450aed 0x1ccc1248387000e 0x7fc187831904a2 0x342a9857500e6)) (q (w 0x15dc1e6842483ff 0x1c45784770802 0x5642c4859b0c1a 0x9262a985750fde) (w 0x15d400383f71429 0x92418782510aa6 0x96c039800d03fe 0x7fc124830f04a2))))) (q (q (q (q (w 0x7fe039800d0aa6 0x76408180a10cf9 0x166c2ce84af0362 0x179c24c890d0012) (w 0x169418a8ad7000e 0x9bc06b85248013 0x342a9822a8143 0xc542d28ad7000e)) (q (w 0xd7a006c07303fe 0x25743e340d78116 0x1e5c3dd41b18116 0x8820ffc00d0116) (w 0x11440d8424985a6 0x255212dc00d03fe 0x1334003408b8116 0xae624b84910547))) (q (q (w 0x1a15fc4570115 0x133425f83f708de 0x1a092c18b024a 0x6042b18495126a) (w 0x1cc09282be8303 0xb2e12d81ff001a 0xafa179c44b03fd 0xbcc0ab82b90316)) (q (w 0x96c00681ff00e6 0x9b4190400d8596 0x95445780031362 0x7fe10b834105ca) (w 0x62c10b80930619 0x24d438782a284b7 0x87410a84ca84db 0x24dc02680068547)))) (q (q (w 0x7da026c18b126a 0x6e26b836f0036 0x341ca801500e5 0x7741d1829a802b) (w 0x1c042028ab502f6 0x2afc0ab844700e6 0x222c32342b9801a 0x18404987f303b2)) (w 0xafe006861700e6 0x77412a81930ec5 0xae430b82bf080a 0xae6006862700e6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150098845719447346883892655210500),(2,954848893111279669),(3,14631420108),(4,9408875423717089878199),(5,9408875423717089878169),(6,1638521),(7,139102650900633),(9,51177630760659505729110241412768743430),(10,1499257),(12,12953264180),(13,584377824062575469784328339496),(14,8117549294262783942809),(15,116561655931021),(16,1745097),(17,15503646772),(21,128450951049373550557331463),(22,7674638256168252833927),(23,104465886683271),(25,1098968479300739124),(29,84121834545192),(33,2072769),(37,2150098843603716459575852614696964),(38,118210453282969),(39,8043739798320540745830),(41,905329640255578152),(42,689132665597231156),(43,84121834528808),(44,963883033689268357),(45,110510113595432),(46,84122371432488),(48,110511187370024),(49,117112150016204),(51,7379346223155702169641),(55,614076595801589187452196012063),(56,1491011),(57,1572985),(58,130302598054029),(59,515044718053547161499015979150),(61,389300641935207681905832873525591345864708),(62,139102516404377),(63,136352931709012),(64,134154714063001),(65,139102651064468),(66,1071983719337287833),(67,2039848),(68,1135023668222754972),(69,139648178266136),(70,515045321926098099812703469702),(72,2072663),(73,959372833770741800),(74,124824616379946375282081811),(75,140202162167955),(76,118211393101969),(77,95118829191208),(78,8560081975006121230376),(79,136352864329813),(80,527424420936141807935334416437),(85,117111746928773),(88,2352920464969080453205648971374612),(91,71939794170722952454520884),(93,84122639949876),(95,9002970472558433034292),(96,9408956436273848197159),(97,1139548157161881652),(98,86321931657268),(100,74357129229051754859143220),(102,117108257234996),(103,140201625485471),(104,9335047911177783246888),(105,118211795460148),(106,117107988668468),(107,139652339761273),(108,138546787024920),(109,127007486189734),(110,1148552610590679240),(111,1044945627824521352),(114,1139508573870653492),(116,9150301217023463555192),(118,16980304085),(119,345768926414258358594878222341092171448361),(120,100615985504404),(125,1108007568553533587),(127,13960060968),(128,9076798001592829141151),(131,1044926384022028328),(132,1098996520873697413),(133,106115624075304),(134,8707732500884695056524),(137,9408938474112745595033),(138,14430150857),(141,9335092953771463475253),(144,959367336682528904),(145,14362288213),(146,122060086452377),(150,118210990448799),(151,127007486189744),(152,1148545462221480112),(153,118210990121095),(154,84122438516868),(155,995397782834741403),(156,2352969983477604496554597858672669),(157,1032478869355378396349382189109),(158,9150287705672744706081),(159,1044953324943122615),(162,837758051981418645),(163,959370085729984564),(164,139102516822164),(167,138003609215111),(168,139103791849648),(169,1108003719927685270),(171,14362288214),(172,140203236384958),(173,1117002668952191061),(174,17114456224),(175,120960574963860),(177,16980492489),(178,1148536115768516761),(179,7379382258550462029958),(184,84625951183758698876117000),(185,15503909065),(186,905332389907210385),(188,140204176163038),(189,140203236335809),(190,140201625518253),(192,118211795755167),(193,93998336402091954316001318),(200,16980082875),(201,1148538315798610080),(202,13490503816),(203,139103053734094),(205,11363464594522804396052),(207,1044942877569163397),(208,732948758678933967724783665156),(209,9076766458802043297844),(210,95118829854760),(211,124257967702056),(212,9150553418602596302968),(213,860287595594170409),(214,11074052136),(215,11611185204),(216,139652204798036),(217,70124560519167615516966952),(218,774709854475821097),(220,14295834777),(222,140202162356383),(224,2150190453584401461496005454520324),(225,11437445232199360462895),(226,100617059360808),(227,495228912380657396922425835560),(228,1108012517094187048),(229,100616522227752),(230,127005875298344),(231,136352864862293),(232,106115691372596),(233,819752450168766505),(234,1035923583015108649),(236,9798992004),(238,15638011944),(239,15680655811084628074534),(240,968374537145335961),(242,16712122408),(243,69824827531329),(244,9298019304593834606645),(245,118211392823431),(246,792724804889280552),(247,1044931881714614312),(248,140203236270120),(249,1148544363515273416),(250,74357498019799896817729576),(251,1044931881580167208),(252,490934144717930540),(255,569516800492468402455229759641),(256,864795044049289269),(257,11437445230550093045801),(258,16980189360),(259,12483674284),(262,11437526291494960676886),(263,76170259604968678054133910),(265,9076667382909312073768),(267,959367336682528915),(271,11363577191111229612061),(272,11363577188362450542621),(274,1135029166116823193),(275,127556839145645),(277,15973802189),(278,9408875423717761073352),(280,118210990121106),(281,4021795574921199894572),(282,131402243891334),(283,1148555909259911376),(285,138003139313814),(286,74357940782199408342237236),(288,9335115471769801638038),(289,11879702568),(290,140202162593945),(291,26297272802364132197392413),(292,11363757346091440709661),(293,77078171409736024206540852),(294,11879686184),(295,968387183072428165),(298,12953460776),(299,11879456808),(301,959372835784171560),(302,1908776),(304,11363757363134139375636),(305,1035941177416278183),(306,981897982155620454),(307,12282388532),(308,12550823988),(309,12013690932),(310,14430150816),(312,16644751446),(313,1387141674136010772),(314,11363757328498919055401),(315,532375879525924735474849742900),(316,14899421329),(317,140204578758864),(318,16711139414),(319,15503564852),(320,15638257704),(321,5030621959529787548095291619270776),(322,103365100077108),(323,1098976176620339252),(324,12483698728),(325,1107989974219931700),(326,9002857882567748780084),(327,11363757335096324431892),(329,1396149973036613654),(333,936859236700463144),(334,118211393167520),(336,93695551328666361425813529),(337,127007888744621),(338,1148518521837371432),(342,1117015317564457080),(343,1139528367697231896),(344,126035017979635242799349786),(346,9298267016869340323996),(347,9408821380522031284425),(348,1148505874030198808),(349,1148557009173799084),(350,1139547059529613432),(352,17114833111),(354,74357498100874035959226408),(356,127557644689572),(359,419247152002633912475140212972383449022470),(362,106115557072948),(363,1035945576267456614),(364,8486484173537817460935),(365,9002853371271070253108),(366,139100906020916),(368,2007092),(369,13758898216),(371,16980222140),(372,139104798736604),(373,103366374359080),(374,783716505653289012),(375,139102583947384),(376,4949452701291341380399161381396533),(378,118211258884255),(380,9298010295745312423989),(382,9408884439714182652111),(389,1044947826982265005),(392,1117010369560412188),(397,9408956492909435781240),(398,93393873289595715106103321),(399,89464311009554755215458329),(401,26296534901074886576562205),(403,140200551743647),(404,68626567915882336072864278090709655593),(405,1148518521837371444),(406,1144019320927789214),(409,117661972496505),(412,139103120826569),(413,968391028141760564),(414,74357424376964631934189702),(415,11437553313092724842521),(417,5645379300720558538782),(418,5030488230267736517742854200860694),(419,1117013664605659256),(420,1139547059529187448),(421,1108007568822427783),(422,13758963848),(423,959348094355800104),(424,70126183859667699789512744),(425,1044930232312725544),(426,100615246479400),(428,1148548212007297217),(429,138552828133500),(432,963886880704634934),(435,609136623999638260204197675048),(436,127557308883089),(438,77077765725510731489091719),(444,1148545462758400176),(445,16980361421),(447,968386083561070739),(448,1040449725382860933),(449,968374536339898420),(450,139105067139236),(453,140202162692246),(455,1117014217918627960),(456,138004548583588),(457,1035945575865442438),(459,628944875177450043102717132840),(461,9335169512216080941176),(462,135254628819094),(463,2072825),(464,11073388584),(465,70126184044342776665006240),(466,8043744303019680432249),(467,16980295766),(471,134155586871497),(474,120959769190545),(475,113809252466820),(476,14362280022),(480,139100100599860),(487,12819341489),(490,100615582687284),(494,16443416628),(498,136352864313369),(499,127008023134415),(505,17114652807),(509,1117009269243183129),(511,923348437818286213),(513,1753174),(523,135254628819079),(526,127558516842548),(529,14698545312),(534,215421213909605466986906886161),(541,122060220711062),(544,1148536115969646727),(561,140201222725785),(564,8322211925),(570,9335169515514951745656),(586,120410818740383),(591,1098981675453677620),(595,1148553159608090783),(599,140202162446508),(604,135800693096500),(606,117111478821021),(614,14295867552),(619,129757942939812),(625,1035927981531652233),(627,12953510045),(628,139100905914420),(631,14765531281),(635,16979828788),(636,140203236270263),(637,9371981930072179417141),(640,97866468073524),(645,127008023060676),(655,824242854582845526),(659,93696104915636158239940630),(661,127557644099636),(664,106115557081140),(665,124805576818740),(666,122060220711091),(668,1135043454063018049),(676,1117010369560707136),(678,2109551357672841624852033526038545),(683,131407143190700),(686,9408911461860494532791),(687,1135011021691519029),(688,136352864329753),(689,118211258613919),(690,1144045712428351662),(691,1139538264241840329),(695,119861063303365),(698,17114652891),(702,136905707454516),(703,139104865665144),(706,1099002567047127213),(724,1040449724912705683),(742,136353804632183),(744,139654620700759),(746,140202162200721),(748,14765645984),(750,122060220588179),(761,959364588171894836),(762,16980287648),(764,76170517971991645738238108),(767,14899970249),(771,16980435108),(772,1035942826683719814),(775,74357940935341591244529842),(777,954848892909838389),(779,117111747322016),(781,135255434059974),(782,117111142981785),(784,127557309030589),(785,134156258173092),(786,990910129816936500),(792,1040437629076996246),(794,140203706269886),(795,959376132037197876),(801,1751936540138848260),(802,11437553313091718209561),(803,122059281146009),(805,129659876868988179732037639),(807,3514711),(809,3514653),(810,3547445),(811,9150287705672744869909),(812,3383583),(813,3514649),(814,3514655),(819,3416349),(820,139104663568468),(821,9113736524087724113972),(822,1044959371853865012),(823,999917327058518166),(825,7084410015748688412725),(828,3449129),(829,3481897),(833,702645114753835061),(836,37783433354946639397535773),(838,120410818682932),(843,3547447),(849,15975740591099454292000),(850,2089209),(852,2150128559605231334346751075393563),(854,3449161),(856,968387183005393049),(857,386578382959305066761281567924922548912145),(859,1098996520873787525),(861,1148557007093473463),(863,1098995421161300116),(866,3383655),(869,1117002666804437077),(877,3416445),(879,1116998821265473564),(880,3383679),(883,9150553444991479554168),(884,990911779219087566),(886,9150589484787306242168),(887,1144052860461187137),(888,11400231966485950660616),(889,1108007568553976006),(899,139102651064453),(903,120410953392288),(904,139104060407987),(905,136353669521433),(910,14765711567),(912,2548021),(920,67103316016415098771914884),(923,120410013704345),(924,127007083143303),(926,118210788843673),(927,17114652838),(930,990909026278645893),(931,130857722978449),(938,1062972121566273712),(948,70126184003807081752240324),(960,7416311777694326096007),(961,1117012568181407864),(972,9150409303414520447096),(976,14295867540),(982,140203236507859),(986,13490503876),(998,120959769223321),(1007,140200551833772),(1009,139101711081625),(1013,3383607),(1016,11437373172956055117855),(1018,1148539965200285846),(1019,1144050653183541313),(1020,118211393167510),(1022,11363757328498918924313),(1028,1116981226327506974),(1030,1108005919286091926),(1031,140202162667655),(1033,140200014766233),(1037,160950945671151468505186172948),(1038,968378385771675798),(1041,131404123218092),(1044,136347764326487),(1046,999917328266420359),(1050,2040009),(1051,1116962534630023233),(1056,14765596832),(1062,2039991),(1067,2072795),(1069,14899847328),(1070,106115490046112),(1071,3416373),(1072,1116972980930379896),(1074,139101979771037),(1077,15503909071),(1080,140202498253008),(1083,139104194724048),(1088,869298094457749649),(1089,140201692487833),(1095,1108016912255041711),(1101,76775497453693314849685697),(1104,1148539965200146604),(1106,11363716799950899028004),(1107,108206203155103788065808425),(1113,13758963888),(1120,139103792021668),(1125,11437373174605322436639),(1130,1148544912935469256),(1131,1108007568553975958),(1135,287228385538451353318900097044),(1140,106115691372716),(1149,1144019871287582878),(1153,135254628819142),(1155,9150553435095270719608),(1156,140201222865071),(1162,1107994922022486151),(1163,127556839309448),(1164,2040054),(1165,140202632208556),(1168,16712007863),(1169,249),(1176,118211459940511),(1178,14430101664),(1183,2040039),(1188,15973556400),(1196,74961592138865116760277112),(1197,16980590780),(1200,106115624206489),(1213,1117014217448464504),(1214,1117012568382251128),(1215,1116998269227999352),(1218,16980287676),(1220,9408956492909838049400),(1226,13758963876),(1227,1144050657679876216),(1229,1117015316825890936),(1237,73753035303672658330419349),(1241,2040023),(1253,17114562767),(1255,1148554259388268664),(1258,9076694401208206639236),(1267,108202698242201285109932073),(1272,1148524020469465247),(1275,9150553421901131186296),(1276,1148557009576493229),(1280,631419546219547743431612039302),(1283,1117012568382734456),(1288,108312969494662),(1290,130855843791021),(1292,14765629600),(1296,9408979024647776305224),(1298,11400551742402673942569),(1300,1040449725382860936),(1302,11437373174605322559519),(1304,1139547059999326328),(1307,2109531549725444853037173026586632),(1314,9150490368207477612664),(1319,999917328266616967),(1325,1076486768202145926),(1331,106115489988761),(1333,9150454360303662465054),(1335,16980590812),(1345,127557309145264),(1360,1108003720128938134),(1368,129757942980784),(1370,14899814560),(1373,1098999269653364869),(1375,140202162593952),(1377,1148538865957093530),(1379,140204511650014),(1384,17114833116),(1385,136905574121687),(1387,17114456254),(1401,16980582615),(1403,11363757332347545362452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x39c10681df0d25 0x1c9c1d281bf0a06 0x118c39b849d05ae 0xd843808ab502f6) (w 0x540ab844700e6 0x5615c800d157e 0x64c261849d000d 0x540c9c617080a)) (q (w 0x2afc0ab844f001a 0xf440034015801a 0x55e14e8423098a 0xf2c285851b1135) (w 0x55c21184c5000e 0x3420280d7053a 0x34010801500e6 0xdb40eb81ee802b))) (q (q (w 0x1264450830b0432 0x156c0988ab102f6 0x77420282550af2 0x4c628d822681af) (w 0x3424c88a104a2 0x62c0bdc33300e6 0x340108073002a 0x22c22a81b083bf)) (q (w 0x1cc00a818b0117 0x56006802103be 0x1cc00a801902f5 0x1cc00a80190116) (w 0x762006c00d0042 0x1ce01d801580ae 0x2ec11e408b84de 0x40c1c1417b81d6)))) (q (q (q (w 0x296c21c41b18396 0x18cc31a859b029e 0x540fb414f8bca 0xbb416d82430366) (w 0xb84019825d018a 0x216c00340158742 0x12640f98225030a 0x6ce2538006818b)) (q (w 0x59204dc09b06a5 0x32624c85e50192 0x11fc23982b7000d 0xd420efc4990bfe) (w 0x65201cc1070072 0x774030818b01be 0x83607c866e832b 0x8dc17e8401000d))) (q (q (w 0x15d424c8ac70b32 0x83624c820c8433 0x10ec2cd83710651 0x149c07085e5087a) (w 0x182c1f38006844f 0x9a4307423d8b36 0x1cfc1f981aa8487 0x9d612f82748357)) (q (w 0x2b5c319860b000d 0x1a14ec4990bca 0x8ae2a985750456 0x1834144825d06f1) (w 0x104411685590c5e 0x86215bc5e5022a 0x1ada15bc2b70502 0x32c09a42b98b82))))) (q (q (q (q (w 0x104406686be8197 0x974541413587ba 0xb2e2528006857f 0xb5e10f83011449) (w 0x20c4c2814b04d9 0x26cc3e185390107 0x100411e8ac68297 0x8f64e58871045a)) (q (w 0x11ac0a587e70932 0x26cc3e181150822 0x114c1ae87b68297 0x10041cd814d07ae) (w 0x1c743c188650a82 0xafa0a6c70910ae 0x219420082df0512 0xb6e42b871d0f06))) (q (q (w 0x26cc0a5846b0299 0x73a16fc9b30a72 0xb7c3f382e583be 0xab20a5c9b30296) (w 0xb7e1cd84bf0802 0xb7c3f284990fed 0xbb60c284bf030a 0x52e4d9846b0296)) (q (w 0x46a179c8fb0ce5 0x241c0ea870707fe 0xaa41538103086a 0xab42a0871105d2) (w 0x4440ed83308237 0x217c32d869b04e6 0x38c34886950fd6 0x63c08d877b067e)))) (q (q (q (w 0xbcc100830305be 0xb1c09e872b05ce 0x2bc37782ad0fce 0x126424d871b0e12) (w 0xe5c0a8411b865e 0x46c16f818f04ae 0x10042a082e70402 0x126424d82ad0dde)) (q (w 0x1a08dc32f092e 0x5461bd88570e3a 0x45431e823d0fcd 0x1f9423687c30822) (w 0x52c08d871b02a2 0x10a20edc46b1366 0x743e1423d85e2 0x5441568491092e))) (q (q (w 0x206c0cc860684af 0x1bac197823f01de 0x15dc11c813881df 0x16c440e85650ef6) (w 0x4e40f0877a84e7 0x15ec2b8823909e2 0x1c4412082730502 0xd120f0c5b10a82)) (q (w 0x3ba120c0e101f2 0x95c12081e10172 0xb9c181820105e6 0x62425b872b0a82) (w 0x125c24d82ad02d2 0xb1c197815105be 0x11ac077c6270e36 0x14e44d981db0296)))))) (q (q (q (q (q (w 0x15d40f9414b9366 0x272c2028401000e 0x52c3f381db90e2 0x66a0a5c46b1366) (w 0x125c374419b85a2 0x1a0c39841e18922 0x104455d8429047a 0x8f613687128403)) (q (w 0x28448a4257830e 0x17b419e8aa10006 0x131423686de8007 0x11ac08a84050f86) (w 0x802050c0430fca 0x1f0c38e81e10b82 0x1f94235871b08da 0x52c3c680a10086))) (q (q (w 0x2843db870904ae 0x2864d9814b0f1a 0x62c23581e1097d 0x3c3f2846d0f86) (w 0x8060a5878d0142 0x284100804d0e35 0x286491814b0f1a 0x22cc2bd831b06b1)) (q (w 0x25f4262414b8a36 0x63404c870f071e 0x2bc3788af68133 0x126c080420185a6) (w 0xe7400341018bda 0x1140b842738ff2 0xb46071820082e3 0x1fac19f88090479)))) (q (q (q (w 0x1f9412f87fd0d0a 0x8f6384878d0086 0x1f9c24c82b70e25 0x1c6a11ec709047a) (w 0x1e34384823d04ae 0x4240fb423d8f6e 0x42612e85c1035a 0xc2a282810af5)) (q (w 0x256410782ad096e 0x10441368109120e 0x1dec273804304aa 0x782001c78d047a) (w 0x8d43a341098dda 0x86c10e802d011e 0x22041a0831311d2 0x1c4a016c40b031a))) (q (q (w 0xe38487b70006 0x97c3f386030d11 0x10c3f2877b01ae 0x1c6c29b81150f86) (w 0x7745588157030e 0x1e34001840504aa 0x7dc5088916811f 0x35e0ee81d900b6)) (q (w 0xdfc07e830b041d 0x61c047805301ae 0x10140ee8ab102ae 0x1e3402182550006) (w 0x61c168871a8007 0x604136872b02d2 0x1e3402187e50e12 0xc024877b0e26))))) (q (q (q (q (w 0x123c03d40538e12 0x1b40fc82330612 0x98430a812b00d2 0x19640a081430336) (w 0x197c333885f0db6 0x2bc2d781110cc2 0x235a036c60305a6 0x28403680e10212)) (q (w 0x10c3f287a50fba 0x17b438480030092 0x5a40c0872b00a6 0x61c38d80990dd6) (w 0x22047c78d04da 0x1e3404787e709f2 0x1edc38987b700a6 0x1c8429340098e12))) (q (q (w 0x14e07182490bae 0x1bac070804500d9 0x55c29e818d04e6 0x1f7405086271136) (w 0x17b40b584050f4a 0x1f5c029877b027e 0x1f0c096872b02e6 0x10c3f28003022a)) (q (w 0x2428d87090f1a 0x12bc128814a808b 0x14c3bd80450fce 0x1f9438481730fae) (w 0x1f0c20280030086 0x24096872b022a 0x28a43eb40038f1a 0x5ac1688053007a)))) (q (q (q (w 0xe001871a808b 0xc029c1870dcd 0x1c4a001c78d0012 0x263db870901da) (w 0xada036c63d0005 0x1b4047c7e70932 0x1c2400487e50e26 0x76c3fb40098f6e)) (q (w 0x542057c00308f6 0x35e00184790236 0x1f7c0c7825302f9 0x80414e877b064a) (w 0x9b40708477071e 0x1b43f3838b03b6 0x4f41fd80d70fca 0x124001832f0e36))) (q (q (w 0x2638487b70012 0x1204041814d0f85 0x2bc1fd40838012 0x1c2400480830fca) (w 0x135c20380748013 0xd940d680270756 0x2562013c1dd00b6 0x9cc08d85670b3e)) (q (w 0x17b409f89071462 0x77401380090006 0x160048115000a 0x8e43bd83010161) (w 0x2cc2d88205000a 0x1c6c38481150f86 0xb043f38003027a 0x175c18e40058012))))))) (q (q (q (q (q (q (w 0x6f43bd872b051e 0x1b43f380ff095e 0x10143f281730fae 0x4543e180b3000a) (w 0x1600480030e12 0x14e4002848105b5 0xc00281df0fce 0x4fc3bd40058012)) (q (w 0x1f5c11482d70aca 0x81428d817310ee 0x1408a87c30006 0xb043f384050e36) (w 0x1b43f240278012 0x384127405b804e 0x110407d852703b2 0x114342872b0fd6))) (q (q (w 0x2cc001828f0bae 0x1438481150f86 0x12643f284050e36 0x1f9c2f28027056a) (w 0x240b987d700b6 0x7641b2819e800b 0x12bc52785dd0262 0x2428d80050ef6)) (q (w 0x1602d87e70932 0x4543e184810299 0x1f9c29c8009000a 0xc004800503be) (w 0x1605e80728007 0x75a004c8a70e79 0x9e0f781f70076 0x11603580690095)))) (q (q (q (w 0x1ac4533832d03d1 0x24d400782550682 0x24395404b8316 0x1b1410183070c52) (w 0x141411086850fd6 0xb4c3db877b0096 0x62c13687c30e36 0x1f9400587e70fae)) (q (w 0x263c68003001e 0x404005c06f0e55 0x17e2025c0030522 0x126c07982f5101a) (w 0x216a02dc18b001e 0x153c003862b0916 0x6dc07084f5073a 0x1cac1838295052e))) (q (q (w 0x1f9c30185d300b6 0x1b84264822b0a12 0x17a411086850fd6 0x12c3bd800904be) (w 0x24d413682d30f86 0x1e34007818b0fca 0x263db871b0006 0xb0423c80ef0fcd)) (q (w 0x18f4047400f8006 0x1caa025c00f0fca 0x9e40bf86eb0d66 0x28c41ec8497126a) (w 0x28416087e701de 0x1c6c16387a50fba 0x8e415f405b8006 0xbec0bb84010272))))) (q (q (q (q (w 0x76c0a786eb0912 0x1f9c24c85d503e6 0x70c02d87e50c7a 0x1a1434587eb0ca6) (w 0x1f0c2d880b9043e 0x2412f871b0096 0x8b2025c0030fae 0x18f43f380dd0226)) (q (w 0x24208800f0fca 0x1264113400f8006 0xb5c34287e70fd6 0x141400787c3043e) (w 0x1edc38d85d70096 0x256a007c7d70012 0x166c2d182a905e6 0x28c449a815302fe))) (q (q (w 0xcbc16087e701de 0x1dec07c85ed0012 0x1fda025c003001e 0x16e00180f90716) (w 0x594106822504c5 0x16c31e87e70932 0x1dec004804b0fca 0x3ba007c003001e)) (q (w 0x1554042404b9462 0xb043f380ef1462 0x16e00780030012 0x16c3f2863d0011) (w 0x1f9c28482188013 0x1e0a004c00f0012 0x62c39b893509f6 0x12a007c0090006)))) (q (q (q (w 0x1c6c00182410ff2 0x14e400481150f86 0x9143f3800f0f1a 0x2182007c0090006) (w 0x3c2d487390702 0x260018009080a 0x22005c00b0f85 0x25ea007c003009a)) (q (w 0x3c3c682ed126a 0xe0018009030a 0x125c0f08477000d 0xedc07b81528013) (w 0x24c42b182d8801f 0xa025c17f0e7a 0x138c0fb40039366 0x20a43e7404d83de))) (q (q (w 0x1a6001857e80b7 0xe3a016c2590059 0x1fc2b0406b87d2 0xc036c7cf0892) (w 0x182c3c140758e12 0x21619c82bc8107 0x23e10b8a450241 0x734155808b03e9)) (q (w 0x32a045c5eb0502 0x27e415d40a1817a 0x2b4423a86bb0ab2 0x472057c41f0cd2) (w 0x55407483430142 0x24e3c680930316 0x31c040858d02bd 0x97400d408188f6)))))) (q (q (q (q (q (w 0x654196809305c6 0xacc17c8215043a 0x954533804312c2 0x9a00dc78d00ea) (w 0x85400d81f104ba 0xacc021855f05f2 0x1d412a8a6712c2 0x27c3e1401b8f1a)) (q (w 0x1e340ca801b0102 0x6e03a80030f9e 0x12fc26283c5139d 0x133424a8a06804f) (w 0x1fdc049c17f1106 0x1d400d807d0fca 0xae0db802a80fb 0x2741ba8079007e))) (q (q (w 0x624375825d0026 0xdd403c802a807f 0x1bac12e801303de 0x97c3d2803d00ba) (w 0x8e407380750f6e 0x66414780a90d26 0x1a4442f88a50416 0x2443f285af145a)) (q (w 0x1f43958323058e 0xc3e7877b0036 0x1d43d2803e8027 0x66434980e704be) (w 0x28b4348885f114a 0x1dec00d80030f9e 0x12fc1fb838e8057 0xac26689cf0986)))) (q (q (q (w 0x1f9c054820b0026 0x16bc31e828f114a 0x1a4411c87e510be 0x1cac51683230122) (w 0xc3e782c700fa 0x4e3db877b0036 0x1f9431e80270fcd 0x61423d861d0bea)) (q (w 0x6c03a80130e36 0xae22287c28027 0xc3e787b70026 0xa6c0bf80de8027) (w 0x4c0ee8061080a 0x84009403f80ea 0x1c6c0c280de80bb 0xbfc02e87c3048e))) (q (q (w 0x77414d803f0e56 0x6c009840500c2 0x1d400187cf0ef6 0x3c400281208027) (w 0x4dc0af400582fe 0x18f43f382a503fa 0x42c0378a6a8037 0x1d40c5825b0f86)) (q (w 0x7d201fc0130522 0x72c4cb85e704ba 0x1d4009811f0142 0x20c319405d807e) (w 0x6940f6829f15ae 0x179c4e7891b049a 0x1e64055863d0fce 0x1e3403487e500ba))))) (q (q (q (q (w 0x1d400987b7007e 0x1f940c2801a80bb 0x9bc0a480a3023a 0x1cc05e841501d6) (w 0x1d4009800500ba 0xac3db803f0f1a 0x1600187cf0f6e 0x1f3c3f381e700fd)) (q (w 0x1d40ca878d0006 0x934500401b800a 0x6c2f382a5058a 0x77400980030116) (w 0x1d400284050536 0x1f9c56b83928037 0x41c0f381cd053e 0x3d41b180250f86))) (q (q (w 0x6543c6801b0f32 0x1840ee89170536 0x1f3c0098005080a 0x1872002c0750006) (w 0x1da009c47b004e 0x102c2778a1500d6 0x18ac375854f04b2 0x1974372827500f6)) (q (w 0x1a5434b80b510be 0xc1c3f888df0d22 0x122c4cd872b01ce 0x4942d7860305a6) (w 0x62c02184cd0fca 0xc3e787dd0f4a 0x6e38d8075000a 0x624395842d0dd5)))) (q (q (q (w 0x1d400187cf02fe 0x17d429c4025800a 0x6c3c68025004f 0xc2e680810e36) (w 0x49201fc0750ef6 0x1760c584cd139e 0x1864e782790dd5 0x9419184cd047e)) (q (w 0x1cac00280030f9e 0x1d402e878d0126 0x1c6c0c28012804b 0x1d401f87e7004a) (w 0xc3e7802b0ef6 0x20dc3c640138f6e 0xc3e7818b004b 0x1544315403f80ea))) (q (q (w 0x1aac32a86e1059e 0x10941ab83990d5e 0x19c05280290b82 0x7fc3a2815f05f6) (w 0x1bc23087c30242 0x1cac25883ef0916 0xd1c2ec84c5097e 0x174414887dd0f4a)) (q (w 0x141400187cf06e6 0x1d400286eb008e 0x1f9c3eb803f0026 0x7fc01540298f6e) (w 0x4c3db80030f9e 0x12cc3aa406780ea 0x1bc3e18125071e 0x23a41e7872b043a)))))))) (q (q (q (q (q (q (q (w 0x157c01480670626 0x180c31e878d10ba 0x2443f285af05a6 0xa4403a80030f9e) (w 0x1c6c3f3803f0026 0xb401240298f6e 0x4c00187cf0052 0xa8c31840258fce)) (q (w 0x217409087450f32 0x1edc1a3800b0316 0x1d40c580130522 0xe3c1f0861a8053) (w 0x1d400985eb024a 0xc3e780290056 0x2443f2897f0f6e 0x943f380030f9e))) (q (q (w 0x174409800a804b 0x4c14887b700ea 0x273c249801c8017 0x10a40a284be803b) (w 0x7f43c180631586 0x7425d891b0802 0x4c03a80930b82 0x1f3c01580251396)) (q (w 0xaf200ec7b70006 0x1aa4158402988f2 0xfc40dd81c103f2 0x19e430a839903c6) (w 0x6741ab86db0d5a 0x18042c2869d0d3e 0x5f4198854d0b32 0xbec31781790412)))) (q (q (q (w 0x127456b85591236 0x24c1c7872b07b2 0x179c03a87dd0f4a 0x1f3c1b982c70026) (w 0x8fc3db80470a0a 0x2c3c68177000a 0x16bc235871b004a 0x1f5c00e80290fca)) (q (w 0xc3e7802b0006 0x2bc15e400b8f6e 0x13344e78278803b 0x1bac01580298312) (w 0x1edc03a87cf0016 0x2b1a005c003004a 0x2c24e83f704f6 0x2c012822b004a))) (q (q (w 0x1e340c280268017 0x1d4009800b09ce 0x940f387c2804b 0x139c3c680030f9e) (w 0x4e3f380130016 0x4c25f8a19139d 0x4e03a800b030a 0x1f3c3db847b0055)) (q (w 0x2e00580130006 0x146c4ca830b0369 0x1e34323899b00b2 0x1f9400580050c7a) (w 0xc03a817f0692 0x14e43c640138fce 0x1dea012c647010a 0x12c4044808f0036))))) (q (q (q (q (w 0x18f43c6818b0e6e 0x4c01280690fca 0x17443f380750016 0x4ba00dc0030f9e) (w 0x1f5c39c80db03a6 0x1b94219862b09c2 0x1a5434b813b0c9e 0xc1c3f8840f0d22)) (q (w 0x12c43bd87c301ce 0x1e3439b84e7097a 0x1cac24680250c7a 0x1f8c3f286030026) (w 0x2c00280750036 0xc3e785d10fce 0xa6402281428027 0xc143f580950ca6))) (q (q (w 0x92412386850d16 0x1f0c20780b908da 0x10c3f2819305a6 0x39c191878d0316) (w 0x1e943bd85cd04be 0x1d400187cf0fba 0x5b4009800b000a 0x18cc35186b88037)) (q (w 0x2e41ab845d0842 0x1f0c48b8489081e 0x1f3c010851b069a 0x16bc38d82c70006) (w 0x4c25d846b0fca 0x179c0b6800b080a 0x1e3411f801b003a 0x118c39580050316)))) (q (q (q (w 0x2c00980030e36 0x1eb40ea401d80ea 0x46413782ab0146 0x740288a45022e) (w 0x12ec0fd81fd026e 0x6c2f384051236 0x140c5878d047e 0x1d400584630e56)) (q (w 0x1da2002c0130e36 0x127428d835d0456 0x10140018005139e 0x1ed2002c0130016) (w 0x127428d822b0746 0x21044e783cb156a 0x4c0018005156a 0xdc3c040038016))) (q (q (w 0xf2c04681750c26 0x288404489cf07a6 0x62401483b504f2 0xe5400186eb00be) (w 0x1d40058463080a 0x262455a40038026 0xc002c1850f9a 0x248c03a800b0026)) (q (w 0x2e2f081e48007 0x1f1a009c39f0fa1 0x37c1d4401b8d4a 0x961c28a6e803b) (w 0x9e56b85590ab9 0x1f42001c00d0005 0x9c0d54029874e 0x235428483f702b2)))))) (q (q (q (q (q (w 0xae12a8578804f 0xb609f82290ac9 0xfdc24e8237158d 0xe7400440378456) (w 0xd3c25c800e8013 0xcec20880cd0742 0xc121400f8006 0x69c2b78207007f)) (q (w 0x132413f886b0392 0x10e00182e10bd2 0x343f285df0af9 0x35415c40458006) (w 0x116076804480a3 0xc1d0825d0049 0x114006805a804b 0xc16e8190808b))) (q (q (w 0x116491804480b3 0x1c0ec84590695 0x189419d84b90066 0x112003c0cd001e) (w 0xb84003400f8c7a 0xc09a80030742 0x7dc0c681c6800f 0x9b429581ef009a)) (q (w 0xe84021825d04aa 0x1e00180070042 0x97400a841d05ed 0x3438440158006) (w 0x176006878c80b7 0x11ec2ec400f801e 0x6402d405f830a 0x52007c003001e)))) (q (q (q (w 0x184400c85f304d2 0xe842998285008a 0x1fd200ac003019a 0x4d419d831b0352) (w 0x18e00183b90822 0x8fc0df8505146d 0x5a43eb82cd008e 0x574013871b0dd6)) (q (w 0x1e0c4e7805f04f2 0x11417f868d0f42 0x1e340dc87b7019a 0xc21887e70032) (w 0x9c049872a804f 0x5400687e700c6 0x2fa007c05b001e 0xc028401584d6))) (q (q (w 0xa44003897e804f 0x1e00687cf008a 0x21843048621028d 0xa742f2880f0de6) (w 0x10c15680070fce 0x841d0825d0592 0x343e780270822 0xc00a40078006)) (q (w 0x842b08006802b 0x2446b4007801e 0x34069871a8013 0xddc32540438006) (w 0x684338864300f2 0x196c08880a7015a 0x191434986950cf6 0x1cac375816901c6))))) (q (q (q (q (w 0x1c40c0809904da 0x14140df80490522 0x1edc31e878d0006 0xc7c0cc80148093) (w 0xbec14986930cf6 0x27dc08281bf15ae 0xe2c407822d01c2 0xb8426f80490fce)) (q (w 0x3c0878291008a 0x104401087b7000e 0x343e780270086 0x18dc48140078006) (w 0xe3c0278429082e 0x1c3eb85e907ce 0x3417087cf0822 0x1edc007844d0006))) (q (q (w 0xba003c00d0042 0x72c0f78107079e 0x3f408181d8801f 0x262f68009004e) (w 0x33400c824b132d 0x1c3bd80450e12 0x3a00ac003001a 0x243e7400f84ba)) (q (w 0x158400680070ef6 0x1e49180150042 0x260ec805706a1 0xb2a00ac59f0505) (w 0x19b40ec882d03d6 0x8600182e1075e 0x107419380cf0365 0x9e00182e1075e)))) (q (q (q (w 0x1f0a009c4690025 0x1c491802f801a 0x65c1fb80d08087 0xa1a012c003004a) (w 0xc16a40458006 0x13e001828c8093 0x9aa028c0030175 0xc17040578006)) (q (w 0x18e001826680bf 0x6ba033c00304d1 0xc24f40698006 0x1be001853080d7) (w 0x13a2039c0030781 0xc28040758006 0x1e6001828a80ef 0x13da03dc0030185))) (q (q (w 0xc1ea407d8006 0x206001866a80ff 0x392041c00303a1 0xc01140858006) (w 0x22600180b68047 0x9fa045c00301b1 0xc02a408d8006 0x23e001827680ab)) (q (w 0x62049c0030741 0xc19540198006 0x26600181a2812b 0xbaa019c0030065) (w 0xc1aa409d8006 0x286001817a813f 0x6c204dc0030135 0xc10940a38006))))))) (q (q (q (q (q (q (w 0xe00180c8814b 0xcc0ee81330011 0x100a053c09300be 0x10c234808b004a) (w 0x1f603e808a8153 0x15c0288085040d 0x58c11880590452 0x102c1cd4051840a)) (q (w 0x8ea042caf30312 0xb0c4f3895b06e2 0xa5419880e10b02 0x1fac36286a10526) (w 0x11c0f186750cf6 0x5bc04286eb047e 0x1c6c3db872b0a0a 0x14442b804b001a))) (q (q (w 0x6fc2eb84df0602 0x11a40148af300fa 0x174054808b0086 0x22c00c802915e6) (w 0x16a025c04308d2 0x12c15780519366 0x1f9a025c08b000e 0xa457982c1001a)) (q (w 0x12c021808b08d2 0x26ac2cf843e8053 0xe400380a70102 0x2401d8107006a) (w 0xd6049805f0066 0x111c36584050751 0x11404380350806 0x7dc01c828900ce)))) (q (q (q (w 0x17c01980090076 0x2612e809309be 0x168402b8021011d 0x17c569805a8043) (w 0xd6021800904ba 0x1c240f288350101 0x2401a8703088e 0x10c003809304ba)) (q (w 0xd600c897e8013 0x64122800d132d 0x3401a40399366 0xb3451b40359366) (w 0xbec11f8177008e 0x3140a786eb0e36 0xd43f385d50932 0x343c687b70a0a))) (q (q (w 0x137c00389b30072 0xd600c81bf0c22 0x8e411f88b300c1 0xc44166816f0662) (w 0x232c3f5869b000a 0x1f9c231872b05fe 0x1b2a002c0071246 0x6fc31e80051246)) (q (w 0x2401a800d0772 0x1522002c0430052 0x6401a80051246 0x160048029000e) (w 0x248c384400980a2 0x140048703088e 0x155c04440058086 0x1f5a004c007011a))))) (q (q (q (q (w 0x1644d98009001a 0x22c234853b074e 0xdc3f380430c7a 0x248c00287d70a12) (w 0x34491878d001a 0x24fc02d40098032 0x1600280090e0a 0x26cc012800d0fc9)) (q (w 0xb92014c63d0013 0x26cc00387c3021e 0x41404b804e806b 0x840b084170c42) (w 0x2ad41398489053a 0xf940ed8405132a 0x26cc087800700be 0x1794012825d0126))) (q (q (w 0x1f0c3f380350932 0x140038029001a 0xfc13240219366 0x72431182070a7a) (w 0x1324046886b0bd2 0x96049805f0fae 0x58c10280731045 0x1f0c3f281cf00b2)) (q (w 0x43c4d98007001a 0xd6002863d0053 0x9c034853f0029 0x5628d85e5037a) (w 0x4a409380410001 0x50408883310022 0x199c32d869b0286 0xa8434886950fd6)))) (q (q (q (w 0x5439580e305fe 0x195c09e846b059a 0x77c2ff87d70e36 0x1c3e1810f02e6) (w 0x73c24c89b30fba 0xd400687c30fce 0x1c4d980210052 0x6002810f00e2)) (q (w 0x18f400382ef06b5 0x81a008c001001a 0x101407f82891212 0x1f0c22487ce8043) (w 0x9f4224801a804f 0x34008800700da 0x7ba000c0050002 0x954015804d045e))) (q (q (w 0x14d400b80768023 0x1014205860900ca 0x7dc15680110062 0x95417184df03de) (w 0x974006878d004a 0x4002810f0126 0x63400e40119366 0x5c408886eb007a)) (q (w 0x14c38d865702d6 0x38c32286950cb6 0x4b43eb872b037e 0x43c0b9851b080a) (w 0x73c4d980070f86 0x1e340028011021e 0x1c00687c30002 0x60c15040179366)))))) (q (q (q (q (q (w 0x18cc31782fb0a9e 0x136c1c88505098e 0x7c2eb87b70e56 0x4343eb813113e2) (w 0x234128853f0092 0x30424c88a100d2 0x1e3400b87e70bca 0x17c4d98011001a)) (q (w 0x60008005000e 0x1c0068923004d 0x792000c0050002 0x343bd40058bbe) (w 0x1dea008c0011366 0x1c00883611246 0x4c15e40018002 0x3c02a401186b6))) (q (q (w 0x27404980070e02 0xd9a009c001013e 0x230403a8593038a 0x18c00387c504ba) (w 0x5e000809d0126 0x5c004800d0021 0xcc0ec4009800e 0x4049805f00fe)) (q (w 0x4051805b0023 0x3c0084017800a 0x404e80930e12 0x4c00b8123010e) (w 0x3449087c2801f 0x46000800704ba 0x26c010840b02cd 0x1f9c25781fd01fe)))) (q (q (q (w 0x28c002825d0c7a 0x43c0048001013e 0x1f3a004c00d001e 0x2400084490016) (w 0x260078011001a 0x95403781c503dd 0x294002805c8017 0x24000809d0bda)) (q (w 0x21c0058548800b 0x274049800704ba 0x1600280090002 0x1ea004c007005d) (w 0x28404c89d50476 0x18c02f807f0a3e 0x16400085ed0862 0x242f689188017))) (q (q (w 0xb043f3400f8002 0xb2008c00d0fca 0x8c0b182050a36 0x1f94005815b0002) (w 0x3c1978627001a 0x63a005c63d0022 0x146c2028abf06d2 0x4257800303be)) (q (w 0xc38483e5002a 0x1f9c000800f065e 0xe4d9800d0016 0x100c003809106b5) (w 0x4c4365400b8006 0x254034806b0422 0x1fc3cc863d0fce 0x2c00484470e12))))) (q (q (w 0x4001840300be 0x1124138400b9246 0xc003800f805e 0xe000884d0016) (w 0xc02e801900b5 0x2c4a483e48017 0x40c0ea888f0446 0x20c2f68079054e)) (q (w 0x24006878d0f9e 0x14000802300c6 0x10c400740038006 0x213400580070006) (w 0x2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h64 h81 h92 h112 h114 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1066 85),(R u120 (R u112 Z2051 112) 120),Z3105⟩,⟨Z344,Z1332,(R u112 Z2371 112),Z3521⟩,⟨Z557,Z1560,Z2655,Z3929⟩,⟨(R u112 Z813 112),Z1799,(R u57 Z2927 57),Z4065⟩⟩,⟨⟨(R u65 Z69 65),Z1128,Z2142,(R Z3208 u128 128)⟩,⟨(R u65 Z450 65),Z1386,(R u112 Z2418 112),Z3617⟩,⟨(R (R Z616 u92 92) u108 108),Z1595,(R u114 Z2688 114),Z3966⟩,⟨(R Z908 u50 50),(R Z1865 u108 108),(R u121 Z2943 121),Z4092⟩⟩,⟨⟨Z149,Z1213,(R Z2221 u108 108),(R u64 Z3277 64)⟩,⟨Z495,Z1496,(R (R u112 Z2485 112) u128 128),Z3756⟩,⟨Z694,(R (R Z1657 u92 92) u128 128),(R u120 Z2793 120),Z4003⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),(R u121 (R u114 Z2980 114) 121),Z4119⟩⟩,⟨⟨Z187,(R u57 Z1242 57),(R u101 Z2313 101),Z3433⟩,⟨Z512,Z1537,Z2606,Z3880⟩,⟨Z756,(R u114 Z1752 114),Z2850,Z4037⟩,⟨(R Z1013 u28 28),(R u101 Z1995 101),(R u121 Z3029 121),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,(R u120 Z2056 120),(R u121 Z3138 121)⟩,⟨(R Z352 u69 69),(R Z1337 u92 92),Z2380,Z3566⟩,⟨Z561,Z1573,(R u120 (R u114 Z2674 114) 120),Z3937⟩,⟨(R u112 Z821 112),Z1809,(R u121 Z2931 121),Z4069⟩⟩,⟨⟨Z88,(R u85 Z1159 85),(R Z2166 u108 108),(R u64 Z3220 64)⟩,⟨Z465,(R Z1390 u92 92),Z2425,Z3651⟩,⟨Z621,Z1600,(R u120 Z2692 120),Z3971⟩,⟨Z923,(R Z1869 u108 108),(R u57 Z2949 57),Z4099⟩⟩,⟨⟨Z161,(R u120 Z1218 120),(R u44 Z2227 44),Z3322⟩,⟨Z499,Z1513,(R u121 (R u114 Z2516 114) 121),Z3789⟩,⟨Z704,(R u37 (R u1 Z1672 1) 37),(R u114 Z2797 114),Z4015⟩,⟨Z969,(R u101 Z1934 101),(R u57 Z3000 57),Z4126⟩⟩,⟨⟨Z258,(R u121 Z1268 121),Z2325,Z3456⟩,⟨Z539,Z1541,Z2620,Z3908⟩,⟨Z777,Z1756,(R u120 Z2889 120),Z4045⟩,⟨Z1031,(R u101 Z1999 101),(R u121 Z3039 121),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1104 85),(R u121 Z2093 121),Z3158⟩,⟨Z404,Z1341,(R u112 Z2409 112),Z3574⟩,⟨(R Z586 u28 28),Z1584,(R u120 Z2678 120),Z3947⟩,⟨(R u21 (R u1 Z836 1) 21),Z1815,(R u121 Z2935 121),Z4078⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1169 85),Z2170,(R Z3259 u128 128)⟩,⟨Z472,Z1470,Z2434,Z3661⟩,⟨Z657,(R Z1627 u28 28),(R u101 (R u85 Z2742 85) 101),Z3981⟩,⟨(R u114 Z928 114),(R u101 Z1890 101),(R u57 Z2956 57),Z4103⟩⟩,⟨⟨Z176,(R u120 Z1223 120),(R u44 Z2237 44),Z3331⟩,⟨Z503,Z1518,(R u114 Z2586 114),Z3833⟩,⟨Z720,(R u101 (R u65 Z1698 65) 101),Z2824,Z4023⟩,⟨Z982,(R u101 Z1939 101),(R u57 Z3011 57),Z4131⟩⟩,⟨⟨Z291,Z1288,(R u112 Z2358 112),Z3488⟩,⟨Z544,Z1545,Z2639,Z3918⟩,⟨Z782,Z1765,(R (R u120 Z2906 120) u128 128),Z4051⟩,⟨Z1038,Z2024,(R u64 (R u44 Z3058 44) 64),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1109 85),(R u121 Z2106 121),Z3204⟩,⟨(R u65 Z437 65),(R Z1365 u28 28),(R u112 Z2414 112),Z3591⟩,⟨Z602,Z1588,(R u120 (R u114 Z2684 114) 120),Z3956⟩,⟨Z883,Z1841,(R u121 Z2939 121),Z4082⟩⟩,⟨⟨(R u65 Z130 65),Z1182,(R Z2217 u108 108),Z3263⟩,⟨Z478,(R u85 Z1482 85),(R u112 Z2476 112),Z3715⟩,⟨(R Z669 u69 69),Z1646,(R (R Z2776 u50 50) u56 56),Z3990⟩,⟨Z941,(R u101 Z1895 101),(R u121 Z2976 121),Z4112⟩⟩,⟨⟨Z182,(R u120 Z1228 120),(R u101 Z2304 101),Z3345⟩,⟨Z507,Z1530,(R u114 Z2591 114),Z3866⟩,⟨Z736,(R Z1735 u50 50),(R u120 Z2840 120),Z4032⟩,⟨Z989,Z1958,(R u57 Z3015 57),Z4152⟩⟩,⟨⟨Z305,(R Z1312 u28 28),(R u112 Z2367 112),Z3510⟩,⟨Z548,Z1551,Z2644,Z3925⟩,⟨Z806,Z1788,(R (R u120 Z2910 120) u128 128),Z4060⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u112 Z2046 112),(R (R (R Z3101 u92 92) u108 108) u128 128),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1068 85),(R u112 Z2052 112),(R u57 Z3106 57)⟩,⟨Z346,Z1334,Z2372,Z3524⟩,⟨Z558,Z1563,Z2656,Z3930⟩,⟨Z815,Z1800,(R u57 Z2928 57),Z4066⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1156 85),Z2161,Z3209⟩,⟨Z455,Z1387,Z2420,Z3619⟩,⟨(R (R Z617 u92 92) u108 108),Z1597,(R u114 Z2689 114),Z3967⟩,⟨Z920,(R Z1866 u108 108),(R u121 Z2944 121),Z4094⟩⟩,⟨⟨Z152,(R u120 Z1215 120),Z2222,Z3317⟩,⟨Z496,Z1500,(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3763⟩,⟨Z697,(R (R Z1658 u92 92) u128 128),(R u120 Z2794 120),Z4006⟩,⟨Z954,(R u37 Z1912 37),(R u121 (R u114 Z2981 114) 121),Z4121⟩⟩,⟨⟨Z188,(R u57 Z1245 57),(R u101 Z2317 101),Z3436⟩,⟨Z518,Z1538,Z2616,Z3881⟩,⟨Z769,Z1753,Z2852,Z4038⟩,⟨(R Z1014 u28 28),(R u101 Z1996 101),(R u121 Z3036 121),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1077 21),(R u120 (R u112 Z2057 112) 120),(R u121 Z3143 121)⟩,⟨Z396,(R Z1338 u92 92),Z2382,Z3569⟩,⟨Z563,Z1580,(R u114 Z2675 114),Z3938⟩,⟨(R u112 Z822 112),Z1811,(R u121 Z2932 121),Z4074⟩⟩,⟨⟨Z113,(R u85 Z1166 85),(R Z2167 u108 108),Z3237⟩,⟨Z466,(R Z1391 u92 92),Z2426,Z3652⟩,⟨Z622,Z1603,Z2693,Z3978⟩,⟨(R u114 Z924 114),(R Z1870 u108 108),(R u57 Z2950 57),Z4100⟩⟩,⟨⟨Z172,Z1219,(R u44 Z2231 44),Z3325⟩,⟨Z500,Z1514,(R u114 Z2579 114),Z3792⟩,⟨Z709,(R u37 (R u1 Z1677 1) 37),(R u114 Z2798 114),Z4019⟩,⟨Z970,(R u101 Z1936 101),(R u57 Z3001 57),Z4127⟩⟩,⟨⟨Z261,(R u121 Z1271 121),Z2329,Z3460⟩,⟨Z541,Z1542,Z2626,Z3915⟩,⟨Z778,(R u114 Z1757 114),(R u120 Z2892 120),Z4047⟩,⟨Z1034,(R u101 Z2000 101),(R u121 Z3040 121),Z1034⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1106 85),(R u121 Z2096 121),(R u64 Z3162 64)⟩,⟨Z405,(R Z1362 u28 28),(R u112 Z2411 112),Z3577⟩,⟨Z592,Z1585,(R u120 Z2679 120),Z3948⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,(R u121 Z2936 121),Z4079⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1170 85),Z2196,(R Z3260 u128 128)⟩,⟨Z475,(R u85 Z1475 85),(R u112 Z2463 112),Z3668⟩,⟨(R Z665 u69 69),Z1634,(R u101 (R u85 Z2745 85) 101),Z3983⟩,⟨(R u114 Z929 114),(R u101 Z1891 101),(R u121 Z2973 121),Z4104⟩⟩,⟨⟨Z177,(R u120 Z1224 120),(R u44 Z2238 44),Z3337⟩,⟨Z504,Z1519,(R u114 Z2588 114),Z3835⟩,⟨Z723,(R u101 (R u65 Z1703 65) 101),(R u120 Z2837 120),Z4024⟩,⟨(R Z983 u81 81),(R u101 Z1940 101),(R u57 Z3012 57),Z4132⟩⟩,⟨⟨(R Z294 u69 69),(R Z1309 u28 28),(R u112 Z2359 112),Z3495⟩,⟨Z545,Z1546,Z2641,Z3920⟩,⟨Z785,Z1773,(R (R u120 Z2907 120) u128 128),Z4052⟩,⟨(R Z1039 u92 92),(R u112 Z2042 112),(R u64 (R u44 Z3069 44) 64),(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1110 85),(R u121 Z2109 121),(R Z3205 u128 128)⟩,⟨(R u65 Z441 65),(R Z1366 u28 28),(R u112 Z2415 112),Z3614⟩,⟨(R Z613 u108 108),Z1589,(R u120 (R u114 Z2685 114) 120),Z3958⟩,⟨Z894,Z1845,(R u121 Z2940 121),Z4083⟩⟩,⟨⟨Z139,Z1187,(R Z2218 u108 108),(R u64 Z3265 64)⟩,⟨Z488,(R u85 Z1487 85),(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3716⟩,⟨(R Z670 u69 69),(R (R Z1654 u92 92) u128 128),(R u120 (R u114 Z2790 114) 120),Z3993⟩,⟨Z943,(R u101 Z1896 101),(R u121 (R u114 Z2977 114) 121),Z4113⟩⟩,⟨⟨Z183,Z1229,(R u101 Z2307 101),Z3347⟩,⟨Z508,Z1532,(R u114 Z2592 114),Z3874⟩,⟨Z747,Z1749,(R u120 Z2841 120),Z4033⟩,⟨Z1001,(R u101 Z1985 101),(R u121 Z3026 121),Z4153⟩⟩,⟨⟨Z308,Z1313,(R u112 Z2368 112),Z3512⟩,⟨Z551,Z1553,Z2645,Z3926⟩,⟨(R u112 Z807 112),Z1796,(R (R u120 Z2911 120) u128 128),Z4062⟩,⟨(R u85 Z1060 85),(R u112 Z2048 112),(R (R Z3102 u92 92) u108 108),(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1073 85),(R u120 (R u112 Z2054 112) 120),(R u121 Z3132 121)⟩,⟨(R Z347 u69 69),(R Z1335 u92 92),Z2374,Z3563⟩,⟨Z559,Z1565,Z2657,Z3933⟩,⟨(R u112 Z816 112),Z1801,(R u57 Z2929 57),Z4067⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1157 85),(R Z2164 u108 108),(R Z3210 u128 128)⟩,⟨Z459,(R Z1388 u92 92),Z2421,Z3620⟩,⟨Z618,Z1598,(R u120 Z2690 120),Z3968⟩,⟨Z921,Z1867,(R u121 Z2945 121),Z4097⟩⟩,⟨⟨Z158,Z1216,(R u44 Z2225 44),Z3318⟩,⟨Z497,Z1507,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3784⟩,⟨Z698,Z1659,(R u120 Z2795 120),Z4011⟩,⟨Z967,(R u101 Z1932 101),(R u121 Z2982 121),Z4122⟩⟩,⟨⟨Z189,(R u57 Z1248 57),(R u101 Z2320 101),Z3437⟩,⟨Z522,Z1539,Z2618,Z3886⟩,⟨Z772,(R u114 Z1754 114),Z2858,Z4039⟩,⟨(R Z1015 u28 28),(R u101 Z1997 101),(R u121 Z3037 121),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1081 21),Z2064,(R u121 Z3144 121)⟩,⟨Z401,Z1339,Z2401,Z3570⟩,⟨Z564,Z1582,(R u114 Z2676 114),Z3939⟩,⟨(R u112 Z823 112),Z1813,(R u121 Z2933 121),Z4076⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1167 85),Z2168,Z3257⟩,⟨Z470,(R Z1392 u92 92),Z2427,Z3654⟩,⟨Z648,Z1605,(R u37 (R u21 Z2710 21) 37),Z3979⟩,⟨(R u114 Z925 114),(R u37 (R Z1888 u5 5) 37),(R u57 Z2952 57),Z4101⟩⟩,⟨⟨Z174,(R u120 Z1221 120),(R u44 Z2232 44),Z3327⟩,⟨Z501,Z1516,(R u114 Z2580 114),Z3810⟩,⟨Z711,(R u37 (R u1 Z1678 1) 37),Z2799,Z4021⟩,⟨Z971,(R u101 Z1937 101),(R u57 Z3002 57),Z4128⟩⟩,⟨⟨Z262,(R u121 Z1274 121),Z2348,Z3465⟩,⟨Z542,Z1543,Z2627,Z3916⟩,⟨Z779,(R u114 Z1758 114),(R u120 Z2895 120),Z4048⟩,⟨(R Z1036 u92 92),Z2009,(R u121 Z3041 121),(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1107 85),(R u121 Z2100 121),Z3183⟩,⟨Z429,(R Z1363 u28 28),(R u112 Z2412 112),Z3578⟩,⟨Z593,Z1586,(R u120 Z2680 120),Z3950⟩,⟨(R u21 (R u1 Z847 1) 21),Z1818,(R u121 Z2937 121),Z4080⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1171 85),Z2214,(R Z3261 u128 128)⟩,⟨Z476,(R u85 Z1478 85),(R u112 Z2465 112),Z3708⟩,⟨(R Z666 u69 69),Z1635,(R u101 (R u85 Z2746 85) 101),Z3985⟩,⟨(R Z930 u81 81),(R u101 Z1892 101),(R u121 (R u114 Z2974 114) 121),Z4109⟩⟩,⟨⟨Z180,(R u120 Z1226 120),(R u44 Z2239 44),Z3339⟩,⟨Z505,Z1527,(R u114 Z2589 114),Z3854⟩,⟨Z724,(R u101 (R u65 Z1704 65) 101),(R u120 Z2838 120),Z4029⟩,⟨(R Z985 u81 81),(R u101 Z1941 101),(R u57 Z3013 57),Z4149⟩⟩,⟨⟨(R Z297 u69 69),(R Z1310 u28 28),Z2361,Z3508⟩,⟨Z546,Z1547,Z2642,Z3922⟩,⟨Z789,Z1774,(R u120 Z2908 120),Z4054⟩,⟨(R Z1040 u92 92),(R u120 Z2043 120),(R (R Z3099 u108 108) u128 128),(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1111 85),Z2112,(R Z3206 u128 128)⟩,⟨(R u65 Z443 65),Z1379,(R u112 Z2416 112),Z3615⟩,⟨(R (R Z614 u92 92) u108 108),Z1591,(R u120 (R u114 Z2686 114) 120),Z3960⟩,⟨Z897,Z1848,(R u121 Z2941 121),Z4084⟩⟩,⟨⟨Z141,Z1193,(R Z2219 u108 108),(R u64 Z3268 64)⟩,⟨Z489,(R u85 Z1488 85),(R u112 (R Z2483 u108 108) 112),Z3722⟩,⟨Z671,(R (R Z1655 u92 92) u128 128),(R u120 (R u114 Z2791 114) 120),Z3995⟩,⟨Z944,(R u101 Z1898 101),(R u121 Z2978 121),Z4114⟩⟩,⟨⟨Z184,Z1235,(R u101 Z2310 101),Z3401⟩,⟨Z510,Z1533,(R u114 Z2593 114),Z3875⟩,⟨Z749,(R u114 Z1750 114),(R u120 Z2842 120),Z4035⟩,⟨(R Z1010 u28 28),(R u101 Z1986 101),(R u121 Z3027 121),Z4156⟩⟩,⟨⟨Z309,(R Z1314 u28 28),(R u112 Z2369 112),Z3515⟩,⟨Z554,Z1558,Z2646,Z3927⟩,⟨Z809,Z1797,(R u57 Z2918 57),Z4063⟩,⟨(R u85 Z1062 85),(R u120 Z2049 120),(R (R (R Z3103 u92 92) u108 108) u128 128),(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u112 Z2055 112),(R u121 Z3137 121)⟩,⟨(R Z350 u69 69),(R Z1336 u92 92),Z2375,Z3564⟩,⟨Z560,Z1572,Z2667,Z3935⟩,⟨(R u112 Z819 112),Z1808,(R u121 Z2930 121),Z4068⟩⟩,⟨⟨Z87,(R u85 Z1158 85),(R Z2165 u108 108),Z3211⟩,⟨Z460,(R Z1389 u92 92),Z2424,Z3632⟩,⟨Z619,Z1599,(R u120 Z2691 120),Z3970⟩,⟨(R u114 Z922 114),(R Z1868 u108 108),Z2946,Z4098⟩⟩,⟨⟨Z160,(R u120 Z1217 120),(R u44 Z2226 44),Z3321⟩,⟨Z498,Z1512,Z2488,Z3786⟩,⟨Z700,(R u37 (R u1 Z1666 1) 37),(R u114 Z2796 114),Z4013⟩,⟨Z968,(R u101 Z1933 101),Z2999,Z4123⟩⟩,⟨⟨Z190,(R u121 Z1265 121),(R u101 Z2322 101),Z3452⟩,⟨Z531,Z1540,Z2619,Z3898⟩,⟨Z775,(R u114 Z1755 114),(R u120 Z2888 120),Z4040⟩,⟨Z1027,(R u101 Z1998 101),(R u121 Z3038 121),Z4166⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1103 85),(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨Z403,(R Z1340 u92 92),Z2402,Z3572⟩,⟨Z565,Z1583,(R u114 Z2677 114),Z3941⟩,⟨Z824,Z1814,(R u121 Z2934 121),Z4077⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),(R Z2169 u108 108),(R Z3258 u128 128)⟩,⟨Z471,Z1393,Z2428,Z3660⟩,⟨Z651,Z1606,(R u101 (R u85 Z2736 85) 101),Z3980⟩,⟨(R u114 Z927 114),(R u101 Z1889 101),(R u57 Z2953 57),Z4102⟩⟩,⟨⟨Z175,Z1222,(R u44 Z2233 44),Z3328⟩,⟨Z502,Z1517,(R u114 Z2583 114),Z3830⟩,⟨Z719,(R u101 (R u65 Z1692 65) 101),Z2806,Z4022⟩,⟨Z980,(R u101 Z1938 101),(R u57 Z3003 57),Z4130⟩⟩,⟨⟨Z289,(R u121 Z1277 121),(R u112 Z2356 112),Z3467⟩,⟨Z543,Z1544,Z2630,Z3917⟩,⟨Z780,Z1760,(R u120 Z2904 120),Z4049⟩,⟨(R Z1037 u92 92),Z2011,Z3052,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1108 85),(R u121 Z2102 121),Z3192⟩,⟨(R u65 Z434 65),(R Z1364 u28 28),(R u112 Z2413 112),Z3579⟩,⟨Z596,Z1587,Z2683,Z3951⟩,⟨(R u21 (R u1 Z849 1) 21),(R u44 Z1820 44),(R u121 Z2938 121),Z4081⟩⟩,⟨⟨(R u65 Z129 65),Z1180,Z2216,(R Z3262 u128 128)⟩,⟨Z477,(R u85 Z1481 85),(R u112 Z2470 112),Z3713⟩,⟨(R Z668 u69 69),Z1640,Z2753,Z3987⟩,⟨Z936,(R u101 Z1894 101),(R u121 Z2975 121),Z4111⟩⟩,⟨⟨Z181,(R u120 Z1227 120),(R u44 Z2243 44),Z3341⟩,⟨Z506,Z1529,(R u114 Z2590 114),Z3861⟩,⟨Z730,Z1712,(R u120 Z2839 120),Z4031⟩,⟨(R Z988 u81 81),Z1957,(R u57 Z3014 57),Z4151⟩⟩,⟨⟨(R Z298 u69 69),(R Z1311 u28 28),(R u112 Z2366 112),Z3509⟩,⟨Z547,Z1550,Z2643,Z3923⟩,⟨Z791,Z1775,(R (R u120 Z2909 120) u128 128),Z4055⟩,⟨(R Z1041 u92 92),(R u120 (R u112 Z2045 112) 120),(R (R Z3100 u92 92) u128 128),(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1112 85),Z2117,(R Z3207 u128 128)⟩,⟨(R u65 Z447 65),Z1384,(R u112 Z2417 112),Z3616⟩,⟨(R (R Z615 u92 92) u108 108),Z1592,(R u114 Z2687 114),Z3961⟩,⟨(R Z906 u50 50),Z1851,(R u121 Z2942 121),Z4090⟩⟩,⟨⟨Z148,Z1199,(R Z2220 u108 108),(R u64 Z3271 64)⟩,⟨Z492,(R u85 Z1490 85),(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3724⟩,⟨Z677,(R Z1656 u128 128),(R u120 (R u114 Z2792 114) 120),Z3997⟩,⟨Z945,(R u101 Z1901 101),(R u121 Z2979 121),Z4117⟩⟩,⟨⟨Z185,(R u57 Z1239 57),(R u101 Z2311 101),Z3432⟩,⟨Z511,Z1536,Z2594,Z3876⟩,⟨Z751,Z1751,Z2849,Z4036⟩,⟨(R Z1011 u28 28),(R u101 Z1987 101),(R u121 Z3028 121),Z4157⟩⟩,⟨⟨Z336,Z1331,(R u112 Z2370 112),Z3517⟩,⟨Z556,Z1559,Z2647,Z3928⟩,⟨(R u112 Z810 112),Z1798,(R u57 Z2922 57),Z4064⟩,⟨(R u85 Z1064 85),Z2050,(R (R (R Z3104 u92 92) u108 108) u128 128),(R u85 Z1064 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
