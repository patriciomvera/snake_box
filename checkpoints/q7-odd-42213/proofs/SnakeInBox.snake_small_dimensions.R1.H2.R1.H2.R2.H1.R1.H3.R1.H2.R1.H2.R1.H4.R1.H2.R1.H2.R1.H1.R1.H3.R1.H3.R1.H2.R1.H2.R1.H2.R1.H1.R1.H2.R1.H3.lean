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
private def s2604342 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3342685) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10805813393) (lf 112713432342661) (lf 131407277777063)) (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (lf 1532079) (lf 14027432133) (lf 9372022478413690945710)) (node (node (lf 117110136283269) (lf 139650057355316) (lf 117110136283269) (lf 117110136283269)) (lf 134702322458773) (lf 119311441649815) (lf 17114800375)) (node (node (lf 837756402579759250) (lf 16912449643) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 14832738461) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (lf 12148088997) (lf 127007486189767) (lf 15638257865)) (node (node (lf 113810124955783) (lf 109961766567966) (lf 113810124955783) (lf 113810124955783)) (lf 15906349229) (lf 16040845519) (lf 1007715)) (node (node (lf 84022336846697872777953286) (lf 116561118134336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855784546461073558) (lf 14564384981) (lf 1121531563521933528)) (node (lf 8117414157133615939724) (lf 1564735) (lf 14967038111) (lf 3440927))) (node (node (node (lf 7305658333200028598407) (lf 100065222246416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005875364007) (lf 99135164195684672269221896) (lf 15638012073)) (node (node (lf 7674638256168252833928) (lf 14362001443) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 14027399313) (lf 2056371)) (node (node (lf 118209782145159) (lf 1925187) (lf 118209782145159) (lf 118209782145159)) (lf 4362510377) (lf 16711885001) (lf 139105067180253)) (node (lf 105014031999119) (lf 140200551833759) (lf 14832771233) (lf 3522871))) (node (node (node (lf 84122371432581) (lf 105563317338136) (lf 84122371432581) (lf 84122371432581)) (lf 97318121824393) (lf 12175328519692063703106) (lf 15906480301)) (node (node (lf 46732801122309) (lf 15771959336) (lf 46732801122309) (lf 46732801122309)) (lf 1466419) (lf 102762974726246480931749908) (lf 16980549845)) (node (node (lf 119307280490633) (lf 117661971955796) (lf 119307280490633) (lf 119307280490633)) (lf 16845873339) (lf 9224371956933029675162) (lf 1148555360443678910)) (node (lf 35736342732817) (lf 106115489988768) (lf 1099008067021586628) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (lf 12953329809) (lf 14295867589) (lf 9076870068535266394278)) (node (node (lf 774704907479523460) (lf 117658213859356) (lf 774704907479523460) (lf 774704907479523460)) (lf 1417261) (lf 15906480325) (lf 16040927409)) (node (node (lf 7822230218758660702340) (lf 109963377180726) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1098977826827436180) (lf 9076770979996205891734) (lf 17114783975)) (node (node (lf 981886983952621714) (lf 138555109113976) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557138589) (lf 1826911) (lf 3522835))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (lf 12148056197) (lf 127007083520135) (lf 15638257833)) (node (node (lf 44531361898505) (lf 10604077086) (lf 44531361898505) (lf 44531361898505)) (lf 11879702695) (lf 44535523123217) (lf 111830139851395718072385586)) (node (node (lf 87421443301511) (lf 15772155968) (lf 87421443301511) (lf 87421443301511)) (lf 1107989974220062870) (lf 14564384969) (lf 8523849851)) (node (lf 52229017165847) (lf 140200686117051) (lf 140202699612375) (lf 3375401))) (node (node (node (lf 40133852209159) (lf 109960827043856) (lf 40133852209159) (lf 40133852209159)) (lf 1035923583082487942) (lf 99135754527527676485861384) (lf 876643)) (node (node (lf 10134659219) (lf 16912449571) (lf 10134659219) (lf 10134659219)) (lf 12953460911) (lf 14430150867) (lf 9224480056518695862450)) (node (node (lf 7896026205551422750854) (lf 16912449603) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8120606761) (lf 9150562459341049888920) (lf 1139548161054703804)) (node (lf 8191210140627843104918) (lf 9371806279240076607646) (lf 122060556337312) (lf 3178821))) (node (node (node (lf 92919001391241) (lf 116558433779736) (lf 92919001391241) (lf 92919001391241)) (lf 128104447385737) (lf 1925325) (lf 1957999)) (node (node (lf 99516339626131) (lf 100067638165556) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 9003002018649834406036) (lf 16443416757)) (node (node (lf 972861642219094152) (lf 138552693194836) (lf 972861642219094152) (lf 972861642219094152)) (lf 16845856923) (lf 68725718556749) (lf 9408965512754617893054)) (node (lf 88521357631633) (lf 680003) (lf 1099008066618687652) (lf 3424597)))) (node (node (node (node (lf 1089541) (lf 3506535) (lf 1089541) (lf 1089541)) (lf 811043) (lf 7822338331541218279556) (lf 9076870067985174806694)) (node (node (lf 1171471) (lf 136349911810076) (lf 1171471) (lf 1171471)) (lf 11879686309) (lf 8707854109071898083468) (lf 1071986469257216176)) (node (node (lf 47830433718291) (lf 12214689846) (lf 47830433718291) (lf 47830433718291)) (lf 4228309031) (lf 48934106603593) (lf 16577781943)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 52232641437727) (lf 3424537))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (lf 56628540137479) (lf 8486466157489772093634) (lf 2040041)) (node (node (lf 114910844559501) (lf 139648580960286) (lf 114910844559501) (lf 114910844559501)) (lf 12819226791) (lf 14027448521) (lf 2007251)) (node (node (lf 118207768879239) (lf 13422362691) (lf 118207768879239) (lf 118207768879239)) (lf 3691421721) (lf 119311441666201) (lf 16980598971)) (node (lf 86441664234464075638292494) (lf 106115691307167) (lf 9371950412022486253726) (lf 3506473))) (node (node (node (lf 40133852274697) (lf 138548129792016) (lf 40133852274697) (lf 40133852274697)) (lf 3288670245) (lf 114912455598217) (lf 1925347)) (node (node (lf 14161207443) (lf 105564391079976) (lf 14161207443) (lf 14161207443)) (lf 11879686313) (lf 14430134419) (lf 8389566549)) (node (node (lf 84628054144109948558278664) (lf 116561655005256) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 8120705049) (lf 6376087579) (lf 1139544861982818492)) (node (lf 18144022470681) (lf 106115691421873) (lf 13060772241828601151522) (lf 3457353))) (node (node (node (lf 7379454313395251101828) (lf 15771828248) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560081976655523119240) (lf 1794243) (lf 16040911055)) (node (node (lf 99516339658901) (lf 109963242962996) (lf 99516339658901) (lf 99516339658901)) (lf 12550856883) (lf 1761367) (lf 8121147479)) (node (node (lf 32437673631771) (lf 138552827412566) (lf 32437673631771) (lf 32437673631771)) (lf 35738221977629) (lf 14832853205) (lf 8389599297)) (node (lf 106113677910169) (lf 1728707) (lf 57731273482279) (lf 3408215)))) (node (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (lf 99517413531813) (lf 47833655336967) (lf 57731273269289)) (node (node (lf 113809185431687) (lf 98966650126366) (lf 113809185431687) (lf 113809185431687)) (lf 12684992677) (lf 16040730831) (lf 958563)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 48934106505241) (lf 136905775456473)) (node (lf 121506840682645) (lf 139100905906333) (lf 17114587355) (lf 3162395))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (lf 100616656707719) (lf 8486466157489704943750) (lf 16712016041)) (node (node (lf 7674566190327676371080) (lf 12885426211) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 14027432137) (lf 2023635)) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (lf 8120705079) (lf 14564368537) (lf 9372081034554964132026)) (node (lf 122606352326811) (lf 140200551866551) (lf 14967054497) (lf 3391797))) (node (node (node (lf 92918464454791) (lf 10200834072) (lf 92918464454791) (lf 92918464454791)) (lf 89464347790445215167578120) (lf 8560262138234951729288) (lf 1941709)) (node (node (lf 29139004497941) (lf 116559507521576) (lf 29139004497941) (lf 29139004497941)) (lf 12953460905) (lf 102762974726248130400632900) (lf 2040053)) (node (node (lf 88520954929289) (lf 15772221512) (lf 88520954929289) (lf 88520954929289)) (lf 94905178124558541550665754) (lf 16846135515) (lf 8523604031)) (node (lf 35736342749209) (lf 869299194305052832) (lf 15906709701) (lf 3244363))) (node (node (node (lf 24740957921293) (lf 86871887822876) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609442) (lf 6241787981) (lf 16040714415)) (node (node (lf 117110136316053) (lf 12080472116) (lf 117110136316053) (lf 117110136316053)) (lf 93091568025196665124454420) (lf 103367511405016791359471638) (lf 8523800631)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 68723570745373) (lf 14832804045) (lf 3227907)) (node (lf 12953329823) (lf 46734143692805) (lf 108203214782563847118798886) (lf 3539287))))) (node (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (lf 12953329821) (lf 14295834821) (lf 128108608413863)) (node (node (lf 112710479126669) (lf 13087506460) (lf 112710479126669) (lf 112710479126669)) (lf 1925295) (lf 14832771277) (lf 16040960209)) (node (node (lf 6641530511650192507012) (lf 105565330604086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846776247694688404) (lf 9076798002144061571270) (lf 16712130791)) (node (node (lf 981871590655615122) (lf 16913358972) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021045) (lf 16980353181) (lf 3383707))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (lf 11342749829) (lf 113812943986823) (lf 15638257833)) (node (node (lf 113811198828687) (lf 116558836432926) (lf 113811198828687) (lf 113811198828687)) (lf 15906218125) (lf 16040714383) (lf 811091)) (node (node (lf 87421443301523) (lf 117660629778496) (lf 87421443301523) (lf 87421443301523)) (lf 1107989974220161190) (lf 119311441764553) (lf 136905708339416)) (node (lf 8117414157133615890572) (lf 69823216672799) (lf 17114587343) (lf 3522847))) (node (node (node (lf 1122313) (lf 105562780467216) (lf 1122313) (lf 1122313)) (lf 127005875298439) (lf 99135754491495030974873608) (lf 136904835670185)) (node (node (lf 1543675923) (lf 15435874339) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 1712273) (lf 1859795)) (node (node (lf 6715326495144419672198) (lf 1925315) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4362510361) (lf 14564270233) (lf 139105067180221)) (node (lf 122608365592727) (lf 140200551768223) (lf 14564335777) (lf 3440955))) (node (node (node (lf 92919001325701) (lf 10201096216) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289447) (lf 1695949) (lf 16980484301)) (node (node (lf 86321931657363) (lf 136350717116456) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 102762974726248130400518164) (lf 16980549813)) (node (node (lf 720660063086346376) (lf 126458065109076) (lf 720660063086346376) (lf 720660063086346376)) (lf 12819325107) (lf 1810525) (lf 1148555360443547838)) (node (lf 35736342700049) (lf 1597507) (lf 1099008067021586596) (lf 3342673)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (lf 7084274890716363292816) (lf 117111747289221) (lf 8781695141208057757862)) (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288702989) (lf 13758931085) (lf 15906709713)) (node (node (lf 7822230220957683957892) (lf 116560447045686) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9002857884217955877012) (lf 9076798002144061472918) (lf 17114783959)) (node (node (lf 1286173) (lf 139654620758136) (lf 1286173) (lf 1286173)) (lf 139101174472885) (lf 69825364451415) (lf 3211543))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (lf 810742502202318980) (lf 127008023109831) (lf 136904835915977)) (node (node (lf 44532435656713) (lf 15771877406) (lf 44532435656713) (lf 44532435656713)) (lf 12819243183) (lf 44535388905489) (lf 2023669)) (node (node (lf 100615985504407) (lf 136352327729216) (lf 100615985504407) (lf 100615985504407)) (lf 9076653868811560468630) (lf 16711885015) (lf 8523833435)) (node (lf 17044242358287) (lf 106115691372719) (lf 140202699612319) (lf 3408169))) (node (node (node (lf 13745036271621) (lf 116557896908816) (lf 13745036271621) (lf 13745036271621)) (lf 1035927981531652230) (lf 114912455614661) (lf 1007723)) (node (node (lf 10403094675) (lf 17046683683) (lf 10403094675) (lf 10403094675)) (lf 11879702673) (lf 14698586323) (lf 2007157)) (node (node (lf 1253401) (lf 16913031292) (lf 1253401) (lf 1253401)) (lf 8120606745) (lf 1794139) (lf 1139548161054572732)) (node (lf 8191210140627843104910) (lf 1581121) (lf 122060287901856) (lf 3375433))) (node (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 128104984289417) (lf 1695939) (lf 69826438291535)) (node (node (lf 117108525670547) (lf 105565196386356) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 9002984002601856041108) (lf 2023543)) (node (node (lf 972865490711134344) (lf 139652204838996) (lf 972865490711134344) (lf 972865490711134344)) (lf 9224227824150620029082) (lf 51132995575837) (lf 8523849849)) (node (lf 106113677910173) (lf 811075) (lf 1099008067021340836) (lf 3473749)))) (node (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 1630279) (lf 1908841)) (node (node (lf 17043571204103) (lf 138548935098396) (lf 17043571204103) (lf 17043571204103)) (lf 12685025453) (lf 6375989319) (lf 130857723101360)) (node (node (lf 30238650343447) (lf 15772074038) (lf 30238650343447) (lf 30238650343447)) (lf 34638307581975) (lf 66526426882133) (lf 16577650871)) (node (lf 85837127663781805736230924) (lf 103915996946589) (lf 69825364418591) (lf 3473689))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (lf 100617059377319) (lf 7896134315035445444742) (lf 1908937)) (node (node (lf 97317584773257) (lf 11274616867) (lf 97317584773257) (lf 97317584773257)) (lf 11745419407) (lf 1712335) (lf 2007219)) (node (node (lf 118209782161559) (lf 13423370312) (lf 118209782161559) (lf 118209782161559)) (lf 8120623157) (lf 136903762043033) (lf 17114816731)) (node (lf 86441664369572614550798358) (lf 140200686117039) (lf 14967087321) (lf 3162411))) (node (node (node (lf 40134926082057) (lf 139647641436176) (lf 40134926082057) (lf 40134926082057)) (lf 3288670217) (lf 8560262142083443769540) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 11274838056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 8043744303020015894674) (lf 8389566517)) (node (node (lf 88520954929301) (lf 117661166649416) (lf 88520954929301) (lf 88520954929301)) (lf 8120508441) (lf 104576584825608357357961242) (lf 2089087)) (node (lf 18144022470673) (lf 106115691421857) (lf 1892579) (lf 3490121))) (node (node (node (lf 7379454317793297612932) (lf 136349643374616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1044928033423917192) (lf 1925339) (lf 16040911023)) (node (node (lf 117108525703317) (lf 116560312827956) (lf 117108525703317) (lf 117108525703317)) (lf 12282388627) (lf 103367511432038939215151174) (lf 8121147447)) (node (node (lf 50029859676187) (lf 139652339056726) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311925) (lf 16980353243) (lf 3162371)) (node (lf 10805829785) (lf 1859779) (lf 61029942616103) (lf 3424599)))) (node (node (node (node (lf 11074117765) (lf 3506547) (lf 11074117765) (lf 11074117765)) (lf 95119098552453) (lf 56630687948871) (lf 66527500509225)) (node (node (lf 96217938927759) (lf 100066161770526) (lf 96217938927759) (lf 96217938927759)) (lf 11611185293) (lf 14966972615) (lf 958547)) (node (node (lf 47830836371475) (lf 12885450816) (lf 47830836371475) (lf 47830836371475)) (lf 135802505322663) (lf 66526426882073) (lf 1121531563521933528)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 14967070879) (lf 3375389))) (node (node (node (lf 11208417415) (lf 86871082516496) (lf 11208417415) (lf 11208417415)) (lf 127005875314855) (lf 1646665) (lf 15638012073)) (node (node (lf 7674638247921714299016) (lf 1597475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 1712333) (lf 2023603)) (node (node (lf 100615985488007) (lf 14362894422) (lf 100615985488007) (lf 100615985488007)) (lf 3691323417) (lf 136903762026697) (lf 2072701)) (node (lf 105014166282391) (lf 140200551866527) (lf 14966988961) (lf 3506485))) (node (node (node (lf 92919001325703) (lf 92369177608216) (lf 92919001325703) (lf 92919001325703)) (lf 97318121824421) (lf 8560262142083443769480) (lf 1941677)) (node (node (lf 46731190542357) (lf 117659019165736) (lf 46731190542357) (lf 46731190542357)) (lf 11879653521) (lf 102762089264516544363790356) (lf 16712114389)) (node (node (lf 119307280507017) (lf 136352864600136) (lf 119307280507017) (lf 119307280507017)) (lf 12819341499) (lf 14832853147) (lf 115457101795695841518534718)) (node (lf 35736342749201) (lf 106115624304816) (lf 15906709669) (lf 3260747))) (node (node (node (lf 42333143965709) (lf 92369446043676) (lf 42333143965709) (lf 42333143965709)) (lf 1433773) (lf 6241755205) (lf 140203773452495)) (node (node (lf 99516339626117) (lf 15772057652) (lf 99516339626117) (lf 99516339626117)) (lf 103915996995733) (lf 103367511432038939215052822) (lf 7986798679)) (node (node (lf 120407194837147) (lf 139653412798566) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187765) (lf 16980353237) (lf 3252619)) (node (lf 88521223381137) (lf 11953832472922519257092) (lf 108203214755541699262988326) (lf 3440987))))) (node (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (lf 10805780625) (lf 117111478853765) (lf 131407143297191)) (node (node (lf 112711552868493) (lf 109961632350236) (lf 112711552868493) (lf 112711552868493)) (lf 1925307) (lf 15906513101) (lf 16040960177)) (node (node (lf 7822122132367603810436) (lf 12214362166) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1098981675319574692) (lf 8191327264458147414166) (lf 16712130775)) (node (node (lf 981886983952629915) (lf 17046683755) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021021) (lf 139103053717661) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499013) (lf 127008023060679) (lf 16712016103)) (node (node (lf 927837190414786694) (lf 117658348077086) (lf 927837190414786694) (lf 927837190414786694)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 811059)) (node (node (lf 100615582834835) (lf 126456722931776) (lf 100615582834835) (lf 100615582834835)) (lf 1107989974220161174) (lf 136903762043093) (lf 136905574121688)) (node (lf 1302559) (lf 106115691405495) (lf 14966972575) (lf 3326241))) (node (node (node (lf 13745036271623) (lf 9664225296) (lf 13745036271623) (lf 13745036271623)) (lf 819750800968704134) (lf 99135754527523827993837576) (lf 893035)) (node (node (lf 1812127763) (lf 1925155) (lf 1812127763) (lf 1812127763)) (lf 11879702697) (lf 5839167571) (lf 1859763)) (node (node (lf 7895918115861830975622) (lf 16643981379) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8120705077) (lf 16711884953) (lf 139104127525053)) (node (lf 7010483411371519295630) (lf 7084410014100092207262) (lf 122060556402896) (lf 3350935))) (node (node (node (lf 110511187370117) (lf 13087473688) (lf 110511187370117) (lf 110511187370117)) (lf 128104447402121) (lf 1679555) (lf 16980484269)) (node (node (lf 99516071190675) (lf 138549740404776) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 9003002018649834406084) (lf 2007253)) (node (node (lf 7969714099905612644488) (lf 15772319828) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819325083) (lf 68725718605909) (lf 1148555359906676926)) (node (lf 10625612834976674545680) (lf 565315) (lf 1062977070576468132) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (lf 319523) (lf 13758931077) (lf 9076843046387410583718)) (node (node (lf 918828892453732493) (lf 10469859356) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315267629) (lf 15906611405) (lf 130857723298000)) (node (node (lf 7822230220957885309060) (lf 117659958689846) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1098981675319459988) (lf 9076798001593970114710) (lf 17114783927)) (node (node (lf 51129237069845) (lf 139654889193596) (lf 51129237069845) (lf 51129237069845)) (lf 106115557073053) (lf 52232909938719) (lf 3375385))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 118211393151111) (lf 136904835915945)) (node (node (lf 82209907429036952849072136) (lf 136350046027806) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702671) (lf 1513254010252525584) (lf 2056437)) (node (node (lf 118208171548823) (lf 138551351017536) (lf 118208171548823) (lf 118208171548823)) (lf 4362526773) (lf 14564384921) (lf 17114833147)) (node (lf 34636696870935) (lf 106115691372703) (lf 140202699579599) (lf 3424553))) (node (node (node (lf 40133852209157) (lf 117657408552976) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 114912455614601) (lf 1941739)) (node (node (lf 14161191059) (lf 98967321215016) (lf 14161191059) (lf 14161191059)) (lf 106114751766697) (lf 14295916691) (lf 8389599349)) (node (node (lf 1677910025) (lf 17046683715) (lf 1677910025) (lf 1677910025)) (lf 4362412057) (lf 6376104027) (lf 1139548160517701820)) (node (lf 8191210140627843072142) (lf 532541) (lf 120960776274080) (lf 3408201))) (node (node (node (lf 6198790635083801870468) (lf 126454038577176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 792726454291169416) (lf 1794255) (lf 69826438291503)) (node (node (lf 117110136283283) (lf 12080144436) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 9003002017000365523092) (lf 8523817079)) (node (node (lf 972865490711117960) (lf 15772336214) (lf 972865490711117960) (lf 972865490711117960)) (lf 1548349) (lf 68725718556701) (lf 8523849793)) (node (lf 10805829789) (lf 1614019) (lf 1892455) (lf 3539285)))) (node (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 29139809902597) (lf 47834058006599) (lf 66527500755017)) (node (node (lf 25840603766799) (lf 139648446742556) (lf 25840603766799) (lf 25840603766799)) (lf 11879686285) (lf 14027448519) (lf 130857454665904)) (node (node (lf 47830836387863) (lf 136351656640566) (lf 47830836387863) (lf 47830836387863)) (lf 93696104730988573316399126) (lf 48934106603545) (lf 2039929)) (node (lf 88521223397525) (lf 139100905971885) (lf 12913288357382577569822) (lf 3490073))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (lf 96218610196615) (lf 8486430125394151096454) (lf 1908905)) (node (node (lf 114909770817673) (lf 12080021539) (lf 114909770817673) (lf 114909770817673)) (lf 16040452263) (lf 14027448465) (lf 2056439)) (node (node (lf 100615985488019) (lf 14227767363) (lf 100615985488019) (lf 100615985488019)) (lf 4362526761) (lf 14564368585) (lf 17114816699)) (node (lf 86441664369572614550765582) (lf 140200686117023) (lf 14967087265) (lf 3244331))) (node (node (node (lf 79790579942186610048679940) (lf 85772107743256) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7046832169) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 1220629) (lf 13087604776) (lf 1220629) (lf 1220629)) (lf 12953460909) (lf 1744981) (lf 7852433461)) (node (node (lf 84122774184073) (lf 126457259802696) (lf 84122774184073) (lf 84122774184073)) (lf 1531963) (lf 14967087323) (lf 8523735135)) (node (lf 35736342749213) (lf 106115691323553) (lf 15638225061) (lf 3162443))) (node (node (node (lf 1155085) (lf 138548666662936) (lf 1155085) (lf 1155085)) (lf 1044931881915957384) (lf 1053962173398220994) (lf 17114718415)) (node (node (lf 99516071190661) (lf 117659824472116) (lf 99516071190661) (lf 99516071190661)) (lf 1482805) (lf 103366625961301253300994070) (lf 8523800679)) (node (node (lf 10404369013426366930962) (lf 15435915366) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311901) (lf 14832853149) (lf 3187075)) (node (lf 106113677910161) (lf 1613893) (lf 61029808365607) (lf 3473751)))) (node (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (lf 11611218085) (lf 56630687883271) (lf 1908967)) (node (node (lf 113810124972175) (lf 105563719991326) (lf 113810124972175) (lf 113810124972175)) (lf 15906218149) (lf 16040714439) (lf 958515)) (node (node (lf 47830836371463) (lf 13087801408) (lf 47830836371463) (lf 47830836371463)) (lf 135802505322647) (lf 48933972287513) (lf 136905708437736)) (node (lf 8117288054694580748428) (lf 9298023808194401632412) (lf 14967038159) (lf 3440925))) (node (node (node (lf 13355901063) (lf 92368640737296) (lf 13355901063) (lf 13355901063)) (lf 127004935774343) (lf 57729259970569) (lf 16712016073)) (node (node (lf 7674638256168252850316) (lf 13422362659) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 14027432081) (lf 2056419)) (node (node (lf 118208171532423) (lf 15435874371) (lf 118208171532423) (lf 118208171532423)) (lf 8120623145) (lf 119311307448473) (lf 8389369917)) (node (lf 87421577519247) (lf 105015642808479) (lf 14832836817) (lf 3522869))) (node (node (node (lf 110511187370119) (lf 98966247473176) (lf 110511187370119) (lf 110511187370119)) (lf 92919941079177) (lf 8560262142083443753096) (lf 16980484301)) (node (node (lf 46732801155093) (lf 126455112319016) (lf 46732801155093) (lf 46732801155093)) (lf 12953460881) (lf 102762974726248130400632852) (lf 16712114357)) (node (node (lf 88520954912905) (lf 138551887888456) (lf 88520954912905) (lf 88520954912905)) (lf 12685107379) (lf 14967070875) (lf 140204310388927)) (node (lf 18143888220177) (lf 106115624304800) (lf 15637979301) (lf 3293515))) (node (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (lf 1532077) (lf 5167947789) (lf 140203773452463)) (node (node (lf 117108525670533) (lf 136351522422836) (lf 117108525670533) (lf 117108525670533)) (lf 103915996881045) (lf 103367511432038389123694614) (lf 7986798647)) (node (node (lf 120409073885339) (lf 16643981419) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 14832803997) (lf 3326211)) (node (lf 106113677893785) (lf 117111747322053) (lf 108203214782563847118569510) (lf 3178845))))) (node (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (lf 12953329817) (lf 13490495621) (lf 9076870068535266394310)) (node (node (lf 112710479093893) (lf 116558702215196) (lf 112710479093893) (lf 112710479093893)) (lf 128655344124076) (lf 14832738501) (lf 16040927441)) (node (node (lf 7822230220957885309074) (lf 13087719478) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1098981675319574676) (lf 9076798002144061571222) (lf 16712130743)) (node (node (lf 981886983818403986) (lf 17047576702) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557138605) (lf 9298154428528259072156) (lf 3440913))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 12148121765) (lf 118210990497927) (lf 15638257865)) (node (node (lf 927837191354310790) (lf 126454441230366) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433647) (lf 1712209) (lf 679987)) (node (node (lf 118207768879251) (lf 12885778496) (lf 118207768879251) (lf 118207768879251)) (lf 1107986125593821334) (lf 119311441764505) (lf 2056315)) (node (lf 34636831121431) (lf 106115691405471) (lf 17114587295) (lf 3178789))) (node (node (node (lf 40133315338247) (lf 13087408144) (lf 40133315338247) (lf 40133315338247)) (lf 1035927981531660455) (lf 99135754527527676485877768) (lf 909419)) (node (node (lf 82814444134824463330082835) (lf 16643981347) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783057) (lf 6107603027) (lf 1728691)) (node (node (lf 7896026205551489900690) (lf 16644595832) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 3557105689) (lf 136903761928345) (lf 1139548161054703836)) (node (lf 8191075032088930599054) (lf 9371810785588751483038) (lf 122060556402848) (lf 3547567))) (node (node (node (lf 110512261111941) (lf 109961363914776) (lf 110512261111941) (lf 110512261111941)) (lf 97318121808009) (lf 1794253) (lf 139104127393965)) (node (node (lf 117108257235091) (lf 139649252048936) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 8117540287063797563540) (lf 2007221)) (node (node (lf 972865490711134356) (lf 136353669906516) (lf 972865490711134356) (lf 972865490711134356)) (lf 16845889723) (lf 51133398294557) (lf 1148553160883421374)) (node (lf 88521357631641) (lf 581699) (lf 1099005867595432100) (lf 3391829)))) (node (node (node (node (lf 106662426886276) (lf 3457383) (lf 106662426886276) (lf 106662426886276)) (lf 417827) (lf 14295801989) (lf 9076870068535266164902)) (node (node (lf 918828892453707908) (lf 15771861020) (lf 918828892453707908) (lf 918828892453707908)) (lf 3020201997) (lf 15906480269) (lf 130857723297968)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 1777753) (lf 16577781975)) (node (lf 51129505521685) (lf 139101174472877) (lf 69825364418639) (lf 3408153))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 56628540153895) (lf 127008023044231) (lf 128108608430249)) (node (node (lf 82209907429036952849055752) (lf 138549069316126) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040468655) (lf 14027448521) (lf 2007267)) (node (node (lf 100615582834823) (lf 139650862661696) (lf 100615582834823) (lf 100615582834823)) (lf 3691421737) (lf 136903762043081) (lf 16980599003)) (node (lf 52228882915351) (lf 140200686117047) (lf 140202699514015) (lf 3457321))) (node (node (node (lf 22541666230281) (lf 136349106503696) (lf 22541666230281) (lf 22541666230281)) (lf 3288670247) (lf 128107668906183) (lf 1958123)) (node (node (lf 10403111059) (lf 100066832859176) (lf 10403111059) (lf 10403111059)) (lf 97318390276241) (lf 14698602707) (lf 8121131093)) (node (node (lf 5972893705) (lf 17047249022) (lf 5972893705) (lf 5972893705)) (lf 8120705065) (lf 6241869851) (lf 9335178535360133824700)) (node (lf 1318945) (lf 532513) (lf 1859683) (lf 3424585))) (node (node (node (lf 7379382255801213173892) (lf 10201423896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1044931881915957412) (lf 1925327) (lf 17114718439)) (node (node (lf 86321931657349) (lf 13087703092) (lf 86321931657349) (lf 86321931657349)) (lf 12148170899) (lf 9003002018649834291348) (lf 8121147495)) (node (node (lf 17044376608787) (lf 136353804124246) (lf 17044376608787) (lf 17044376608787)) (lf 68723570860061) (lf 12839492372788972978204) (lf 8523817025)) (node (lf 88521357598865) (lf 1630403) (lf 61029942616163) (lf 3359063)))) (node (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (lf 10773132750418740527108) (lf 56630687899719) (lf 66527500754985)) (node (node (lf 87420906365063) (lf 92369580261406) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 14966989007) (lf 129757943038128)) (node (node (lf 47830433718279) (lf 138550679928886) (lf 47830433718279) (lf 47830433718279)) (lf 105015642841239) (lf 66526426882121) (lf 991337)) (node (lf 103914654638235) (lf 139100905971869) (lf 14967070935) (lf 3522841))) (node (node (node (lf 10134610055) (lf 83572547584016) (lf 10134610055) (lf 10134610055)) (lf 127005338443943) (lf 8486466154191170060422) (lf 16712016073)) (node (node (lf 6493974569610265067656) (lf 12214255651) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226767) (lf 14027432137) (lf 2023651)) (node (node (lf 118208171532435) (lf 14228676692) (lf 118208171532435) (lf 118208171532435)) (lf 4362526745) (lf 16711885013) (lf 16846119099)) (node (lf 88521357615255) (lf 105015911309471) (lf 14967054545) (lf 3309867))) (node (node (node (lf 84122371432583) (lf 86871619387416) (lf 84122371432583) (lf 84122371432583)) (lf 7046766601) (lf 8560226109437932765320) (lf 2072813)) (node (node (lf 46732801122323) (lf 109962437656616) (lf 46732801122323) (lf 46732801122323)) (lf 11879686289) (lf 51132995510293) (lf 16980582645)) (node (node (lf 119307280507029) (lf 13422649416) (lf 119307280507029) (lf 119307280507029)) (lf 4228341787) (lf 14832853203) (lf 8523735103)) (node (lf 18144022437905) (lf 106115557105825) (lf 15906660517) (lf 3195211))) (node (node (node (lf 15944059559941) (lf 139648178307096) (lf 15944059559941) (lf 15944059559941)) (lf 1044931881915941000) (lf 1679437) (lf 17114718383)) (node (node (lf 117108257235077) (lf 126455917625396) (lf 117108257235077) (lf 117108257235077)) (lf 3557187605) (lf 103367511432038939215151126) (lf 8523800663)) (node (node (lf 87421711769747) (lf 136354877866086) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810909) (lf 139103053766869) (lf 3195139)) (node (lf 10805829777) (lf 46734412161093) (lf 108203214782563847118798918) (lf 3490135)))) (node (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (lf 99517145063557) (lf 118211393167559) (lf 16712016103)) (node (node (lf 113811198713999) (lf 13087522846) (lf 113811198713999) (lf 113811198713999)) (lf 12684992653) (lf 13893165199) (lf 974931)) (node (node (lf 47832447049751) (lf 109964048269376) (lf 47832447049751) (lf 47832447049751)) (lf 135801968320663) (lf 66526426767385) (lf 136905708437720)) (node (lf 8117414157133615939732) (lf 9298010295745849426076) (lf 17114587351) (lf 3522845))) (node (node (node (lf 13356032135) (lf 98965710602256) (lf 13356032135) (lf 13356032135)) (lf 100617059360903) (lf 99135754527527676485877828) (lf 16712016041)) (node (node (lf 7674638256168252850312) (lf 14227767331) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 1712329) (lf 2056403)) (node (node (lf 118209782210711) (lf 15436636262) (lf 118209782210711) (lf 118209782210711)) (lf 8120623129) (lf 136903762026649) (lf 114852565098911132447113276)) (node (lf 105014032031895) (lf 140200551833775) (lf 14832836769) (lf 3506487))) (node (node (node (lf 110512261111943) (lf 100065759117336) (lf 110512261111943) (lf 110512261111943)) (lf 128104447402149) (lf 745551) (lf 16980484269)) (node (node (lf 46732801187861) (lf 11275165736) (lf 46732801187861) (lf 46732801187861)) (lf 7084346957107568115856) (lf 102762974708232082422267924) (lf 2072821)) (node (node (lf 119307817394325) (lf 139651399532616) (lf 119307817394325) (lf 119307817394325)) (lf 12685107355) (lf 16846119067) (lf 1148555360443678942)) (node (lf 35736342732825) (lf 106115624206496) (lf 15906414757) (lf 3342667))) (node (node (node (lf 95117487743109) (lf 100066027552796) (lf 95117487743109) (lf 95117487743109)) (lf 1925293) (lf 7315496973) (lf 140203773255855)) (node (node (lf 117110136348821) (lf 138550545711156) (lf 117110136348821) (lf 117110136348821)) (lf 134702859460773) (lf 122610110881991) (lf 7986667575)) (node (node (lf 102815008776339) (lf 16644923512) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472891) (lf 16980353229) (lf 3350935)) (node (lf 10805813401) (lf 13758963909) (lf 108203214782563297027211302) (lf 3277149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x263e1a78339119d 0x264602b8061001d 0xc8619086bb0651 0xc0e18186b30619) (w 0xca607d82250726 0xc0a4c9c2eb0649 0x13da4cac0fb043e 0xecc1434997898a)) (q (w 0x19400749998752 0x1a7c27a499b80ba 0x1ab43a644f589f6 0x16b428144fb8ea2) (w 0x20bc3f7469f8e16 0x13d43a8c7cb0e9b 0x267620b8619088a 0xcaa4cfc829104d))) (q (q (w 0xa1c1df8761056a 0x268627d83850732 0x17962f286af0bd5 0x18222f5c2bb0149) (w 0xf124d1c6bb0d8a 0x26963af87650e1a 0x269e35c86bf0ebd 0x1cbc4d4c6570e8d)) (q (w 0x32c0c049ab8dc2 0xd7c0c44195832a 0x1e324d6c19d0346 0x166c23a49af8e9a) (w 0x166423a49b18b4a 0x1ac427349b38b46 0x144426e44e789de 0x1c2c28344ef898a)))) (q (q (q (w 0x39407a800e936b 0x5dc074819a936f 0x48c094800e9373 0x144408f84f89377) (w 0x142a4dec4c50dfe 0x107c282c5050d72 0x1aac18349bf8b3a 0x40420284ea9383)) (q (w 0x271632b88fe9387 0x26224e3c65712d1 0x1d1a4e4c6dd0dc6 0x7e445749cb8d6a) (w 0x7cc0b549cd925a 0xe9c1d88286939f 0x27461108272874f 0x274e2a2854312b5))) (q (q (w 0x274c439854110cd 0x275e396874a93ab 0x1f924ecc0f909d1 0x24aa4edc7ef105e) (w 0xaf24eec8ad03f2 0x277e14389990cee 0x1c8e39286ab0e45 0x275a392c53911b1)) (q (w 0x278e1c589e18dc6 0x13cc4f2c9db09bd 0x1314367851313cf 0x1e0c40b86a893d3) (w 0x205e2d385c68f07 0x22b2321c6430e45 0xe543a549eb83e6 0x18ac38d49ed8e5a))))) (q (q (q (q (w 0x81c0f9889c8c57 0x20543fa49ef82d6 0x190c48449f1901e 0xc924f9c8cf122a) (w 0x1f9a4fac70d0782 0x18e449549f79052 0x18ec48f49f991a2 0x195c2f049fb91a2)) (q (w 0x27fe31d85e093fb 0x240a500c7130649 0x1422501c92f13ea 0x1b5c38f4a05884a) (w 0x282640f87e8940f 0x64c2708a0b8f3a 0x283e2d08506941b 0x247a1fec3fd09c9))) (q (q (w 0x150c4af4a118a86 0x285639687489427 0x14124ecc6e913b1 0x1bc44f44a17884e) (w 0x4863c581209433 0xa1a3c5c63d0e45 0x3e44434a1b8432 0x1aec1834a1d90fa)) (q (w 0x28861668286943f 0x25aa511c7010e39 0xf82512c9651332 0x79c0e34a2785b2) (w 0x28ae25f85cc9453 0x28b646c80f91199 0x28be36e86d711fd 0x28c647e80f912cd)))) (q (q (q (w 0xa1a519c65709f5 0x8841824a35853a 0x28e61108276946f 0x11843db88050fb9) (w 0x1c1438f47b784f2 0x1b8c36b88fc8fbb 0x28ee11c8326900b 0xc1a51ec7070e3d)) (q (w 0x26641ef4a3f85de 0x290e076800e9483 0xc0a522c2d907b5 0x19dc3474a478432) (w 0xe2c3a54a498cae 0x138a526c6e31497 0xf7a26dc4db0d36 0xc92271c1f1076a))) (q (q (w 0xfc139469b8e1a 0x294611c8320949f 0x1b8c3a54a53875a 0x1bdc4c54a55872e) (w 0x2966398828694af 0x287407880f311e5 0x296e1488286943b 0x3a3dcc8290f71)) (q (w 0x197427d4a5d928e 0x2986179800e94bf 0xc82531c397060d 0xee41434a658466) (w 0x29a610388ea94cf 0x11d2535c2071245 0x165c50b4a6d895e 0x15e42b88474942f)))))) (q (q (q (q (q (w 0x29c62d0850494df 0x1a32405c82f1015 0x1b1c1934a738cae 0x15fc2e24a758d72) (w 0x29e632b868e94ef 0x1c7a53dc70d064d 0xac41e44a7d8e02 0x160c52a4a7f86b6)) (q (w 0x2a0624e868094ab 0x1c442148a61064d 0x121c23a4a618476 0x173424d8a838aaa) (w 0x1acc3a34a858b96 0x9da4d0c9a1150f 0x86413b4a8985a2 0xb641ef4a8b859a))) (q (q (w 0x197c1688696951b 0x2a4635a874a951f 0x2a4e0988127001d 0x2a560fe80f102d9) (w 0xc9a44fc89f001d 0x1b8c5314a978e26 0x4940074a6385d6 0xb6413a4a99825e)) (q (w 0x2a6448c4a9b8c82 0xe441f04a9d929e 0x4045214a9f83fa 0x2a8620184ea9487) (w 0x13a2551c40f09d5 0x1c82541c4eb1506 0x3bc0b64aa58db2 0x2aa620185e6954f)))) (q (q (q (w 0x1c6a39bc7370d91 0x324007453b8a76 0x20cc40f87f29557 0x2abe396875e955b) (w 0x43da881d0ef1 0x207639c86c88f6b 0x1eb2558c395050d 0xe0c55847ad903e)) (q (w 0x286e50d83089563 0xc22559c2250611 0x20a43e64ab585d6 0x20c05c4ab78fce) (w 0x2aee11383049573 0xe641434abd850e 0x1dfc3be4385870a 0x1dfe17780d28efb))) (q (q (w 0xc1c1db8299050d 0x2afe17589930612 0x1efc560c8070fed 0x1dd43e483fa9587) (w 0x1dd60748a3e87f7 0xa1a3e4c0e914c5 0x3ec5314a3f85e2 0x2b1e4c9885c958b)) (q (w 0x180c564c7030e39 0x2b361d283dc9597 0x1c72565c6d91595 0x19642f04acf8dae) (w 0x1254330847495a3 0x2b4e1f786950d1e 0x2b5634a82970d19 0xa1a56bc6d90e39))))) (q (q (q (q (w 0x1e043cb4ad98e6a 0xf7c1c683a695b7 0x21f20f5c1eb07c2 0x1b7438e4add81b6) (w 0x2826504882a95bf 0x1de63bd87790001 0xf6a3bdc6d90bc1 0x722570c2b10552)) (q (w 0x133c39b4ae382f2 0x90451f83248e6f 0x2b9e175830495cb 0x3a3e0c7810f81) (w 0x8dc1434ae985de 0x1ef63c087bc95d7 0x2b9a3dac7b504f1 0x1f642304aed844e))) (q (q (w 0x2bbe1bd82868fb3 0x2bc61c98381050d 0x286a579c9291102 0x286e32986c106c2) (w 0x221257ac6570bc5 0x7c1834af781b6 0x2bee14c830695f3 0x2bf61a1833711d1)) (q (w 0x2bf4481833111d5 0x1f4640a87d095ff 0x178a56ec0dd15b9 0x27dc3c74b018cca) (w 0x41fd87729607 0x1dce3298ad887f7 0x233a56ccb0309b9 0x2342582c903069a)))) (q (q (q (w 0x2c1658283370676 0x3a583c2f106d5 0x1fb23e4c7c9158a 0x1cb43b047818f02) (w 0x2c2608a889a958b 0x3a3d3c8210f4d 0x103c2f34b0b8032 0xa841b0839c961b)) (q (w 0x1e664108798961f 0x2f2588c25b0bc5 0xb5c05e4b1385a6 0x2c5e20784e6962b) (w 0x139258cc40308b9 0x5dc0694b1b8806 0x234258fc0eb163b 0x1b22590c9030476))) (q (q (w 0x20bc3d44b2389a6 0x2c9602184468f53 0x2da593c4c90a0d 0x1ac0b64b298566) (w 0xc5456184f89657 0x1b743904ac38dfe 0x2cbe1c38aee965b 0xc22598c2990739)) (q (w 0x3442694b338452 0x23cc28a88f4966b 0x13242754b3790ba 0xe8c08f8ac29673) (w 0x1a54242868e9677 0x2cfe15980a6967b 0x2bbe1838ab315dd 0xc1c064801f001d))))))) (q (q (q (q (q (q (w 0x9041758b2f15ce 0x1e2a5a0c03f07de 0x1a843ad4b438a82 0x18c438e46a18bee) (w 0xa1a5a3c707168b 0x1b225a4cb2f15da 0x11cc3288943166a 0x14dc5a48b358ca6)) (q (w 0xe941d5871f0a56 0x2b7a5a5c2eb0e0e 0x2d3e3838b4d8c62 0x146420b859309e9) (w 0x13e435185f696a3 0x2d5636c8b4696a7 0x15e42b884b308e9 0x7e429b85cb0b8e))) (q (q (w 0x131444d85891216 0x241c27c8b5109ea 0x105c28c86fb1226 0xf741638b2e96af) (w 0x36c43f4b5987be 0x73c101815116b7 0x36c2b684ee96bb 0x3241d3814696bf)) (q (w 0x2d861c4830707ba 0x242c5ae8b5f10fe 0x1dec29b86bb0cb6 0x173c31887230e3a) (w 0x1b74489814b0d32 0x173e28c84f1021e 0x21fc56a82e116c1 0x2d745af86310d52)))) (q (q (q (w 0x244c0a586d1098a 0x1464278810f0dba 0x26c425246999212 0x15c40a3803708ea) (w 0x13940648a430af2 0x14dc38f86b909d6 0x17dc33486991216 0x241c0a587290b9e)) (q (w 0x1bec27886dd1226 0x129c1fa8909082e 0x1c7c35c84e48b9f 0xc1234cc5370af6) (w 0x1ad435d87490bb6 0x176e36e87230e3e 0x160c11480c90209 0x1c643a585e7060e))) (q (q (w 0x1a6435a86b70d76 0xe2c5a285db0dba 0x111c1fa85cf122e 0x1f94408881b088a) (w 0x20bc403878d0f96 0x52c5ab87ef0fee 0x105c28c810f0dba 0x19944cc45cf9212)) (q (w 0xe2c3a483dd0d33 0xb4c4cc481b8e5a 0x2d124d8c3dd07c2 0x1b742e789190e02) (w 0x1f7629587dc8b9f 0x2d5e0fc8b0916b9 0x21fc3cb878116bd 0x1b4428c820316ae))))) (q (q (q (q (w 0x1e5e14883048f03 0x2d5e14b87490d82 0x2d444d7c9af02a1 0x226c08a81d116bb) (w 0x176c2df83dd074e 0x160c06a829d10fe 0x1d243a58307060a 0x243428c89130716)) (q (w 0x2d8648c86dd0fba 0x54444d81d71081 0x35414e83a705ba 0xc141ee83e10ef6) (w 0x21fc1c48631060e 0x1f942228b5f07ea 0x1fbc417878d0f96 0x146437d891309f2))) (q (q (w 0x1e0436884c5082e 0x242436e87dd121a 0xf7411383a696c7 0xb241ef4b65860a) (w 0x2d9459783b116cf 0x2d8c08a889b16d3 0x1f7448689130f02 0x2a0a5b1c9090dba)) (q (w 0x16942cd818701da 0xf7c15681cd038a 0x3540a841c58762 0x20bc275878d16d7) (w 0x2d444ce87ef07ea 0x14c08a81d10b26 0x7e40e24b6d8a32 0xdec43f8b6d1136)))) (q (q (q (w 0x244c4838389165e 0x226c0fc8b64838b 0xc1c07f887f16da 0x2d8c4858537038a) (w 0x1c0448c8b61122e 0x1ad435b86b90d76 0x1f7448685cf169a 0x242436e861900a6)) (q (w 0x23a45828913121e 0xd1c1268b4316aa 0x28c0e541c58676 0x15c42d98475030e) (w 0xe2427584ed0af2 0x2bbc18380230502 0x3c0fc8a430612 0x213c16e83de8147))) (q (q (w 0x20a43c7815103ba 0x1b442b684dd0fce 0x173e06d838b1312 0xbac573801f1381) (w 0x26c05f4aef8d56 0x256c42784c1058e 0x173c0218053009e 0x2bbc1c48b2f1122)) (q (w 0x28c4b384c50a2a 0x4ec35586b9001e 0xc84191810f026a 0x251c4bf83ad03f2) (w 0x1fc427b45cf85d6 0x1f9c4c588290b26 0x36c19184dd0e1a 0x22441d586d10ada)))))) (q (q (q (q (q (w 0xe2c1c48b2f1312 0x131408a82eb12fe 0x80c1ee4b6f8a2a 0x2bbc0648b71820a) (w 0xbac19083231382 0x2dd63558aec96e7 0x36c5bbc56d09b9 0xb541f082031122)) (q (w 0x27245a44b798da2 0x1fbc41787e516f2 0xa1c4c5859309ee 0x2dcc1d283ab075e) (w 0x1354262851516de 0x45437d897f0296 0x2dce49585cf115a 0x256c42784c10175))) (q (q (w 0x10c029804f0122 0x1e343d08151036a 0x1fbc3f9882f103e 0x2ee25f86928123) (w 0x1fce0b881730f6d 0xeac5bdc227050d 0x2b9c4bf8b7d874a 0x1ba419d891516ff)) (q (w 0x2e061a9834711fa 0x11542bc857114d9 0x29b629a840309ca 0x256c029851916b9) (w 0x1ae4386898b14da 0x2e0419083230062 0x3fc521889103a2 0x251c4bf830701aa)))) (q (q (q (w 0x22b408a82eb12ee 0x1ba419d89150b9e 0x2d761a9834711fa 0xf7c15682af0949) (w 0x15c42d985bf08ea 0x35425384ed0af2 0x1e343e58151088e 0x26743f783f5105e)) (q (w 0x146420b8b5116da 0x74408a80530c32 0x290c27542ad8b26 0x1ba453684030062) (w 0xab44ad8b838a6a 0xc8c35c870d1316 0x2cbc44883ab0642 0x259c3748b5d0712))) (q (q (w 0x25fc2e788ad16e6 0xbac4bb892b128e 0x71448a834711fa 0x5425aec33b06a6) (w 0x1b9c5734b039606 0xa1c5c3c225170b 0xe941d58a5d165e 0xc9c19181410272)) (q (w 0xbac5ae896f0e26 0x25fc49588fd122a 0xcec1a98347038a 0x4e45c38a5c838b) (w 0xa1c59783270282 0xc8c1d2897f0756 0x1d6a5aec2eb0e22 0x1454556c997155a))))) (q (q (q (q (w 0x184439489670cd2 0x1bdc35789c90dd2 0x145404889969713 0x164c5c48aec9717) (w 0xa1c4c58b5d12de 0xeac1d788ad165e 0x43c1d083ad074a 0xbac38883270646)) (q (w 0x25fc49588fd122a 0x2e265a5832296bb 0x2e3636d85370e3d 0x189438e41098212) (w 0xf1a5c8c703171f 0x18325c9c27b04fa 0x2e56381861f0ba6 0x2ad418482ef028d))) (q (q (w 0x140018144828f 0x112655b8448972f 0x1e042df89d7122d 0x2e6636e87dc956f) (w 0xc9a5cdc8e9121a 0x2e761758b899712 0x2d725cfc59d0a05 0xd4c1a381c5172a)) (q (w 0x1f7447a41c58676 0x20543c9815096bb 0x22243d781d101b6 0xc1c109838904b2) (w 0x22940a280c9028e 0x2cba5cac10f0296 0x7e41ef83dd0552 0x8b401d8319172a)))) (q (q (q (w 0x184c287896d05d6 0x14c29b89610e3a 0x1c1c38f854112a6 0xe945a44b958fba) (w 0x2e545d0c9930562 0x2e5638387dd12da 0x2be61758af915cd 0x2d745ca87dd1245)) (q (w 0x2e8e0e283470db2 0x4e45d2c22914b9 0x2cbc11f82b1064a 0xbac4bf8309060e) (w 0x1e9c3d94ba78e26 0x5c41478279042e 0x1ec40c9819104b2 0x1e5440f88070f3a))) (q (q (w 0x186428e81510f22 0x140a10bc1d100a6 0x11d413cc4cf0b2e 0x14a422a84af096e) (w 0x22b410b895b0f4f 0xc944bb810f027e 0xa9c15882410ada 0xdb41c58b2f1312)) (q (w 0x844b38ae71122 0x40400f80fb002a 0x25fc4be822d0022 0x1c4c17588c7128e) (w 0x85e47e8ba701aa 0x4e43d8c4d10a11 0x25fc5d047b38e26 0x4e452e4ba18e26)))))))) (q (q (q (q (q (q (q (w 0x2e845d4c03b174f 0xc0a10bc8fd042e 0x1a5a5d0c3e10522 0x1d8a5d5c6930c02) (w 0x1c4c1d78bad8b3e 0x14342dc8508975f 0x25bc37382169763 0xd1c5d1892b11fa)) (q (w 0x2de210bc1c506a6 0x2de63f7882f0fca 0x259c2628515132e 0x2e8e37b89c90dd2) (w 0x23f41588b2f1701 0x2e061a9897f068e 0x259c5c581cf07c1 0xa6c14880d51702))) (q (q (w 0x164c5d18ae7060e 0x262c14381150dee 0xebc1d28b2f115a 0x25fc1d082b1075a) (w 0xd4c1a388fd05d6 0x2ece37383069703 0x2ed60a581450192 0x29745d9801f1709)) (q (w 0xec1758bb5026a 0x2ed62c9898a9767 0x16241ef876713ba 0x1f9c41487f1132e) (w 0x15b44bb84dd0df6 0xaa412086d101b6 0x2cbc4c48891056a 0x14545d9838b0712)))) (q (q (q (w 0x24ac4bf84f1098a 0x2ece1758325021e 0x1d9c2d185b91505 0x29b44ad82ad1316) (w 0x2e5c0a2806d099a 0x9340fc89dd0412 0x251c4bf84f10296 0x133452e4bb79256)) (q (w 0x2eee156895a9773 0x9044bb8bb707bd 0x2cbc44882b50552 0x1ba452183070712) (w 0xc9401d8bb312ce 0xbac495894712fe 0x22b429a8bba976f 0x1401180a309d6))) (q (q (w 0xe24448830912fe 0x28e4a38a43060e 0x15c44ad853509d1 0x25fc4568185055a) (w 0x2eee4488281128e 0x34c5dd81f907bd 0xc1c1c480a314ba 0x9341248a430552)) (q (w 0xf72051c977128e 0x1ea43f74bbb83f2 0x14c30c8b5104b2 0x22b408a8a6d12b6) (w 0x2cbc57382131776 0x8b40518033047e 0x25dc175894712fe 0x2cbc5b883068f53))))) (q (q (q (q (w 0xbac0048003047e 0x265c4ed84dc94db 0x2eee570892a96e3 0x277408a8593132d) (w 0x1f9c41487f107be 0x1b4406d856d09ba 0xe2c1c489891122 0x29b412482a91776)) (q (w 0x1ea44b384c50a2a 0xc7c38687111316 0x2edc35586b90dd6 0x25fc49588fd1702) (w 0xd4c1a3814b049a 0x21223d4c217038a 0x21e2424c053009e 0x1bdc4cb80db0b26))) (q (q (w 0x25445a8896294db 0x2d7a536ca6d1146 0x22544b58b5f8da2 0x544536895f131a) (w 0x20543f587930fea 0x84c42482590f5e 0x5143b380c9028e 0x7e410485b9021e)) (q (w 0xc941c58389039e 0xac41208ae107be 0x8b40a582b50552 0x2b7c30982eb09e2) (w 0x1c7c2a085370a1e 0x2cba0a3c7070dba 0x9223c9c38b1306 0x9340a387af8c3e)))) (q (q (q (w 0x2c8a0a3c70715be 0x1754143865308e6 0x2b7c1758ae7044e 0x1c1c36e871f0a6e) (w 0x11cc3288b228bab 0xe942ea8b2f0ca6 0x2c01d823f1326 0x1c7c29b81470012)) (q (w 0x1c1c27886dd05d6 0x20bc3f284dc828f 0x175656e87ef0ada 0x164c1c684f710fa) (w 0x22644808287022a 0xeb41d783a5098a 0x28bc19288f3166e 0x2d1c35986cb0db6))) (q (q (w 0x90c01d88f70df6 0x23ec38384f10296 0x17544cb4849868e 0x1b6c4798b37098a) (w 0x21f4278814b0d96 0xe3c47f8b8f0bab 0x45437b8593071a 0xe9444c8901050e)) (q (w 0x23ec38383ad075e 0xdf41c6828694db 0x164c3b1890086fb 0x169c3b14b238b12) (w 0x1c1c36c8b8e9703 0x51c424824d0492 0x265c56e89ae9093 0x143c29b859311e6)))))) (q (q (q (q (q (w 0x454027871f1202 0x226441f86d7158a 0x7e410486fb073e 0xf7c47b81cf0406) (w 0xad415482b10482 0xd1c424827b0502 0x17a2424c1470e0e 0xa5c478899d07ea)) (q (w 0x13c28785410522 0x2c8c38f8287022a 0x1b141788899107e 0x7e410486c10d66) (w 0x1c1c1ed83dd064a 0x6224cec8f711f6 0x26be0cd81a30aea 0xa5610183e1052a))) (q (q (w 0xebc2ea85931201 0x4545a38a2f052a 0xeb41d28899050e 0xc01d8109133a) (w 0x23dc12486fb0012 0x23ec383814b049a 0xf82084cae1068e 0x1754101829585aa)) (q (w 0x164c5c786f7145e 0x22644808287022a 0x1c1c1d683af074a 0x2b640a8499d91f6) (w 0x15b42628add15b3 0x1b6c51788f3166e 0x4540278b8f0d96 0x82443e8899107e)))) (q (q (q (w 0xf740e7820303f2 0x21245708109133a 0x13c41a3814b028e 0x280c44e404f8e0e) (w 0x13c5a788ea8213 0xd1c0e282170f52 0x17f44f884f8842f 0x43c08a81088d97)) (q (w 0x1ae4156890a8213 0x21fc5a687811136 0xe2402981f9122e 0x2b8448483df0716) (w 0x243c5a182a90562 0x2e6c4898907048e 0x2c141a388e90dba 0xcec1a98915049a))) (q (q (w 0xd1c47486dd1722 0x1ea619d8353122a 0x91a4f8c20307c1 0x1c0438e8ae10c3e) (w 0x1e041ef42478dba 0x2cbc48b82a90562 0x242402982470716 0x1c7c29b85411216)) (q (w 0x1b743d489190e02 0x23a458289131736 0x9340e28217122a 0x71619d8353068e) (w 0x242c029878116cd 0x1c7c22785371212 0x1c0448b83b30e3a 0x246436e838b165e))))) (q (q (q (q (w 0x245447489131736 0x85e19d8353068e 0x2e2436e88491729 0x91e17587070dba) (w 0x1d9c24d859f0871 0xc8c01d82b50482 0xa1c38683af1326 0xdec123897f1316)) (q (w 0xfbc1a982eb070e 0x1ab45d74247842e 0x5123c0c8f516ba 0x1b04179803d1702) (w 0x13c402783230642 0x240438383af0f02 0x52c10b824711fa 0x85e0e28353068e))) (q (q (w 0x2e5c179803d001d 0x13c0fc83230642 0xebc3c083dd09e2 0x52c47e89010e0e) (w 0x7141f78353068e 0x1c1c5ce404f842e 0x51c5ca42478dba 0x1d820a3c6dd048e)) (q (w 0x9243028b410d5a 0xf6c191803b0552 0x262c38683af1326 0x13c175814712fe) (w 0x85c0e28353049a 0x1ea616a8998809f 0x14c55b83dd07c2 0x113c29b89091216)))) (q (q (q (w 0x1b74380871d0e3e 0x23a44898b9b1232 0xd1c10b804f122a 0x13e0e2833b06a6) (w 0xd4c48a8b4d11d1 0x242a10bc3470676 0x10ec0298b6d16c6 0x1aec35c86b70dba)) (q (w 0x1c643098703121e 0x155424d85b0889f 0x21fc227889a9093 0x172c48b820303f2) (w 0x14c24d849516c2 0x1c6431b89090862 0x1ad4278875307de 0x113e381890f0d76))) (q (q (w 0x18645b08b63122d 0x14e485890900a6 0x113c39185370a82 0x1adc35d8703121e) (w 0x23a43a982170d6a 0xcec1a989151736 0x14c4874217868e 0x1aec38185370a82)) (q (w 0x1c7439186b50d6e 0x290c18340538dba 0xe941d58b48889f 0x2ade17583230e33) (w 0xc14591c3a516f5 0x9045a08b2f1326 0x51c4bf82eb156e 0xf401f8326966f))))))) (q (q (q (q (q (q (w 0x2cde3738b369683 0x8a41d58ba91325 0x1b9c55b83090492 0x2d861758b4112fe) (w 0x161a5b1c5870b89 0x201452e85c501f6 0xc9c55b80c90a02 0xbac5a08a4312fe)) (q (w 0x14045b14ab787de 0x2b844c9838b0712 0x290c55b82490756 0x11b424d849516c2) (w 0x2cdc21a843708c6 0x2d040a383ef049a 0x297255bc43b05d6 0xc1c57380c9003e))) (q (q (w 0x2d863738b3785d6 0x85c1a98347156d 0x2d8e2c98ba2956f 0x1ede335866d0f6d) (w 0xc9c1d58b2f16c1 0xbac5a0897f0646 0x2dee1a98217028e 0x22b40e781710321)) (q (w 0x36c4b7813f07be 0xdbc4c98bb30ada 0x1cfc32a80ba86df 0x2de427c40bb8e52) (w 0xe944568287022a 0x2ecc2628515075a 0x2de637b897f165e 0x2de44b386e9089d)))) (q (q (q (w 0x9042128b2f12de 0x2d044bf83ef0826 0x8a45dc444f85d6 0x14d4201830909d6) (w 0x17ea5bcc6e71486 0x54426e82570d46 0x2e2625f845c84af 0x11f42704b958c26)) (q (w 0xa3c35187b708fb 0x2e5412c85fb0bfa 0x5c40b98257029e 0x1fa40c98191002a) (w 0x1e3c3d5880d0f3e 0x1f1c40f81d10612 0x22b420382291052 0x1404413882d1056))) (q (q (w 0x25bc05d813f1752 0x1b445d9856d01b6 0xe244488b7912ce 0x1b9c0878b3706da) (w 0xeac15482b51326 0x113c4bb82490dea 0x25f41f78413049a 0xbac5a088c7128a)) (q (w 0x85c0a38ab712b6 0x13c5bd822d06a6 0xa445c5414f838a 0x4542c981d10536) (w 0x25bc45682870dee 0x10941d083ad074a 0x290c124899312ce 0x2b8459b889101aa))))) (q (q (q (q (w 0xe2c3e4830715ce 0x2dec0a789891392 0x9345a08ab712b6 0x51c4bf82eb07de) (w 0xd4c0e2804f042e 0x137450480ba829f 0x224412bc6d10ada 0xdb41c583891312)) (q (w 0x92415482b51776 0x2dcc2628515007e 0xc82147c977049a 0x113e0a3897f0e32) (w 0x2de44b380db051d 0x9245dd83891122 0xfbc126844f007e 0x242147c14705d6))) (q (q (w 0xa6c148889103a2 0xc1c57380d501fe 0x164c5a88287165e 0xe841d283ab022a) (w 0x2dcc19088ad12ce 0x10dc28c803f0b9e 0xbac1f7828f12b6 0x51c4b7897712fe)) (q (w 0xa3e5bc89668123 0xf45b9844f886e 0x25dc4b78091063e 0x53c35587110e26) (w 0xfbc1a982eb028e 0x2460e2804f042e 0x23f20a3c6d90e3d 0x2d1c1a383530db2)))) (q (q (q (w 0x23f40e2804f042e 0x13e1a983470122 0x2461d58a6d1339 0x18220a7c7510889) (w 0x127430f82178ba6 0x2d041f7843b0866 0x1c1c1a388eb05d6 0x93458283531256)) (q (w 0x1504315475189e2 0x18ac3a8891e8c57 0x1c1c1a388eb0dba 0x93458283531256) (w 0x187c29587208c57 0x2c14383862b1246 0xd4c49586dd049a 0x1c72315c34711d6))) (q (q (w 0x23ac36e862b0c06 0xd4c4958707068e 0x714126804f160a 0x14ac2a084368c07) (w 0x2d04301871f07de 0x2c1438386dd05d6 0x714027892b11d6 0x13e126834706a6)) (q (w 0x29d419282b10491 0x156c0c341c58d8e 0x18ae019816a8c07 0x5ac0b481ff0215) (w 0x92400480030066 0x1d4619383250562 0x13bc3d5c9db09f1 0x131437d84170a22)))))) (q (q (q (q (q (w 0x5b400b83088f93 0x7cc4dd899d81ea 0x2ade3838aa494db 0x15145b9c6310e45) (w 0x2dee027886116f3 0x17ea5b4c1f916d1 0x1fdc35288071022 0x215c4de8b3b1717)) (q (w 0x8bc197885d16d2 0x1c04383887710be 0x21c428786ab0d76 0x1c544ea84170c32) (w 0x14dc43484c50df6 0x2b5c2a2852b10d6 0xeac1be4b698e46 0x2b325cac3df07c2))) (q (q (w 0xb54164828706fa 0x18c45b44acd972a 0x2e6e1648b2e96d3 0x2b0a5cec3df07ba) (w 0x2e2e37d84f91716 0xe9c5d1c3870529 0xe9c1c38b649753 0x12dc2e64b6583f2)) (q (w 0x154a5ddc57f1773 0x282439f455382e6 0x2dec0278b689413 0xf8416a83a696d3) (w 0x20544074b7b87ba 0x205625985ca901f 0x24025dec5a10b95 0x1bec37a88e90f02)))) (q (q (q (w 0x16742e547818dfa 0x15d42e34bbf8966 0xe941914bc18b2e 0xb2416a8249050e) (w 0x1a4c25086809787 0x4bc1244bc58b96 0x2f1e19183250552 0x5bc04980950f69)) (q (w 0x74c0d981b502e2 0x2562ee84ea8127 0x13c5b48b7910d9 0x1d84300832282e3) (w 0x164c4574601875e 0x1c23dac971131a 0x59c1938033002a 0x187c3914b6982d6))) (q (q (w 0x5ac00a81668c3f 0xc1c1ad8b309793 0x3944c84b318612 0x2f2e102816b02ce) (w 0xe9c5e6c2a907bd 0xe9a5e7c387165e 0x2f461ee83e105a6 0xe9c163809b0579)) (q (w 0x2f441c38b2f179e 0x2cbc16983e0979f 0x8245ac83b31332 0x1d2c360830697a7) (w 0x136426f856301aa 0x2e3e36e8b8e97ab 0xe941d582d5050d 0x2e425ebc3dd07c2))))) (q (q (q (q (w 0xb241be4bd98db2 0x2f640b84bdb972a 0x2f762dc83de82e3 0xc8c15a82a90ece) (w 0x21da5efc3ab0e1a 0x2cbc1758bdf0ed6 0x21d419e885f10e2 0x21cc1a4885d0716)) (q (w 0x12fc319869497c3 0x2f963b5887497c7 0x21cc1a4885d0716 0x19541fa849097cf) (w 0x20943f2873f09b2 0x131427b87ef105e 0x2a0c434856d0a26 0x51443580890192))) (q (q (w 0x169c2cf85b5172e 0x16242dd89b30b46 0x1bbc35686bf0e4e 0x21b43b0876707be) (w 0x90415a823f0552 0x2f4c4c98323021e 0x2f845f388770e1a 0x21d442a83ab0d9a)) (q (w 0xe2c1c48387165e 0xbac438886506da 0xd2442e833d10be 0x15ec0824a8390e6) (w 0x21d41ee874b0406 0x270406488770ed6 0x1aac35a870d15de 0xeac57083230642)))) (q (q (q (w 0x217419e885f05d6 0x160c0824be18692 0xc004874b0af6 0x2fa61d2828697cf) (w 0x2f920bcc17906d5 0x1aac35a830717ce 0x217419e885f05d6 0x2bb442e4beb8692)) (q (w 0xa1c19e885f0692 0x2f925f6cbe110e2 0xe945f68bef8dc6 0x217c1758beb0646) (w 0x2fae1a4885d067a 0x2fb638683af0645 0xc845778aab1381 0xc1a4e0c2eb0646))) (q (q (w 0x13c40a28bef0192 0x4e45c3800e9557 0x2dd41938aab10d6 0x27041d683a5050e) (w 0x21945f6887717d6 0xcf442f82eb10e2 0x2aae5f0834910ba 0xe9414386e715d9)) (q (w 0x2f84438833d10be 0x141a577c34910ba 0x14845934b758b7e 0x3345a0800e964f) (w 0x2bba285c5070a16 0xc0a577c8731506 0x21725c3c015002e 0x2fae43983490dce))))))))) (q (q (q (q (q (q (q (q (w 0x2fbe38880c91325 0x21da5f8c249001e 0x1c345f38bf397ca 0x2fc401d89930d6a) (w 0x2fac5738307003e 0x2a0c5f08aab15de 0xcf442e885f05d6 0x219443088730692)) (q (w 0x2a0e0b8804f049a 0x261a555c20707b9 0x264c3868aef8ed6 0x1e4c4bf833d1226) (w 0x81c1ef82a9165e 0x2f9e5e68b2e97c3 0x2f8401d89b71286 0x20725f0caab040e))) (q (q (w 0x20761f883f308e2 0x2fae30d861712a9 0xa0c40e82291531 0x267240ec31f05d6) (w 0x250c59a8a990a72 0xc7c099881d165e 0xbac1bd838b040e 0x9241418b58903b)) (q (w 0x150c00b871100e2 0x9340b381631326 0x193c3b04b35840e 0xf7c1548b2f0ee6) (w 0xe1c103831f103a 0x58c0198b34903b 0x81c1758309103a 0xbbc58584ea903b)))) (q (q (q (w 0x244c5f34b0b8d8e 0x2076103833d103a 0x2f8440e897f17cd 0x91240ec2071556) (w 0xc1c0b182eb0066 0xbb414a82869557 0xa56103897f165e 0x158c2b6874b1311)) (q (w 0x1efc18a869d09de 0x1fdc41788070fca 0x47c2c989970fde 0xa1c456898b06ce) (w 0xf8414883a71332 0xc1437f897f0742 0x25fc5978915052a 0x224417a8a3101aa))) (q (q (w 0x14b44b7850f01e2 0x2b9a34ec20702d6 0x5ac4ea869d1646 0x93455589b70066) (w 0x2cbc4a3822d040e 0x91234ec2b112fe 0x1efe15883190076 0x244c3b587a91231)) (q (w 0x1fde32b87488f53 0x2dec1e48b3586ce 0xf843d489171036 0xac41038913165e) (w 0x19343a489829037 0xf8414882870ca6 0x5aa5f0c79315ce 0x134c0198be78a5a))))) (q (q (q (q (w 0x19444a186c9136e 0xa44143865308e6 0x2b9c1f080e501f2 0x11ce17582071556) (w 0x2f842398aef165d 0xebc1d2831b040e 0x1efc34e833d1036 0xc6e126881d0562)) (q (w 0x242c239c2eb17d9 0x1a764b3896b067a 0x25cc19e84731219 0x11ce34e84c512de) (w 0x25c234ec96d0e31 0x4bc4e0838b0ed6 0x243434ec69d0642 0x11cc4b7893b067a))) (q (q (w 0x25a238cc5390a5a 0x4bc4e0838b0ed6 0x2f823dfc9370642 0x1efc1d283ab0ed6) (w 0x13144b3833d1216 0x14e410384730e32 0x81c5f044738a5a 0x1c663b583ab074a)) (q (w 0xeac1d2897f1691 0x2d2240dc7190f7f 0xe941d5881b130e 0xc3c1148a9c9037) (w 0x252a40ec2eb17da 0x20741148a990ed6 0xc241c58ba50642 0x4bc0ab8125060e)))) (q (q (q (w 0xbac5f6881b0642 0x1874347481b8636 0x20bc412873f0caa 0x1b4439489970fde) (w 0x262437b85930ada 0x259c4c588ad1122 0x1dac48c481d8a1e 0xcf44e0c917104b)) (q (w 0x26641d382b9103a 0xcf4489481d850e 0x1ea41f04aab92fe 0x20943d4c999070e) (w 0x2cd41434825840e 0x2bbe1f082ab16ae 0x209448b8ba58716 0xaac52d4825840e))) (q (q (w 0xc3417683e114b7 0xcf44124be1860e 0x3c45bb8890904b 0xa525f8c6d101aa) (w 0xd430643b18762 0xc1459a8a5a97eb 0x2fc44c4838b07c2 0x265c3f7882f0fca)) (q (w 0x2d94456811f0b26 0x14e44b3850f040e 0x2cd64c589150dfe 0xf8415583b10791) (w 0x81c59a82ed05f6 0xa4414a830485f7 0x26641d9838707c2 0xc3214ac20705f6)))))) (q (q (q (q (q (w 0xbee1c383e10522 0xe241bd83d11039 0x47c5f0836d0716 0xa5417d83a7115a) (w 0x14e41038825122a 0x81c5ce42959556 0xec610383de861b 0x206c14a8aab0619)) (q (w 0x245a14ac31b08e6 0x20941864b358716 0x47c5d488ac861b 0x8bc5ce83a11716) (w 0x25dc48a84170c32 0x2aac14a830d13aa 0x11cc28782071036 0x1a744b942958636))) (q (q (w 0xcf448682eb17da 0x14b414a896f1276 0xa441f042958636 0x261c597828715ce) (w 0xe941758bed0e32 0x13aa186c2070756 0xe2c4a5447381f2 0x2a7454c876b07ba)) (q (w 0x2fb44ce830d0642 0xc3619e820705d6 0x1a761c58aef07b9 0x262238cc207122e) (w 0x81c38c833d0d3a 0x1a761e581711556 0x1c661838b8715d1 0xe240788a950062)))) (q (q (q (w 0xa5637382949037 0x13bc412c9db132d 0x161a574c95b0a22 0x173422a8555090e) (w 0x2ba4577c4bf0b96 0x15b4368873b0b26 0x1b141824ae99122 0x19bc3084ba98d5e)) (q (w 0x1f244bb87090ba6 0x2ba44c58aef12b6 0x15b436880d50e76 0x22b44b786ff1122) (w 0x26ec549803b007a 0x3d407c8a31136e 0x5ac54a816d021e 0x24544a3820705ea))) (q (q (w 0xf2c0b8814b052a 0x1abc36283089377 0x1ba426484728d5f 0x130c25f8070952b) (w 0xf7c157876097ef 0x15542c34bf99332 0x196434585cb0b9a 0x1abc2f485e71616)) (q (w 0x1b9c00b8019133a 0x1a4c247808e9617 0x2f8c03884c3017a 0xb241ef82b70572) (w 0x1df63be8000891f 0x6440c980790fe5 0x2c2c247407983a6 0x206c38c82fb165e))))) (q (q (q (q (w 0x9340aa80310dce 0x251c39d8aab040e 0xbee4dd83cb02e2 0x1a4a38cc5970a09) (w 0x206e16483df0572 0x206a5fdc59f0a09 0x11d240dc4bb0cb2 0x2ff628287190b3a)) (q (w 0x14442c9811f1049 0x2ff4412c96f09de 0x262c45686f91036 0xb241ef89df074e) (w 0x251c1bd8387165e 0x1874387860c9037 0x131c2a949df8ba6 0x19b403c83790f6e))) (q (q (w 0x1fec419875b0cd6 0xde6394856d0f3a 0xde430c87ad04b1 0x11dc4ef8977045e) (w 0x25f42828bfd0b12 0x1be44638945128e 0xc1437c8213104a 0x26641aa82ed1316)) (q (w 0xaac16a88ad050e 0xf741f08b7b0742 0x1b9c2b686d11036 0xcc01a802f12b6) (w 0x26dc42788911336 0x35407880e51462 0xbd417d81671796 0x24544a38aab040e)))) (q (q (q (w 0x26ec02183cb02e2 0xf2c0b8814b052a 0x24643d48b9c84b3 0xcf417dc2070ed6) (w 0xf2c0b88aab04b2 0x272419e891684b3 0x96612c869d0dc6 0xd561d58bcd0645)) (q (w 0x2da419086ab0f7d 0x5ac5e5899b0066 0x3d407289b71532 0x251c1758207049a) (w 0x2a64373899c86f3 0xbac103837902ce 0x5c40a58295128e 0xc321bcc2590796))) (q (q (w 0xf2c0b8814b0636 0xa541bc86e704b2 0x5c61e581710296 0x28f212cc033064d) (w 0xa1c4bf82958dba 0xf7c1bd83870756 0xafc103830d87c2 0xf7c1d58b2e8637)) (q (w 0x15144bf837987c2 0x5c415f82070636 0x261c3b589828637 0xf7c1bc838b075e) (w 0x5c415f820707c2 0x1b9c599431b8636 0x29744a38b0a88ef 0x5b401881270fba))))))) (q (q (q (q (q (q (w 0x524002848e898f 0xe1c1c48b2f074e 0x1aec536448f8062 0x250c4bf83c90e3e) (w 0xf7c263848f0506 0xf841bd83890716 0x25fa247c20702da 0x1b9c247899914fa)) (q (w 0x81c1f0838707be 0x131e20b8b8a891f 0xafc18d824d091d 0x1be4574448f82e2) (w 0xf44c588ad12de 0x29744cc83a71526 0x25fc4a3891512ce 0x5545bc810f040e))) (q (q (w 0x35407a80e501f2 0xe1c1c4831b091e 0xafc10383df07c2 0x206c4ad448f82e2) (w 0x1b4401a8033005e 0x259c52e899b0ada 0x25fc4a389151122 0x3545e4816b0712)) (q (w 0x81c0b380f901ca 0xf84247831b16e6 0x123e0b882bf040e 0xe2c2478b731311) (w 0x5c415f820707c2 0x20742638976891f 0xe841d388ad023e 0xe2c1c4837b070e)))) (q (q (q (w 0x143c1f083df06da 0x131448a897f13aa 0x26c0e6455392ce 0x14b42a9896e8cdb) (w 0x52c24785450a72 0x93c12a82bf040e 0x2cd2247c31b02e2 0xafc10383e105f6)) (q (w 0x123c38a833d1556 0xf1a0b8c1710636 0x1db449542fb86b6 0x19dc33782488637) (w 0x123e38687610646 0x2aca2a9c3b906c2 0x2a642a9839d0dce 0x251c1268153025e))) (q (q (w 0xc6c4c5873b05d6 0x24ac19a891503fe 0x18cc34b469d82e2 0x6bc0c847a9897e) (w 0x207c3f8879d09e6 0x1eb63f387e91052 0x14443e484ef082e 0x1bec26287a912b6)) (q (w 0x2fec4bb82a112de 0x90c368856d073a 0x26dc518835b1682 0x5a44c9832701aa) (w 0xbac4a382f50d3a 0x262c38688ad0e76 0x7fc44883750636 0xcd448a81cf03e6))))) (q (q (q (q (w 0x2692277c1711256 0x1a4c18485bb0d5a 0xe7433782990542 0xd6c1df80330492) (w 0x5640ae8993064e 0xc6c4c5870d09de 0xcd448a82eb049a 0x24ac0ff81f30e76)) (q (w 0xefc53344ef82e2 0x1db44c5848f0d3b 0x2a6418186ad044a 0x25fc0a9812f166e) (w 0x2aea3dfc2eb128e 0xee414387fb8dce 0x262c3868993077e 0x93427787bf0636))) (q (q (w 0xcd448a82eb12fe 0xe72277c1711256 0xa4c16f881b8502 0xee452d8b84903b) (w 0xc6c4c5870d1326 0x934277881d0f7e 0x1cec19a891512fe 0x5c449581ff040a)) (q (w 0x1efe334876089df 0x54c412c4771531 0x11da4d2c2eb128e 0x26ee0978a99136e) (w 0x262a4efc2eb128e 0x2da43868a3d8eda 0x5ac5e580e51336 0x24ac12689df02ce)))) (q (q (q (w 0x245427782eb128e 0x13be0b8892b066a 0xc8a0c6c18d0365 0xefc3b081b3856a) (w 0xc9a4efc70d0e5a 0x299e17589930562 0x3c01a802f0949 0x61423a80d30cf2)) (q (w 0x15fc2b985c10b6a 0x5c536c6570e8e 0x7fc0f981690612 0x17043494a93850e) (w 0xaac15c86570e8e 0x2a4c4db823f0642 0x269453386b50d72 0x25fc1ca8383050e))) (q (q (w 0xcd448a82eb128e 0x27244c481711256 0x1ad43a449a589de 0x2aae5c9865f1326) (w 0x1cc4559ca67050d 0x195c3a48ae98d6a 0x25fc3a98aab9556 0x1d241dc8a349617)) (q (w 0x1c3439689df1326 0xc140a98b0b1316 0x25fc0f989a5060e 0x24ac19a891505d6) (w 0x13bc4e4898902e2 0x17342b18078934b 0x111c25384ab0952 0x1fbc417879b0f96)))))) (q (q (q (q (q (w 0xef4456859309e6 0xe541c18287054e 0x25144bf897d06da 0x131428887f7118e) (w 0x25dc4b784170c32 0x1c3438887131316 0x2da419086b50dd6 0x22444cd803312b6)) (q (w 0x26dc5188043109e 0x2f2c06a80f101ca 0x267454c816702d6 0x13bc4c489c9134a) (w 0xbac4a382f5049a 0x5c44958335122a 0xbac48e89ba8953 0x12a41a7833d1206))) (q (q (w 0x1c444c944ab82e2 0x264c53382fa89df 0x1e6e32c869285f7 0x29b24d2c76b1259) (w 0xa1c53386b50d72 0x7cc494891d0706 0xa640b4801703fe 0x26ee17583070612)) (q (w 0xd7c4c986b901a5 0x7fc4dd839d06b6 0xbac18383090532 0x1ad4549839c9377) (w 0xc841938a7506b6 0x5c4dd800f0066 0x5a418483070532 0x7fc48e82eb1252)))) (q (q (q (w 0x13742b189a89377 0x13cc3f7882f0fca 0x131428980410826 0xc8449182b70b26) (w 0x299c11f86b50e26 0x1bb41a7833d1206 0x2ac45554a358d9e 0x240c4948a35946a)) (q (w 0x1d4c1a7889d067a 0x5744db8921134a 0x24744dd80d501f2 0x7cc255833d1206) (w 0x1b9c2548171069e 0x29b657d83089377 0x105c3e481af09e5 0x1e7448f81911527))) (q (q (w 0x20a440f87a90fe2 0x15b45bb87e70fd2 0xe5440e82a1125a 0x1bbc367888106da) (w 0x2aec4908513098a 0x90c5fd89251246 0x35407c89b71682 0x24745e5824d14da)) (q (w 0x7fc0f9889d039e 0x264c34e82eb064e 0x26d23d4c9290e1a 0x1b9c3d4481d8b3e) (w 0xcf448189bb125e 0x12ac0b884a9069e 0xfd432b85e88f53 0xef444e859313d2))))) (q (q (q (q (w 0x35449482fd1562 0x1fdc48f8925082e 0x24bc49189a51377 0x1bac38687110e26) (w 0xc8435586b50d6e 0x266c490803316d2 0x5ac07280f9136e 0x12ac5e587a902ce)) (q (w 0xcf448e890305d6 0x5c412684a9069e 0x1400181488953 0x12a65b984a88957) (w 0x1b223d4c6e714d9 0x3d423b49e986c2 0x24ac19e89029577 0xd3c19a891495f7))) (q (q (w 0x55c4124afb95f6 0x2c2e48e882585d6 0xef419082b30399 0x2cd615483209667) (w 0x11d433c869314b6 0x1d1c2bf85730b7a 0xe0c53386b50cae 0x1b8c18483071562)) (q (w 0x2c2c494891d05d6 0x5c4254854515f6 0x12a42a2892b134a 0x69451a4b8582e2) (w 0x2af251ac6e30ea6 0x264c53383b71562 0x1d2a55ec6e305d6 0xe455881cd0b66)))) (q (q (q (w 0x1c444dd8321047e 0x227455e86b50d6e 0x2c2c3788929146a 0x14e4490852d1246) (w 0x150c2a28afb1256 0x12a40b0815f01aa 0x5c448e8b85136e 0x5c449589a50dc6)) (q (w 0x264a4ddc4a90a8a 0x55c14e8a358d3a 0x2ac41838305142a 0x1c3417586e313be) (w 0x15145858afa970b 0x1fea585c1710952 0x6a40d7819106da 0x207c3f8879d09e6))) (q (q (w 0x1fa420b87c91052 0x15b45bb89250fce 0x3c44db88810486 0x227434e87a901aa) (w 0x2c2c5018993064e 0x24bc3868b85125a 0x1b3c26286f11376 0x24ac50889211246)) (q (w 0x14e4287891d1252 0x2bec175830f0a5a 0x6a60b884a90a8a 0x1a4a3d4c9471049) (w 0x1fee32b87470b7a 0x1fea412c2b50552 0x209419082ab0572 0xc1c5588a670d6a)))))))) (q (q (q (q (q (q (w 0x25fc3d489c905d6 0x1a4a3fdc5451312 0x125424d85c90e8a 0xaac15c80410862) (w 0x8fc3888321056e 0x1fda020cab114ce 0x1045558abd0d6a 0x1fec0af8161136e)) (q (w 0x26244e48b850f52 0x15144a3897f0a86 0x1ea457d40418a5a 0x15140d4834f02e2) (w 0x2afc17d44318952 0x1ea6175830714ce 0x262a3fdc70d1469 0x29b43fd88258636))) (q (q (w 0x104373897f05d6 0x1bec54949bb8a8a 0x90c0ea89770322 0x1c344fa8327115a) (w 0x1fc43ce876d1316 0xdd42b68829103e 0x2fc444887e70fd2 0x26ec06a80f1136e)) (q (w 0x131402086d10862 0x251c4ea896712de 0x2bec17581a9069e 0x143c2a285390a5a) (w 0x1060a581710952 0xa1c2bd829d09f5 0xeac00f80c9020a 0xc1c1828203074a)))) (q (q (q (w 0x1b8c1c5837907b6 0x5c64388be505d6 0x1d9c2dd879b1365 0xde41ed8b2f056a) (w 0x21dc1d7870d17da 0x21c443282bf02e2 0x2df4191417185d6 0x2412441a98076)) (q (w 0x170419381051756 0x1d2427d86b50af6 0xe941d58287053a 0xc141ed8203003e) (w 0x1b8c1c58379060e 0xbac43882bf049a 0x10c615f83da86eb 0xdd60b8837517c9))) (q (q (w 0x12a61d7870d1325 0x217c0b8837510ee 0x2a0c1a9833d10c2 0x2d3c49541718082) (w 0x277c558437582e2 0x1dcc3b049b385d6 0x26ee5a78872936f 0x9045d9844f176d)) (q (w 0x13c4175803b063e 0x2e0a227c3ab128e 0x256c5508a43007a 0x25dc5b7896716da) (w 0x1aac35c8711115a 0xeac22783230b9e 0x25fc4a38891165e 0x1bdc4dd838905d6))))) (q (q (q (q (w 0xa2c23e87f29407 0x64c0c8866b0d46 0x1e7c3f485fd0bf6 0x20a43e3881f101a) (w 0x209c416882b0826 0x25f415f80bb0f4e 0x231c4a2894712fe 0x2ee2b686d10dea)) (q (w 0x5cc35187b70bf1 0x64426e828d08fe 0x1f9c1b7873f0326 0x20a4415879d1022) (w 0x1e543c7881f100e 0x256c28e81510f22 0x11dc01080150176 0xafc36880db0ada))) (q (q (w 0xdb4127825504a6 0x1ca4463894512fa 0xad4153838b1312 0x1bd41c4889103a2) (w 0x1c4c191824112ee 0x2ee14a83ab05d6 0x1324184802309d5 0xbac05d89670202)) (q (w 0x22b400786e7052a 0x25bc0a0813f0272 0x25fc4a38a03165e 0x43c1ba89bb052a) (w 0x2ee0208a8302e2 0x256c156803d086d 0x25dc5b789670a6a 0x1aac35c8711115a)))) (q (q (q (w 0x1bdc22783230b9e 0x22444a382eb09e2 0x25fc59783ab0712 0x19542e186928517) (w 0x207c415873f06f2 0x36c2b681510f22 0x259c15a81d10da2 0x4fc2908323115a)) (q (w 0xeac145896f0e26 0x26244488b2f0e52 0xdb408782eb12fe 0x2d3c28783890716) (w 0x94c15f89bb0176 0xdd40b880411506 0xbac5d983228177 0xa1c5b18b488517))) (q (q (w 0xeb41d283ab115a 0x25fc439810f0516 0x12fc313845a8517 0xc140d48b36851b) (w 0xbac14589670dd2 0x5045b041a992fe 0x10c418e81a912de 0x1b745a583da8353)) (q (w 0x2a0c15f80bb0352 0x2ee1ba81710082 0x113c3b3859f12dd 0x2fb41ed8b2f056a) (w 0x25fc4c583af0e1a 0x2ec5a782eb10e6 0x10454182bf06ea 0xe405b40bb82e2)))))) (q (q (q (w 0x2c0c5af41a98066 0x145426282568517 0x95e4a3828f01b6 0x4544ee85490619) (w 0x36c368856d0f92 0x256c21b80a312ce 0xad44bb896f04ae 0x1ae43888713047e)) (q (w 0xeac53383210d56 0xe2459789891122 0x21cc175836d0716 0x256a051c94712fe) (w 0x2dfc21842578a32 0x262c15f80a30dce 0x45458140a38952 0x22ac5af81d101b6))) (q (q (w 0x223c4b6896512b2 0xe24597879310e2 0x41400487ae851f 0x2be418383e10406) (w 0x14dc2a083ad051e 0x2b7c4c98a670a1e 0x91c38382950fba 0x2ec1ba80a30dba)) (w 0x94c15f824d05d6 0x28e0b880411506 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(32,12147957801),(39,35187593650201),(41,5152348603591907207675087218352153),(60,25942836127355921462632720756362311845709443399697),(72,5050891977945134058149577388097561),(73,3189150858733221330172583010611119795462086660),(74,73753072152125359902728340),(81,100617461170217),(132,475422776933530231489922539543),(144,118476722705714804257079302),(163,16712122584),(167,103669226351078687398985736),(184,99513923010601),(188,75564874335441879278280861),(198,5801001907481576239178095651897365),(202,837758051981418645),(212,6494006103054195196039),(217,9076874549041927962799),(226,74357424358933738602807430),(245,1053948427489239197),(267,1108016365787996326),(299,9150485846462082768921),(300,9076622340863510519943),(316,1108005919353659590),(325,170155806733202973194740017329525317861384),(326,1040450274668888200),(330,136903694672053),(381,628947895979280484594502320278),(385,103366241058964),(397,1116998269227999352),(400,104465886920854),(404,99517413433477),(426,9076667379610442653856),(444,8633945521841614749856),(446,1053948428361777309),(450,1139539361270186141),(467,1053948428495978655),(472,106115624206489),(509,188188649182078803550041849860),(510,73752592536779443454714057),(548,103064763441275221303656456),(569,73752444949314404689027225),(571,99517748904069),(583,77078245228254011124416646),(596,1148524020133961878),(597,963870386419851397),(611,17282053251296826546201529867038933014),(621,12544200349672429617172),(625,1148524019664019609),(627,990910679573102740),(631,1040435979809628310),(634,12617996333166656798742),(637,139104060407996),(642,999917878962077846),(645,40878264100173257654875705665685463172),(669,9187586568371679437001),(681,77075994711966219677008006),(746,338961948711845626390972220994290364653590),(749,1139547609419448501),(754,129757942939812),(757,1076473570304057478),(768,631424986976117404506795729074),(769,995397782700515474),(783,16711999704),(789,7969745628951496278151),(801,136903694819497),(822,67102393539577835217404049),(844,9408979018605429006527),(845,1148522370866495638),(846,1148546560659218604),(847,9408812373322977894598),(848,63477898215840277578085908837883756606),(855,124806717800596),(869,19608344260406572067310777442180055062),(908,986407080079966358),(913,16712007896),(914,977373488384475176),(923,74357940935341591244529842),(934,3383639),(936,40878426359449179768032505852530466966),(953,140204578291884),(954,1098981675319402643),(956,14647012050793696116740),(957,1121526065158439108),(958,15089733908562725355524),(959,7748447747163028619411),(960,9187347842399472508980),(961,124826092412252981700476978),(965,16711876809),(969,869298644079460476),(971,9002857884217955983533),(972,3186971),(973,130855844028592),(980,5152341179579961632288473840009364),(981,103065279950113134065795094),(982,31149569514820116050613051076321391447882175012884),(984,9076770979995400192147),(985,972895730301067411),(986,9372081014208897974367),(987,21103746043025966306876933333882077218),(988,3416373),(990,3547445),(991,1148555360443285615),(992,3547447),(996,287233222348656069942127542292),(1000,3481929),(1004,14610298737421724516418),(1006,16712106199),(1019,139105000128700),(1021,9408893420522138075286),(1026,139104663568436),(1029,3383655),(1031,3481959),(1034,122060287893664),(1035,1148538865755357343),(1037,9298023808193663434908),(1038,1148536666665402518),(1042,1144050657679876216),(1060,9371950413671753638046),(1103,711649014467035166),(1223,100066833408065),(1224,873782450148483209),(1225,1107989974220185750),(1226,846776247090651269),(1227,103367511432038939215175702),(1228,1148546560793501868),(1229,905330187998216329),(1230,73752444805181622010978437),(1231,3416445),(1232,42374274434318294609939711907092209814),(1233,1071984270166614182),(1234,1135012667737448512),(1235,140203706269907),(1236,139105000128732),(1237,139102986658005),(1238,544759509646406076895413289100),(1239,465521675725584822268471689356),(1240,9408893426020165877905),(1241,9408979016953141584053),(1242,9408839395470833500310),(1243,9408947493954840281260),(1244,56826191963905616159858828),(1246,103366367693365725098336287),(1247,972895730905194646),(1248,1144052856032010294),(1249,73752444949314405024571525),(1250,130304208502836),(1251,130306355986516),(1252,134702322122872),(1253,1139546511787262172),(1254,1134995625105424414),(1255,972864940955320456),(1256,1044934630695026824),(1257,119307280253000),(1258,119305065267224),(1259,1148557009576755388),(1260,8117540287063797440665),(1261,2810197),(1262,1116981226327506974),(1263,1148557005482770607),(1264,1148557007965880501),(1265,1148557007965921461),(1266,103669669072943054303297556),(1267,19608465930100859682899665421626540052),(1268,74357940935336641697374386),(1269,1116981228542558238),(1270,9408979022452780081325),(1271,7969682573058013397022),(1272,106115489988765),(1273,7969813160950237675560),(1274,1148518522240098454),(1275,3416405),(1276,1049444274347180072),(1277,1049444271125954600),(1278,1139544861714432196),(1279,9003074081740625051817),(1280,968378385771675798),(1282,74357461274957479163797654),(1283,139104933036248),(1284,103065538357668497993728060),(1285,2793757),(1286,19275672131039408277628379748389519372),(1287,9076770979996205572246),(1288,977386682523910208),(1289,1144033612632408136),(1290,1148557009576886460),(1291,8080646800015285731463),(1292,36573474423088291454156820),(1293,75869098043205798027665556),(1294,689132662241525788),(1295,1112523260997050516),(1296,8633945523490613739689),(1297,140204444647656),(1298,7822288786995836600404),(1299,106115489931424),(1300,67101249760377172994998414),(1301,120960776216736),(1302,6198795141428650868776),(1303,136905640345652),(1304,9150274193224595308596),(1305,16980345020),(1307,1098981675319574697),(1308,1044934631164813448),(1309,9076622340864785694855),(1310,1144050653183541313),(1311,1053942930132549804),(1312,9408893426019360669856),(1314,106115624304809),(1315,846776247359185044),(1316,1148557008771088559),(1317,9335178535359059861685),(1318,1139548159443738805),(1319,8560185559446818193543),(1320,855784545856962695),(1321,7121267464103099809927),(1322,139104999612573),(1323,1144050652847988823),(1324,1139548710138921132),(1325,1053947328648847525),(1326,1116972980930379896),(1327,139102986543292),(1328,571989054014959262400192364676),(1329,1139511323186667668),(1330,855784546259771542),(1331,1107986125795221654),(1332,810736453880905780),(1333,963858841211682880),(1334,1098977826827509908),(1335,1053963823135441090),(1336,972895730300870806),(1337,139104194724048),(1338,116010759012502),(1339,1139532766012637389),(1340,139104194724016),(1341,1148518522240155798),(1342,140204444647640),(1343,9371806280889343991966),(1344,9372022478413690888366),(1345,83567179071529),(1346,70730130377753786368671904),(1347,1139548160517701811),(1348,1044930232648499336),(1349,8560158544446727987336),(1350,106115624149152),(1351,1139538263033618601),(1352,1139546511787131068),(1354,7969961830873554133145),(1355,968374537145335958),(1356,873798943292711044),(1357,905329639316308104),(1358,9371635123209427206198),(1359,1139516820409262233),(1360,9002984002601856082068),(1361,9002984002601855647877),(1362,136905708339416),(1363,7969714102104837128325),(1364,9003056067342920917156),(1366,21103969179244283185913056284169977878),(1367,1148557009711120606),(1368,1139539361270243502),(1369,74357571820296338467553430),(1370,1098978926540390548),(1371,136904768684215),(1372,62871706505693199774892168),(1373,99517748945029),(1375,4990076947966394960899159742398612),(1376,3514711),(1377,1785067471473744778998824801976342),(1378,1148557009711120574),(1379,74355948493290008633311256),(1380,136905574121703),(1381,136904701436071),(1382,1053948427959009437),(1383,139104933036264),(1384,1099005867595505860),(1385,71939720388251905638662317),(1386,130857454665901),(1387,16712122600),(1388,19275672138467955724088101795205906440),(1389,3547417),(1390,810733700538114069),(1391,136905708339381),(1392,106115489980583),(1393,67102393593621030745907350),(1394,609137230012106097656960704662),(1395,1098981675453816996),(1396,76473819410093227761827990),(1397,8634116660276118233255),(1398,1098981675453817005),(1399,623987069616415668164933943432),(1400,1053946228801650845),(1401,7084401004151520624668),(1402,1139544861714432164),(1403,7379400237759766667285),(1404,1098981675453816965),(1405,136352328237097),(1406,100067638255641),(1407,105565331554329),(1408,9335151507164628361380),(1410,105565331456025),(1411,9224227824150620070042),(1412,6715326459403781218327),(1414,9003056067342920614021),(1415,9298289546961098350748),(1416,73753182904654540808986791),(1417,62871263842383875168911500),(1418,7674624745369370738828),(1419,990910679572709509),(1420,8560262144832692625544),(1421,9003002018649834406089),(1422,63475173286816934754680979),(1423,64383048328718116948459667),(1424,8523260544995784310824),(1425,70729281750956404897071269),(1426,99136972084698533870510150),(1427,1108007568553975958),(1428,53199193175658590463164552),(1429,7969898756287098986644),(1430,1121531562716496053),(1431,1053948428361834670),(1432,623995531359238162279860240532),(1433,8191178623676855869590),(1434,855784546394038422),(1435,614092010897345138692159750264),(1436,9002984003701568995476),(1437,2576083923407838528698169916964895),(1438,130857454641328),(1439,927833343063613574),(1440,1107994922022486151),(1441,2040009),(1442,16712122612),(1443,16712106167),(1446,16712122549),(1447,16711606453),(1448,846789374066394004993301749782),(1449,59489889687646532752506189563539537942),(1450,2039991),(1451,9335151482972352684205),(1452,8633945525689905315985),(1453,6715317451105014849557),(1454,1121530459714142260),(1455,102763306745121808962527257),(1458,73753108942018619318354079),(1459,106115624198304),(1460,40878142366091882490800701903488598160),(1461,84630304899092368748363784),(1464,19608465930102068645621777047547461652),(1465,2040024),(1466,74357129256082150528393366),(1467,841837009925962532695685963796),(1468,2039961),(1469,1053948428294553759),(1470,8633945526239795519653),(1472,1148555360443285663),(1475,103366240837765),(1476,1044953874296242312),(1477,17282053251296826546188019068156821526),(1478,16712122581),(1479,136905708331189),(1480,16712106215),(1481,1144019871287582878),(1482,8633945521841279074461),(1483,963857191877664901),(1484,16711868597),(1485,1053948428361834673),(1487,9076770979996205965510),(1488,7121289988699246035092),(1489,106115020202144),(1490,76473561155681694057406624),(1491,74961333740300457869344888),(1492,124807187701924),(1493,1062976519612530855),(1494,1148555360443490494),(1495,1148555358362935479),(1496,9076766473646993842326),(1498,9372062948129113825311),(1500,990910679036272800),(1501,1139529466739499168),(1502,972895730971967647),(1503,118761685901472),(1504,986407080079655069),(1505,4990052187957052377569906262343814),(1506,5152316417756713909793947861237920),(1507,609136019573621941037767655577),(1508,972865490711134341),(1510,869299193432563872),(1511,71939720212591176588714129),(1512,8633945524588984393873),(1513,1148546560793419921),(1514,56497321874660213834060341062323028036),(1515,1053948428294742176),(1516,2040039),(1517,8633945525140283719837),(1518,1004422026868801712),(1519,9408816864826165182639),(1520,604185468453016533304448647316),(1521,15973556400),(1522,1134990677504892952),(1523,968361891083763848),(1524,8633945526239795462316),(1525,1035937873579024425),(1526,1148524020133937318),(1527,8523251546600475107475),(1528,56497220306621171344277607955120693330),(1529,1144052854018744344),(1530,74357498236005665354096775),(1531,941344690292179076),(1532,631424986976121887214494122144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2604342,get4 s2604342 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2604342 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245205dcb0510c1 0xf7a123c8730676 0x2e2a147c1f9074e 0x27544348417098a) (w 0x18c4391850f0a6e 0x21dc43683a3055b 0x47c5a687010e06 0xafc1c3828f10ae)) (q (w 0x1b743ee886b10e2 0x2e44156886c861b 0xe840fc8857023e 0x217c18683db07c2) (w 0x1b743ee82bf10d6 0x1c043188052855b 0x91c156833b169a 0x93c0b880a30176))) (q (q (w 0x1041268a8304aa 0x24001810480a7 0x2ee01d83228147 0x21cc19a8b4f10bd) (w 0x14c1a68041069e 0x14e28889968083 0x1b3428984c516ed 0x91e2a2829482e3)) (q (w 0x2d9a12ac57b09d1 0xe3c1bf82870756 0xd3c53488eb055b 0xc36020834911f6) (w 0xbc42a9812f0649 0xa4c1d782c9050e 0xdd6157877286df 0xebc1b7c36f07bd)))) (q (q (q (w 0x23ac126876b1202 0x23fc47d834f14d2 0x10c61a48041061a 0x2402227c033001d) (w 0x10c4386847d8ed6 0x1041a4830d11fe 0xe3c1bf8286861b 0x11fe3b588fe8863)) (q (w 0xbcc2848035001d 0x23aa2a9c7130d8e 0x23ec1a78a6917ae 0xc3618680410692) (w 0x113e0b58bc9089d 0x1c404284bd1625 0x92423a8b3f084a 0x165c2ce82870f66))) (q (q (w 0xe941d5844f0066 0xc94193850b075a 0x59c0b58bc90aa6 0x142e389852d0266) (w 0x81c4bf82ad1311 0x10447e83411256 0x37c5bb4553861a 0xe7a3c8c6d50b9f)) (q (w 0x1e423cac27b0502 0x1e9e262899713b6 0x17342e5884915dd 0x14444ad84bf1336) (w 0x25fc5ed88910f4e 0x43c2788207128e 0x1bdc3a984d5024a 0x1cec09588ad0b26))))) (q (q (q (q (w 0x22423f9c8fd0f5f 0x1fcc28787a717b6 0x24ac103897f0aa6 0x43c02088fd0682) (w 0x4ac45685930dee 0x81c4bf8bd7061a 0x10447e83411256 0xabc5624553861a)) (q (w 0x1b043b047a78862 0xebc1b783dc8fe7 0x25fc12685531316 0x23f41a0892b040e) (w 0xa1a1b7c30d0082 0xf7c34983a50542 0x209e2e986068aa7 0xe7c1788bc30c3a))) (q (q (w 0x126c25085530526 0x25fc12684b30b96 0x1e5447e83411256 0x24ac4bf8bd70082) (w 0x11d402088fd0682 0x15ec2be85790ae2 0x3dc0b6801909ce 0x2a641b789670a72)) (q (w 0x81c4a3897f025e 0x10447e83411256 0x2cd41ef436f861a 0x12fc5b4482b8756) (w 0xa1c1508bab0986 0xc9c3a883a507a2 0x135408582f3064a 0x59c4bf882b06fa)))) (q (q (q (w 0xbe23a8c2071792 0x1e843dd8093042a 0x1f3c3e9881f100e 0x105c30e89768127) (w 0x129c1fa84430bc6 0x8564ad85cd09ca 0x12cc2e584a10aa5 0x6ac1ac87b68887)) (q (w 0x94405780ad00f6 0x20cc3dd875b05f2 0x207c40387870f86 0x25dc3e787d30126) (w 0x178c309861d042a 0x17342d884a70a96 0x25f42218a6f0b8e 0x13c44638945128e))) (q (q (w 0x1b4c1b686f70ea6 0x164c21889890e52 0xdf444888ad03a6 0x23f41a0892b12fe) (w 0xa6415080938082 0x1acc36282870512 0xeb41d283d105c2 0xc9c53a884f0742)) (q (w 0x113c4c8899b0642 0x10c3a8896701ce 0x9340b3816b01aa 0x81c1b7882b128e) (w 0x23f41a0892b12fe 0x642056c30d0082 0x19a43ad81a7035a 0x25dc30e85d30c0e)))))) (q (q (q (q (q (w 0x265c2798413082e 0x69e26286f70b26 0x6ae14982f1073d 0x22b41d683df064a) (w 0x1fc4418879d034e 0x1f9c3f48829103e 0x131406f856d16ee 0x143c29c89d312ce)) (q (w 0x26243698729015a 0xdb41be84311122 0x81c1b7882b12fe 0x10447e83411256) (w 0x13145b840ad861a 0x25fc0568bd6834f 0x23f41a0892b040e 0x6aa056c30d0082))) (q (q (w 0xf7c192837d0862 0x2b44c583af07ba 0x24ac103897f1056 0xc3402088fd0682) (w 0xb2421840ad86de 0xd04495897f1312 0x262c3d7804111fa 0x81c1ee83df0e1a)) (q (w 0x2b418e83411256 0x6ae020830d11fa 0x5b40d6c01909d5 0x94635c86ab01ee) (w 0x2a6412881ab12cd 0xd044958207128e 0xc34056804111fa 0xa845fb8bc48357)))) (q (q (q (w 0xc841d283d1050e 0xdf408580090492 0xb8626a882b12fe 0x2ba1acc97f17ad) (w 0x17ec3db824f00f6 0x1e1c41988110eb6 0x1f3c3e9881f100e 0x1a9417282150a96)) (q (w 0x129c25d8a6f08ea 0x25f45e284430126 0x1ca44638945128e 0x105c30c84311312) (w 0x262c2c9897712b6 0xdf444888ad03a6 0x23f41a0892b12fe 0xa2414c82a10082))) (q (q (w 0xeb41d283d1050e 0x266c190884f0742 0x259c073844f1322 0x934415835905c2) (w 0x1adc355894712fe 0x1c4438686eb0d72 0x59c06a8bc9015a 0x81c0d5816b0086)) (q (w 0x10447e83411256 0x105c2794093861a 0x22442e78988815f 0x1f94164837d0862) (w 0xf741ef87ef105e 0x25fc087831d09f2 0x1c444bb84170dd6 0xc820d5c4c50daa))))) (q (q (q (q (w 0x22b411681d3875a 0x13cc3aa85930bfa 0x1f9c41487f1101a 0x10c444889890f22) (w 0x131420b897f06fa 0x25fc0d5882b17ae 0x1864386898b0dd6 0x274c4b3871112ee)) (q (w 0x2b4049850f0a72 0x23f41a0892b040e 0x25ba049c30d0082 0x24ac10380930a16) (w 0x25fc4a388fd0682 0x24e1868041049a 0x24c2a28707028d 0x2b63e387a28127))) (q (q (w 0x6ae47e833d11d1 0x6ac1a4832f1229 0x8560208b730357 0x8520a3c701028d) (w 0x10404981ab0a8a 0x85636c8b5c8127 0x23f2127c6d90fb9 0x21ca144c85d06a6)) (q (w 0xa24170c349068e 0x2d7c5178b448513 0x20a43f38b4311e2 0x2b7408a81510f1e) (w 0x7e4101889910fa 0x23ac0278253039e 0xcec4748707069a 0x23fa129c5150082)))) (q (q (q (w 0x2d1c2c981150baa 0x240444c84310f02 0xebc1d683ab11ee 0xf7c1f08b950122) (w 0xafc19d88e911f6 0x21741a688eb009e 0x94c02080930512 0x23a43838b8d11e6)) (q (w 0x24c144885d0676 0x24c14482150082 0x2d1c42f404f8082 0xd1c0208289065e) (w 0xa2436c8093009e 0x295a020c0930082 0x10a4146404f8de2 0x1d8c33b87728123))) (q (q (w 0x4ac4fa40938ece 0x2e6c5eb421585d6 0x1af42f4425386f2 0xa1c1dd8762851b) (w 0x19343a442bf8ee6 0xf741838be10d82 0x1ad43b342e58716 0xbbc0a4430d8eca)) (q (w 0x128c2f5431d85d6 0xd3601c8b3e865f 0x1a021acc6530e71 0xfbc21c436f8c9e) (w 0x10d61f784348873 0x134a219c3ef0865 0xfb4208444387e2 0x113e29489be8823))))))) (q (q (q (q (q (q (w 0x2a0221bc3ef086d 0x1b7457344d38c9e 0x154e38389928a17 0x2b7a2e7c6dd1569) (w 0x1d0c58745d58e0e 0x1a062938a948bd7 0x27b22e8c6490ba1 0x4ec52946a58dc6)) (q (w 0x1d0e3728aa88e73 0x2c323a8c6df1601 0x1ba423947658dca 0x1d9e08a8b5088e7) (w 0x2d5a3c0c6d116ed 0xfb45424787872a 0x1e863888ae48f3b 0x286a3d1c27f15a5))) (q (q (w 0x46408447af8d5a 0x1ede0fa8bd08213 0x29820e2c6b90389 0x1bec36547bb87de) (w 0x1a8637a86a08d97 0x2f3a300c70d0c01 0x299c55f47c383ea 0x1f4e39689a08f9f)) (q (w 0x23f3c6e317a9 0x1e2406340018eee 0x1dde3ea8460818f 0x11823c4c7d708c1) (w 0x1f7c23047d58fb6 0x174640485d088c3 0x1aa641488190d51 0x31a3cfc7c70f3d)))) (q (q (q (w 0x20843bb40c78f8e 0x641180008eef 0x1f523c4c8230f11 0x1f143d247c79026) (w 0x1f164a1800e8f4b 0x3a235c46b001d 0xfb400743f187e2 0x1f5645d800e87db)) (q (w 0x3a1f1c3e3001d 0xfcc00743ef87de 0x1196232800e87e7 0x3a238c471001d) (w 0x24cc00747d791aa 0x1f7e49b800e8fb7 0x3a3f4c91d001d 0x253c00747ef9296))) (q (q (w 0x202649d800e900f 0x3a409c907001d 0x21940074819927e 0x2086477800e903f) (w 0x3a411c847001d 0x3423a400f9106 0x1e0038474801b 0x2be2005c00b08e9)) (q (w 0x8442e844758dba 0x1e1e37187868ba3 0x1e9a3d0c7a10641 0x1c343e947a787a2) (w 0x4bc09287e88fa7 0x24602e80909053 0x12fc416c6331631 0x2c0068a5c905f))))) (q (q (q (q (w 0x1172419c97f000e 0x211e31984bf080e 0x2126097812507d9 0x2196097812514b9) (w 0x8ec441c7110c19 0x1cc4168839a911f 0x195c27d87470d2e 0xe72455c6350dbe)) (q (w 0xc242f182ed0cb6 0x88437386af0606 0x1eb43e448bb8c6a 0x131406f83770f22) (w 0x1a323d6c56d082e 0x2a46ac6590976 0xc1a477c5990b46 0x1b0439a8a6d073a))) (q (q (w 0x8841778308920f 0x24ce34e869a923b 0x12fc49bc64108b5 0xce41a288e89277) (w 0x23c420b88f6927f 0x251e337868e9287 0xae41e2494b8c52 0x253e3968aaf0ec6)) (q (w 0x25663b8834511fd 0xbac4c8c21f0611 0x26324d0c6e31337 0x265a4ddc7710ede) (w 0x241a4dfc6f10a26 0x12cc2e249078d5a 0xfb24f6c5a313b7 0x139c4ec8a03899a)))) (q (q (q (w 0xc8c1dc8a5a9437 0x18a44d1827504e6 0x28d611d870d0cde 0x1eb628886fb0f59) (w 0x290e09781250fad 0x19bc529c23b0c11 0x295e38686350ba6 0xf7a1bac29306e9)) (q (w 0x10c43d38a618766 0xb1c1698be88f4f 0xf7a537c3e107ba 0x10c41638a818756) (w 0x1e9c1ee4a8394de 0x2a160d483268f4f 0x2962549c01f0609 0xa5e27d874b052e))) (q (q (w 0xa1a52cc72d0ec5 0x1f7a169c2d3058e 0x1afc2844a9581d2 0x5e617681789533) (w 0x2aa633485890ebd 0x2aae48c83b51135 0x2aac1d683af1161 0x2ad6245808e9557)) (q (w 0x1fa2117c22f0bf5 0x17ee003800b001a 0x261c003800b100d 0xf661d683d8957b) (w 0x2e9a4e1c6e91385 0x197c50a4abf8282 0x2b96175830695a7 0x2ac2577c3c114b1)))))) (q (q (q (q (q (w 0x24a57cc64f056a 0x2c061d783db070e 0x2c0e1c583891125 0x2c2e371838b15c9) (w 0x2b9a586c66f0d29 0xf6a587c6e30716 0x19bc1864b13875e 0x2cd637489689633)) (q (w 0x2cd259fc02307d9 0x1c4c4c94b358dc6 0x6d41ab81749693 0x24a42fd41758362) (w 0xd5e33a8aae836b 0x17ee371839515a5 0xa925a5c00d07dd 0x9043044b4d8cbe))) (q (q (w 0xb540494b518ce6 0x2c0638683af1602 0x34003800b1011 0xeac1ed496d92da) (w 0x1c4c55f850696af 0x1ba40768aa096bb 0x17ec34e876296c3 0x26640494b638e5a)) (q (w 0xb244cc89b696d3 0x1cbc41949b785aa 0x189c3378b3c96db 0x2dc633789b716df) (w 0x183a5bbc7310e91 0x197c3a44b7f8ce6 0x2e161438ab11707 0x2cfa5cdc3f50889)))) (q (q (q (w 0x3455e4b9d8016 0xae45974abd930e 0x7d43db87c316b2 0xb54164828683eb) (w 0x194c3af89868f6f 0x17ec4cc47c38c9e 0x6660cc8104974f 0x2eae07f8101001d)) (q (w 0x2d2e20f84271695 0xfba5d9c2cb0179 0x3b45d54bb781da 0x116c00c84529757) (w 0x2f1607684ea9787 0x1412549ca93060d 0xfc25e5c4270282 0x19dc3b04bcf89a2))) (q (q (w 0xb2c04d80bc97a3 0x3fc578830697ab 0x2f86380871a97b7 0x1e02089c1131149) (w 0x4c05e4be981b6 0x8cc1914bf7817e 0x2ff62d4850297f7 0x18225ffc6cf034d)) (q (w 0x2b2e38086071596 0x1c7a1acc36706b1 0x23a600c7050a66 0x300e05e80bf0026) (w 0x1694602c4af0b95 0x302624d8438980f 0x42a605c6db09d5 0x23845d24c0d8956))))) (q (q (q (q (w 0x1dac4734ba58dbe 0x19407a816c981f 0x26641c38ba09823 0xb9637182e49743) (w 0x290a609c5db11c9 0x3056175815308ee 0x239a60bc77111c5 0x16d43a54c198eda)) (q (w 0x30763b788e29837 0xbac499829d1429 0xc9260fc6e315ce 0x1ad43988a67078e) (w 0x1b8c3fb43c785d6 0xc1c0a98c1f078e 0x7cc37182eb11c2 0x1c1c60e4c21840e))) (q (q (w 0x239c60a8a671847 0x23446108ab11366 0x1b2260ac8e1040e 0x3942b985d70886) (w 0x1ea457387490e96 0x1b8c17588e105f6 0xf2c26a8c23078e 0xbee47384f1034a)) (q (w 0xf1e3928a2d02cd 0x5ac07280330fad 0x14b419387a9133a 0x175e17588e10e26) (w 0x1c961758c23064d 0xcc0b585451839 0x39407a87d70e4a 0x308c3e74725982a)))) (q (q (q (w 0x238417d88970e4a 0xf2c2eb88db11ce 0xbd460a83c70dc6 0xf1e470825285f7) (w 0x234417d89b3183d 0xbee60a88e1078e 0xbac17d8abb1485 0x15143838a0685f7)) (q (w 0x175e36f89a8878f 0x1c343d347258e5e 0xab45eb47a7875e 0x23443e7c207055b) (w 0x23341e388e3068a 0xf7217dc8e105f6 0x238a1e3c38b174a 0x23341998a0796f2))) (q (q (w 0xf1e17d88cf078e 0x263e468898f140d 0x263a1e3c2fb078e 0xbee17d83c7040e) (w 0x151436c8a7d1831 0x234417d88e5078f 0x81c4688c17040e 0x23924c7c2fb11ca)) (q (w 0x238a503c2fb0ee2 0xbec4728a07078e 0x281e2a28722878f 0x26da516c13302cd) (w 0x238a5d2c7090cde 0x1a244678a070666 0x23341ae89b7178e 0x1edc1d483dd165e)))))))) (q (q (q (q (q (q (q (w 0x23445d282c9131e 0x233a4dbc8e1078e 0x1c0438688e30666 0xf7459788cd136e) (w 0x238416487b70752 0x26de1e388d1131e 0x23945bc876b11c5 0xccc4664c1585f6)) (q (w 0x30663b588e4982f 0x14242ce80350869 0x305c4674c1d8a0e 0x2fd60198bf4982f) (w 0xebc1d98b2f182d 0x26dc47083df07c2 0x15140a349b791c6 0xf1c468898f136e))) (q (q (w 0xbe20a3cc1511ce 0x235a1e3c2130f7a 0x4cc283498f8c6e 0x305611f8320936f) (w 0x5b260bc66509f5 0x29d42844c1f80c2 0x2fe41be4c218266 0x1741f84bf9871a)) (q (w 0x141c24d84349847 0xe2c32b8a14984b 0x26641ee4c278dc6 0x47c4df4c299746) (w 0x235c30a88dc9857 0x59c018816c985b 0x30c635785e6985f 0x179a197c32f0ed1)))) (q (q (q (w 0x732619c6ab0d6e 0x1b0419740a5814a 0x30d636b8b44865f 0x30de32d82270bc5) (w 0x14a60cc38b1831 0x1d340294c39823e 0x1d3c2ef84ec9877 0xc0c18386c10d8e)) (q (w 0x1d3e2e985e28bbf 0x11da0d9c2b90365 0x13242844c3d8202 0x310620184e6987f) (w 0xbac38380bb0aa5 0x23345a788e28177 0x2c161a18351160a 0x2fb2621c41709e9))) (q (q (w 0x1fce120867d0fe6 0x1c7a622c03b0491 0xec3eb4c478db6 0x312619283230192) (w 0x236c467811909ed 0x2d12625c7050e0e 0x313636c86571396 0x69a627c4c909c9)) (q (w 0x14bc3904c518dee 0x6cc3b9452f8c6e 0x314e34e830d0ec6 0x239262ac0fb08ed) (w 0x31245724c5793c6 0x69a624c2eb1526 0x13a446c856d01b6 0x51435f851b0192))))) (q (q (q (q (w 0x167c3b086ef11b6 0x23740fc85890b6a 0x314c08781b3047e 0x1c345f687f306aa) (w 0xe1c3738bdf0952 0x2394366838910f6 0x233c1d582eb0716 0x2cbc0a3885b067e)) (q (w 0x14d458d46ef91c2 0x1bbc60c88e69637 0x2f7e3b388968ddf 0x2d4e3a6880b16a5) (w 0x238c60cc53716e5 0x2f7a62dc6ef18b3 0xb2446b88dd051e 0x1d344708b431722))) (q (q (w 0x15b426284dd0fca 0x216c28a86d101b6 0x23763ee88db028e 0x43c08c84a9119d) (w 0x235c0ee805102a2 0x29f45e98541107a 0x1fb456d88dd11ce 0x36c36884c509ba)) (q (w 0x316c46c85150ada 0x1bbc47187dd11b6 0xe1c1c5887b11ca 0x216c4708389165e) (w 0xc32377c6e7028e 0xf741ed85b9055e 0x1e5c3b948dd8766 0x1a243af47978d82)))) (q (q (q (w 0x23743cb87010e3a 0x1a2637386ef14fa 0x54437f8c3b0f19 0x35408a81d7119e) (w 0xf745d08897075e 0x1bbc2c485b90b4e 0x51c42d80510a2a 0x1e5e4708bd3107a)) (q (w 0x21ec08c80db0515 0xebc0e78203119e 0x216c28a83db07c2 0x1c34624428b828e) (w 0x1e5c34448dd875e 0x2f4c41e80510516 0xcfc4718a7d11c2 0x216c37788dd119e))) (q (q (w 0x1d22145c6e7028e 0x23943968a590d32 0x1c04470828b0f2e 0x236c53e854111ae) (w 0x233c19f88e30fba 0x51c42d86ef11ba 0x14dc46c428b8dce 0xcfc4718a7d0516)) (q (w 0x51c42d88dd119e 0x542145c6ef0dce 0x20f443d805101b6 0x216c0e782090406) (w 0x164c61d4689828e 0x7e434488970f1a 0x75c0a846898dee 0x20f456d80d500a2)))))) (q (q (q (q (q (w 0xd8c16e87f9060e 0x6942c983c900a6 0x239c37b86ef0dce 0x216c08c830f0516) (w 0x2d12029c2ab028e 0x14c44b8b650d76 0x46434483dd07c2 0x1bbc0a3885b11c2)) (q (w 0x236c2a088d70a1e 0xa2c47386e70fba 0x45434483e086c7 0xeb41d2889714b6) (w 0x233c3838ae71892 0x150446d88d706c6 0x51c42d88e10fba 0xa2c47386ef0dce))) (q (q (w 0xa7455943638a1e 0x1d2c27d86b50e62 0x299c591469995ce 0xcfc4678ae71892) (w 0x51c42d836311c6 0x1e5e47086e70dde 0x236c08a8593034d 0x23942b687970e26)) (q (w 0x41444b80c90d32 0x80c0fc85bf10f6 0x1bb4367850f11c2 0xbac549828b11ce) (w 0xcfc4678ae501aa 0x216c46c836311c6 0x1a6637786e7028e 0xde4376c3a514b5)))) (q (q (q (w 0x2b9c470869907ba 0xd8c471833f119e 0x1bbc0a3885b11b2 0x23845be43638dce) (w 0xde637786e715ce 0xc8434cc2a90491 0x41400480c90f2f 0xf741ed87110406)) (q (w 0x2b9454983791892 0x1bbc373814705d6 0xf74344898e86f3 0x1454391828b11ce) (w 0x1f7446d811911b2 0xde4467833f11c6 0x1bbc1b1814710b6 0x1e0460946898dce))) (q (q (w 0xc1c06a820310f6 0x312c3f889f70dde 0x1a245b288970b26 0x239c37c88e10d76) (w 0x236c28a84c50516 0x238c38f88d90fba 0x1b9c1bc88cf067e 0x20f60a3885b06c6)) (q (w 0xf8431b805311ad 0x1a245b28897107a 0x1c8c46d86bb0a2a 0xcfc47187dd0e3e) (w 0x23641b18379119e 0x1b9c0a3885b11c2 0xd8e60c80538dde 0x111a1bcc6ed15cd))))) (q (q (q (q (w 0xcfc62c46378f96 0x1a260a3885b119e 0x1a5a376c57b09f5 0x2df4573483d897e) (w 0x1bbc37388e10d12 0xa2c607468980a6 0x31242bd8a908517 0xcfc14588cf11ca)) (q (w 0x216c344836311c6 0x14c37786e7028e 0xa2e36c8b4480a7 0x233c1a58b5511c5) (w 0x216c02988cd0662 0x53427c4053828e 0x1fac3a687d1088a 0x53626284df0fca))) (q (q (w 0x2bb21b1c2091505 0x2c1446846898726 0x14e0a3885b00a6 0x1bbe2ce84af0b89) (w 0x14a446cc4bf0b95 0x237608c84f891b7 0x130c22080511089 0x21161f283e7094e)) (q (w 0xf841ee836514b5 0x139401084e8931f 0x2a4610385c69507 0x2a9a559c1ff0b8d) (w 0xbbc59f4aa780c6 0x2372582c303060e 0x1bfc1f483e70a2a 0x2d1633b830c9647)))) (q (q (q (w 0x2d9618682bb0399 0x27625bec6e509d1 0x130c2e449d98a72 0x2f7e25f893097a7) (w 0x19ec607c4210c0d 0x8841814c138e12 0x1c24337875e9877 0x312e04389ac9893)) (q (w 0x175a62cc6df0e8d 0x168c1864c5b8e5a 0xf8a62fc67518bb 0x12cc630c00d000e) (w 0x319619c891a98c7 0xc0a3fbc6df0fed 0x81c0b3498f931e 0x31a6373891c98cf))) (q (q (w 0x13ea635c29d0455 0x31be32b8c6d8722 0x2812638c2d9153d 0xf9c1174a058e1e) (w 0x12ec631422f87d6 0x31ce2d3830c98c7 0xc3263ac6e71525 0x1d222d7c6750b5e)) (q (w 0x199436f872d071e 0x21164228bde98ef 0x9525efc72d14a9 0x1b844d442558dc2) (w 0x18c438d49a98af6 0x31ee31c872298f3 0x31f6283849b0a11 0x297a5f0c63d17c1))))))) (q (q (q (q (q (q (w 0x14ac5074a5f8afe 0x7bc0348162941f 0x31fe0f9816683df 0x13aa507c705141d) (w 0x311a640c4e9090e 0xb6c0604c478a7e 0x1bf430c822e9907 0x321633a830c845f)) (q (w 0xda61b483650ec5 0x318a643c7010515 0xe841ef4c639282 0x322e02088d29913) (w 0x288a646c57909cd 0x7dc2e54c8f8dba 0x140c01e85069923 0x10b621685049927))) (q (q (w 0x1f7264ac7050e39 0x37426f47dd8dae 0x325e1f283e90daa 0x1aec64cc2210611) (w 0x35431f871d1937 0xf941f486d109be 0x203c11788d30dba 0x27dc64b88ed0fea)) (q (w 0x14dc49a8b230fe2 0x24c4287854510c6 0x1b94550422f8a82 0x2a86258845c9263) (w 0x30ea591c05b02c5 0x1afc6494c9d8716 0x1dbc48d4c9f8d6a 0x328e17186a89943)))) (q (q (q (w 0x329625b83ff08a9 0x241246dc59f11b5 0xe2c5194ca7867e 0x32ae1c58a269953) (w 0xcf419982fb11da 0xb6452042fb840e 0x1dac476894d1746 0x252419e8333028e)) (q (w 0x51e4a0820705f6 0x319217dc1f30b91 0x24146538863028e 0x740ce88ba828f) (w 0x122432b841101ea 0x1b9c11085e70bc6 0x318e0058c629483 0x173439784bb0966))) (q (q (w 0x31964a086570e8e 0x3102653c4c913b1 0x285c0054c4181f2 0x167c2e24a17889e) (w 0x32be26684e8995b 0xf7a630c00b18c1 0x32c6162826f0562 0x318a659c65716ed)) (q (w 0x318e24184b31282 0x10b2630c94118c1 0x194423442d8262 0x109c6528a16996b) (w 0x24c2213c05d0262 0x174c2f34a17899a 0x16643998560994b 0x125c24c830c996f))))) (q (q (q (q (w 0x32ee20184529973 0x121427286bf0e8d 0x172a65ec6e10902 0x169c6484cbf840e) (w 0x51c5b989449923 0x330e2678c929983 0x24f2552c6391549 0x1b744a4822f1722)) (q (w 0x1fc44fb8c9711da 0x1bfc1f383e911ba 0x218c482852b1272 0x143c29b89350a8a) (w 0x8be0a389451982 0xa1c35e82910ea1 0xabc5588cb30e92 0x195c318868d0d2e))) (q (q (w 0x8bc36e8941108a 0x27dc3e88c9711da 0x1bfc46e87f10fea 0x151449c893510c6) (w 0x3304287852b0a6e 0xfa41f38147128a 0x1c142974147920a 0xf9e2688a04845f)) (q (w 0x1a521f4c3971465 0x18cc65d452f8962 0x1a3a422c41f0962 0x19d434649058cf2) (w 0x24e621a8502926b 0x24f61c480f11875 0x28160fe80f1033d 0x313a620c53d1881)))) (q (q (q (w 0x133c2834c4f8806 0x32ee37284e4992f 0xc9a660c57909c9 0x31ac2f04cc585e6) (w 0x331e35886c30bce 0x2f1a664c23b04e5 0x2e943db82d905e2 0x253438683af07be)) (q (w 0x250415689490ed6 0x24d46304bc7828e 0x31942bf857318c6 0x25344a486df0cae) (w 0x2f1c48d876f0ee2 0x1b142da8c5298c7 0x17942f087470532 0x1b7c39686570fee))) (q (q (w 0x1dc44a689490e1a 0x318c103891b0ede 0x285a631c1471282 0x1740b54a1781ce) (w 0x2adc4a24c65825e 0x322a55bc14718c6 0x27f255bcab70c6a 0x1f3c48d49fd8dbe)) (q (w 0x25043b5876f1292 0x81c5e347cf828e 0x1d7c33a8c60978f 0x1d1c2d9857f0ae6) (w 0x252436f872d0cae 0x1c345e3891b0ee2 0x1f3e3e7894d028e 0xf044fa86c10ec5)))))) (q (q (q (q (q (w 0x1f3e3e78ab69293 0x2ade36c8b47028d 0x246a3e7c7cf128a 0x1b1c1924bc7978e) (w 0x15ec37084e498c3 0x2f1e1a28bc698c7 0xc22665c23b064d 0x2532666c0f90dd2)) (q (w 0xd4610494d9942 0xc9a610c7130066 0x1b9c1844ca18d8a 0x3941844ccf85d6) (w 0x5aa668c6e70442 0x33562a18cd380d6 0x251266bc29304ed 0x33444768ab7178e))) (q (q (w 0x104469814705e6 0x196c168883c99b3 0xf8e66c83e299b7 0x8c6678bc711d9) (w 0x25143e781470042 0xe944a648ed956e 0x9d410e8a5b0d3a 0x8e402d832104e6)) (q (w 0x234c476884907c6 0x1f3c0a389410082 0x322c31a8ab7128a 0x1f3e0ff816287c7) (w 0x17fa1abc5a306ad 0xf0419545ff845a 0x88466748d38e1a 0x1c00687de91db)))) (q (q (q (w 0x5e24a0c9650016 0x3d43ef41798776 0x10bc5e7494d81ca 0x259638785050a0e) (w 0x2ade2c080830339 0x2f1e11082ed0609 0x1a3a510c2c11441 0x13ec1c28673058a)) (q (w 0x8dc1628274979f 0x336638883229917 0x117424e80350871 0x1c243034cdd88a6) (w 0x182c387843299bf 0x1c243074ce18c12 0x8c1154ce38cde 0x339e1cb888099cb))) (q (q (w 0x1df2674c5d3111d 0x207a675c0d701c2 0x21c4003800b001a 0xd961b2818699db) (w 0xa84677c35b050d 0x9b2678c74b0e8e 0x9b2009c01b0026 0x313a679c01f002a)) (q (w 0x133c5fe4c4f8dca 0xd940e34bfd8e16 0xd9607a8a6c838f 0x33d6099852d0a09) (w 0xff2674c62319d1 0x1b041aa43fd8af2 0xebc1ee837d17f2 0x18e445943558e1a))))) (q (q (q (q (w 0x18c48e87d497f3 0x2aec3ea491d80b6 0x33de175812f024a 0x1c7267cc54114f9) (w 0x1c1c36e8cfb8c72 0x33fe1d58bfa99fb 0x1422680c3f50bc9 0x17742394d038266)) (q (w 0x4044c845dd999a 0x50451d4d058dd2 0x2d3c3b588c69477 0x34263b888b89a0f) (w 0x231a67ac59f19e9 0x34365a78d0b8ee2 0x343e5a78353118d 0x8cc12f8b2f0609))) (q (q (w 0x343445c8bed118a 0x97e1758d071196 0x216412f8d0f1165 0x22e425486e719ee) (w 0x97e68388cb1a1a 0x232467bc221161d 0x26cc3fb4d0784be 0x22ca686c72d118a)) (q (w 0x341e6838d0f8082 0x3434688c76f1195 0x97c4648b4f118e 0x22e212fcd071172) (w 0x3d44d04d078ede 0x344e35880d29a1b 0x345607280f50fa9 0xc14371876d1191)))) (q (q (q (w 0xe941ad88cb1172 0x232268bc2eb0772 0xc141ca8b2f1a12 0x88468b82870dce) (w 0xbac4c98a67118a 0x9ca684cb4f118e 0x22e268bc21f002a 0x8641bc869d1a22)) (q (w 0x9cc13a830105fa 0xc6468b87d50062 0x97c5a788c7118a 0x1dc446443018192) (w 0x31d21bcc5e50cae 0x841bc88b9165e 0xec11987d5043e 0x342406483010646))) (q (q (w 0x2d3c46382eb118a 0xc44e8430184be 0x32418f8d170faa 0x299212fc30104be) (w 0xc1459783798756 0x1aac17588c50442 0x231c683825f0602 0xc0438688cb169e)) (q (w 0x8e4067814484bf 0x97e12f88ec8603 0x2f8a10bc241042d 0x81405f47d58cde) (w 0x97c68749d18986 0x2d3e610816a84bf 0xaac14383670fed 0x81c1f083dd0f0e))))))))) (q (q (q (q (q (q (q (q (w 0x22e2610c8c50716 0x97c45b8c210672 0x22e419a8bf89843 0x22dc39185db0716) (w 0x1b1c184433584be 0x22dc19e88b298eb 0xcd44638d0784be 0xf845e38a209a13)) (q (w 0xce445c838b040e 0x97c45b88c51a12 0xcd619a88c70dc6 0xcd42a28c21118d) (w 0x308619f8858866b 0x342612f88b7066a 0x2b0a376c6570dd9 0x22f426283a1082e))) (q (q (w 0x150408c88bf07ba 0x230c28785370b7e 0x1c0c3918a4b1182 0xe2c56f86b50e0a) (w 0x97c45b820f041a 0x231c19a88590dc6 0x1ad43fb420d9a12 0x83419b88b89497)) (q (w 0xcd442c825f116e 0x97c19d88b6841b 0x8345fc833510b2 0x1d42106cd09118e) (w 0x7c41ee4335844e 0x1324291893083e3 0x34263848ac497f3 0x2e3a688c21904dd)))) (q (q (q (w 0x22dc37e88c30dd6 0x122420846fd84be 0x1aa43f888dc971f 0x22fc39486d1098a) (w 0x1c0428785371196 0x281c38e872310b2 0x97c45b8211041e 0x105c37e820d1192)) (q (w 0x2e444618b43117a 0x83e5cc88c10dba 0x83e107863f1a1d 0x83610688c91a16) (w 0x2dfa108cd151239 0x13345b046fd846e 0x182c24a8ce0917b 0x1b9c1bd8bc6917f))) (q (q (w 0x1b9c02d82109183 0x288431a82771842 0x22dc46282211182 0x22e410788c704be) (w 0x14c4213420d841a 0x231c1068d068423 0x26645b3420d841e 0x83e6148ba3165e)) (q (w 0x81c12fc3af1519 0x22cc45c876b1196 0x230e0978b22884f 0x22ca465c7071719) (w 0x24c2459c34719f6 0xd2c463491d8a6a 0x14be33a852e9647 0x22d25b0c22304ed))))) (q (q (q (q (w 0x231a5b3c20d0662 0x83445a8b790666 0x2e4631c8ad696ff 0x22d41a48345084d) (w 0x109e5bf88b7041a 0x2b5a610c639140d 0x2dfc45b8ad78e0e 0x231c3188427118e)) (q (w 0x1c1c3904427884e 0x109c5b388588e43 0x30a631c8a2296ff 0x22ce10688b31169) (w 0x22ca670c7070e39 0x1c1c21388590db2 0x21645918b7f116e 0x109e10688b5084e))) (q (q (w 0xccc45b88c50559 0x83445a83451172 0x22d41a288b9040e 0x150c51548b3841a) (w 0x23162a18b2a9173 0x22d41a588b310b1 0x231c21388c9041a 0x22ce3838cfa841b)) (q (w 0x83245ac5830e95 0x21665b3885916f2 0x1b5c42c8b47116d 0x83610684271192) (w 0x10c2213c1f3102d 0x1ac0b248178cee 0x216624b85cc82cb 0x1732395c72b0d51)))) (q (q (q (w 0x85a45bc4bf0a6a 0x18c0b642178e22 0xf9e09383e6918f 0x1a5a464c0230821) (w 0x172a515c65d0976 0x2cae1028b238986 0x17421f1c3e310c5 0x3e44a643eb87d6)) (q (w 0x218e2918c4e8ba3 0xf9a4a6c53d142d 0x14d441743e78a62 0x2462a18090905f) (w 0x2c6a344c6e70d11 0x120c65e4a178dca 0x2d1e36f8cb29637 0x28ea5b3c5431969))) (q (q (w 0x18a46454a3b8e26 0x28161c48a0496ff 0x211255bc201156d 0x1b9c5e348458a46) (w 0x287e3558a1e978f 0x26aa37ec6290df9 0x1cb448345778aee 0x237637f88dc920f)) (q (w 0x286a377c5290ddd 0x1c345b149ab81f2 0x2d8e3848b709437 0x2ffa5b8c6e917b5) (w 0x1c443f94bdb8de2 0x2d4e37d8b528fe7 0x1eb21aac1fd06a9 0x1b8c5c247ad8daa)))))) (q (q (q (q (q (w 0x2ffe3868c52970b 0x5325e7c629179d 0x18d4520414d8a32 0x41c002810c9483) (w 0x182c35b860e820f 0x182e1a78052821b 0x2d8a307c2ef19a1 0x144c5ed4b6388d2)) (q (w 0x1fce1df87f297b7 0x313e471805f14b9 0x2c3a3d8c0c90f61 0x240cc4c538432) (w 0x160c1f441998006 0xe5c2c285de87d3 0x345ce458581fe 0x2e765f58c2c8bbf))) (q (q (w 0x1aac33d85a30ebd 0x112426c4beb8d5a 0xfee10683fa8893 0x13ea616c5831101) (w 0x129c2234c8b8912 0x1ae435d85dc9967 0x31a22eec53f0e3e 0x121c4644c6981da)) (q (w 0x31342f085e3196b 0x12fc2a44cbd8cae 0x2bba668c5c70b92 0x3d44144aef8e1a) (w 0x341e08c87c899f7 0x342e37886fb12ed 0x13ea2fbc4170bed 0x1712687c65f072a)))) (q (q (q (w 0x22ba68ac4bf0a6a 0x21d448b898d042a 0x8e41394d1991fe 0x49c4034d1b80b6) (w 0xc0854d1d8262 0x200c2ca4d1f8012 0x105c27c45958f12 0x4045db47898df6)) (q (w 0x2ede07a8c1e9007 0x307e09380e502cd 0x348629c820702d9 0x1bce37886f31219) (w 0x1bcc48a86ff12dd 0x348e11a826c8de7 0x332a692c22104d9 0x171a693c6b30d56))) (q (q (w 0x167c286485990b2 0x1484631450d8e16 0xadc14f8cee9a53 0x724514819d033e) (w 0xc401a85049453 0x1c3c212827899df 0x104669805284f3 0x12d40034d2b8a86)) (q (w 0x19943a34d2d897a 0x1e610680789a5f 0x1df2000c20d0001 0x8343bc477d841a) (w 0x8361068cea8ef3 0x9d2390c6390e41 0x297431a805b0472 0x38c0778a5c99d7))))) (q (q (q (q (w 0x34ce1a080529a63 0x182269ac9a3064d 0x174c11d8d378c46 0x34ee1b786909a73) (w 0x1cc41938233050d 0x1a4269ec6b50d82 0x22ca69fc29d0522 0x1c0448c4d418db2)) (q (w 0x22ca6a1cce10e3a 0x1df42304d458dae 0x2e1c177881e8efb 0xdf44f84d47860a) (w 0x35262d18cec93e3 0x141a6a5c6350d1d 0x353626887130272 0x12fc6a7c6570d2d))) (q (q (w 0x354e3b588751aa3 0x2b12645c4871915 0x5c1374817902e 0x1b045434ac584ea) (w 0x35561448052950f 0x147628f851d12cd 0x147e103852d0b99 0x355e15182a10345)) (q (w 0x265a6accaeb0219 0x10d42824d5b8a2a 0x8341f54d5d92ca 0x4826afc4170832) (w 0xa041cd41218002 0x10bc3064d6184f6 0x28fa6b1c70f047a 0x28fe19089330466)))) (q (q (q (w 0x1df23b4c69d0ed1 0x840b643f787ee 0x332a6b2c4110032 0x5422a4ccb8e22) (w 0x178a6b3c40509ce 0x193423485e11192 0x1c243e14d698ca2 0x1c4469c47c3930e)) (q (w 0x35ae01a84329a73 0x1822529c71114a5 0x1b1c2394d6d8c3a 0x3e46178307160a) (w 0xfc30344738dd2 0x35be328864f0c12 0x238616c804111c1 0x35c60b580c902d9))) (q (q (w 0x1f16092812f0f89 0x25fa6b9c4110bc9 0x31141924d758c62 0x3dc6904c458646) (w 0x35e607b816c9aef 0x1d826bdc417087d 0x84c6804d7d8e12 0x35fe01084109a03)) (q (w 0x36062f18ce50bc1 0x14a6c1c0ef02c5 0x39c0b34d858082 0x18ae01d862a9b0f) (w 0x193c6c4c4c30d19 0xa0c13f82df0c9a 0x169c1e24d8b91c2 0x363e30e8d8a9b1b))))))) (q (q (q (q (q (q (w 0x193c5294d918c46 0x1dbc3e14a538ca2 0x260a3e1c8e11252 0x261c3b68ac90dae) (w 0x2b2e328864f1596 0x187c29585410865 0x1c0c3168d6f0c0e 0x11bc32787c312fe)) (q (w 0x34a230fcd8f0ca2 0x29d428347c38992 0x23e04780b894eb 0x1c0c4c3876f12fd) (w 0x364430487091a53 0x24a4328864f007e 0x167c30f4d6f91c2 0x364c3b789869b27))) (q (q (w 0x25fa6c9c8e11252 0x13fc6c88d930e46 0x11bc6b784330c3e 0x193c6c8810c88df) (w 0x181c66f8d2889ff 0x194432784ff04c6 0x13fe6c788e11252 0x2b2e3b78acb12fd)) (q (w 0x2b2c4c38d8d1af9 0xa14141864f0ca6 0x294c30f88e11252 0x363c27f846f0c4e) (w 0x11be0958320850b 0xc9a27fc2eb0645 0xbac686870d0f8a 0xd4448988fb10e2)))) (q (q (q (w 0x261c4c18339068a 0x2384494876f0ee2 0x25fc36c8d688c3f 0x25fc29b85410c3e) (w 0x187c4bf87230c3e 0x1f1635983228c3f 0x187e31a861f1b15 0x23ee38683c11701)) (q (w 0xc1230fc61f1b09 0x922489c6ab0d76 0x2c42130c03304c2 0x187c328864d04c6) (w 0x194601f843484c7 0x8140018039011d 0x160c16f82490986 0x260c36f85d704c6))) (q (q (w 0x11a4329827f0ee2 0x187c13088e11252 0x21c2047c283050a 0x2384494808f06a2) (w 0x23c36c897e811f 0x23c6ba426184c6 0x238413082df1b12 0x1934141864f04fe)) (q (w 0x9863a68788811f 0x23c326864f1a95 0xbcc09a8b1e811f 0xf42194263899a) (w 0xa0e06a88ec84ff 0x31b2142c3ad07bd 0x3f458b44698b06 0x23e0478d8481fb))))) (q (q (q (q (w 0x24ea224c4a70891 0x130c349461f80d6 0x193e0318d828c9b 0x2c72329c0190821) (w 0x169c577487185e6 0xe4159824891c3 0x7b446983c1039a 0x1ffc2b748d38b4e)) (q (w 0x12fc22b47c78f8e 0x19bc3848aae8fff 0x25fe2d38bd29253 0x22024c1c38b19cd) (w 0x261e44a887f0952 0x2c2c587801f0209 0x2b2e3198d4e94a7 0xf82577c5631465))) (q (q (w 0x74c4574b118716 0x23c50d4b17922e 0x245c4f18918963b 0x21fc5808894963f) (w 0x31b61a980529603 0x339e44c89f51201 0x226447f88e11201 0x1dbc44a4d2991d2)) (q (w 0x35a600688209a9f 0x22a6b7c9c50e8d 0x152425784c1000e 0x171c15186630e5e) (w 0x1b7c3a585c90346 0x80c2c184690722 0x2c6b4408b811e 0x2f7c43a42a3800e)))) (q (q (q (w 0x11a642e887710aa 0x240c49786a50ff5 0x1fea5efc08f125a 0x12fc2294d69811e) (w 0x22726c1c6271aeb 0x109e508892f084e 0x298a6c4cc5b10e9 0x316c4804d8b81e2)) (q (w 0x362c48c4d8d91fe 0x309c43b4d8f912a 0x2ba2613c85d10ea 0x90c3064ae9811e) (w 0xe941d582869b23 0x21fa6c9c08f064a 0x29ea6cac72d14aa 0x26ec48b8d9785d6))) (q (q (w 0x19243c14d998ee2 0x158c62d47838c96 0x26963b789a49b37 0x1a4a6cec2071621) (w 0x18cc2294d9f8cae 0xf726d0c543097e 0x1ad46c94da3875a 0x21fc32b85d7150e)) (q (w 0x36965198391071e 0x369e42e8b0b10bd 0x337a6d4cc5b1231 0x36ae30e866f0ba6) (w 0x36b643f83911205 0x1f6234ec08f0d39 0x275a2b2c5690aca 0x18cc2f24daf8dbe)))))) (q (q (q (q (q (w 0x365c4814db18cae 0x109c4304db391d6 0x22bc2c18878884f 0x36de62d88ae9b6b) (w 0x24624c3c98710f9 0x2b326dcc9011616 0x21dc44a891903fa 0x36e44c64dbb811e)) (q (w 0x23662a188d89b73 0x36f60ff81f310f1 0x21e26dfcdbb125d 0x3692637c89d18de) (w 0x1cbc6d681b50256 0x175c51984bb0966 0x21526d2c1f30b92 0x31bc6d288610116))) (q (q (w 0x1c341d78a588117 0x244410387a698df 0x21bc4c289271302 0xd544494da5811e) (w 0x26344968875122e 0x19bc6be4dad811e 0x247c0ff88d89b83 0x35b26e1c8611102)) (q (w 0x35b638485d30cde 0x371638683af0ec5 0x1fba50dca1b1309 0x1fec0928dc7825e) (w 0x1b9c175847714da 0x23fc43a8917131a 0xd5c15147fb811e 0x24046c685730afe)))) (q (q (q (w 0x286c48842a3811e 0x12743464a1b811e 0x23a463788ea9b93 0x1af42f04dcb9202) (w 0x373e30e85e09b9b 0x37464808d6d11ed 0x23c1038ba107b9 0x373e2e98dce9ba7)) (q (w 0xa1a4ccc08f1331 0x23c3e94287811e 0x1e76047879c8fa7 0x1e821d3c08f074d) (w 0x23c0f547a1811e 0xe16047838483d7 0x2cba578c08f15e1 0x23c1be4b2f811e))) (q (q (w 0x2e560478b9486fb 0x94a5bdc08f16f5 0x23c52d4253811e 0x2f5e0478bd694b7) (w 0x10c2147c08f051d 0x23c5584431811e 0xafe04782be9563 0x26ca3d4c08f0f51)) (q (w 0x23c5ac49b3811e 0x24ce047893296b3 0x1a51ac08f1469 0x23c5374007811e) (w 0x26c604789b094df 0xb4a14bc08f052d 0x23c00542d3811e 0x36047800c8017))))) (q (q (q (q (w 0x2e12477c08f11dd 0x23c5b44b85811e 0x2dc60478b7096d3 0x7d25d0c08f1741) (w 0x23c3db41f5811e 0x83e047820e8f6f 0x2e925d3c08f174d 0x23c1564ba5811e)) (q (w 0x1e9e04787a6855b 0x2d2a566c08f1599 0x23c5ff4b4b811e 0x846047821097ff) (w 0xd8a4c7c08f131d 0x23c1aa4363811e 0x33c60478cf086ab 0x2f3a510c08f1441))) (q (q (w 0x23c6964bcf811e 0x28a60478a289a5b 0x27c22efc08f0bbd 0x23c3b449f1811e) (w 0x35660478d588ed3 0x205a575c08f15d5 0x23c51f4817811e 0x23e0478d3c947f)) (q (w 0x30e1f180c30241 0x2cba69ec1230fdd 0x81c6e983df055e 0x37561c483dc9ba7) (w 0x375e10381f910ad 0x374e5d08dd30619 0xc826ecc0071041 0x6cc3b44ddb8276)))) (q (q (q (w 0x372e6e588fe9bbb 0x377e003800d1025 0x3786386869d0ec5 0x217c6f1c72d0d4a) (w 0x379642e887710ea 0x2af26f3c00d0fdd 0x20626f4c4b7095e 0x2066003800d0016)) (q (w 0x31b60208c6d10b5 0x37526f5c677165d 0xa126eac1ed076a 0xdec5104ded85b2) (w 0x375c1da83df07ba 0x37be430887710ae 0x24b44578dd51125 0xe1c3568ae69be3))) (q (q (w 0xbac5ff8dc50432 0x31e0b780c69be7 0x37d61c48203144d 0x338a591c2091645) (w 0x37de11d8ce38c52 0x21826fcc7351441 0x37f64758dfb8696 0x37fe480834b10ed)) (q (w 0xafa700c2c106f9 0x2e8c1474e038e1a 0x37ac1ed4e0585b2 0x381e1c389989bd7) (w 0xf72704c3df07c2 0xb041668b2f1332 0xe344cc4e099c12 0xe3616c83df07c2)))))))) (q (q (q (q (q (q (q (w 0x382e03586411711 0x4bc48182391b65 0x1b9c6184db39206 0x2da2618c2210c6a) (w 0x30ec18483870d76 0x1624706c2210dce 0x2252707cc6d01aa 0x21dc06d8c3b0712)) (q (w 0x383e6368e0f01aa 0xf7c0fc8df31135 0x23b448c4e119556 0x383443b833f1c27) (w 0x385e33b8be29c2b 0xcc6a3806f165e 0x8241378277002a 0x884373863505b2))) (q (q (w 0x10c56c4d479c12 0x88431a81d104ee 0x37d470881151602 0x13146a3833f05b2) (w 0x2c0670a85130d9e 0x2b9c6a3c233165d 0x18d4510891904de 0xcfc46082210dce)) (q (w 0x16247078b0110ee 0x2c6ec4b0198da 0xb344cc4e0f801a 0x178a708c3dd07c2) (w 0x1af414c8e158cb6 0x37141ed8b690d5a 0xb6431a870d075e 0x2174199885f1c33)))) (q (q (q (w 0x87470a4e1b98da 0x38644744e158c6a 0x37fc70d834b067e 0x2c062c48c6d1602) (w 0x92a70cc3f51861 0x9dc137894b00b6 0x18d44cc821d0cb6 0xf7c1d983af05b2)) (q (w 0x387616c82071c37 0x18d410e865b0bc9 0x8846588b2e9c3f 0x8840ae82769c43) (w 0x382416c86351c1a 0x386e16c8e1a9c1b 0x1122706ce0d14d2 0x9dc34b83f50086))) (q (q (w 0x87432d8e239c3e 0xccc48c8acd073e 0x257c710835b1202 0x81c46c83e107be) (w 0x361470e863505b2 0x144c36784c51602 0xcfc4814b018b12 0x218406a88ed1c3b)) (q (w 0x2c046fe804111a2 0x1f2441e891e9c4b 0x42449282d10cb6 0x240c1758a5717fe) (w 0x37f47128635067e 0x23442c486cf10c2 0x295e580892f0082 0x2526386812b1291))))) (q (q (q (q (w 0x1aec36086770ebd 0x30ec45d830915e2 0x24a712c2210dce 0x9da049c70d0d3a) (w 0x732713c41100c6 0xf044fa81ef065e 0x7be38688c30256 0xc3435b86850bc5)) (q (w 0x1dcc5e3835b0ec6 0x9dc11a82d1050e 0x3d43f4805b04e6 0x183c11086e71c4a) (w 0x112448f432f8c6a 0x9dc41e86970086 0x387c168865b07ea 0xccc4818093043a))) (q (q (w 0x295c31a832f11d6 0x131458088d1125e 0x162402085130d9e 0x295e199885e8893) (w 0x244c52c4b01984e 0xe2c63b82211332 0x2c041a5833f1b96 0x1cec2c4872d1b8a)) (q (w 0x2462580cc6d0892 0x37fc1108b0f067e 0x11246368b0110ee 0x37fe1bf8a209603) (w 0x2e9e1c58ba71489 0x3896003800d0fad 0xdfc4cc8a2107bd 0x29a4714ce11071e)))) (q (q (q (w 0x38b61038e289c57 0x38be58084491b0a 0xf841ee83a51441 0x10c45108a809c63) (w 0x38ce7188a8186fe 0x32ac48083331232 0x2c0471788e7040e 0x2ffa580c4490082)) (q (w 0xbac4d98ae70432 0x37f4371833f1206 0x104468858910c2 0x38be2248b01125e) (w 0x38d655883c31689 0x38de37189b315c9 0x38e635d82ed129d 0x326c52c4c999932))) (q (q (w 0x2ac464c86e30786 0x16243718e371876 0x326606a804111a2 0xe646f083331205) (w 0x37c4408c2d1b5e 0x1cb42c48c9911d6 0x28de71c8a368733 0x36cc18786e303e6)) (q (w 0x30ec07a80e50fd2 0x326602088d105ea 0x4a405081c70399 0xc3c64c8a370143) (w 0x3d40da87e91b66 0x30ec2b9857f01ca 0xbd402088d10e96 0x71e3968a550dc6)))))) (q (q (q (q (q (w 0x227403d859100f1 0x8140f981931086 0x109a03cc91b039e 0x48c3e481870ae6) (w 0x24940e681cb021e 0x296418687090576 0x52c49781a50786 0x12bc2b9800a884f)) (q (w 0x35c42e585c70fd2 0x28440358bbb1822 0x13e44928417123e 0x22744a7811f0e12) (w 0x240c1538079084e 0xdb41c189b31562 0x1bc452a8881038e 0x1cb402088d10b12))) (q (q (w 0x1f943a687ed0f3e 0x24bc717839909ba 0x144c36784491602 0x1b7c5694079898a) (w 0x1cb438687630d3a 0x71e19989030b12 0x15cc2bf83570369 0x240c386872d18b2)) (q (w 0x1a740e382a10666 0xccc481870d0ec6 0x1cb42c4807911d6 0x1e65808449125e) (w 0x71e47480dd10bd 0xdac19181b70601 0x1c3451f828705e2 0x79e0f381ee854f)))) (q (q (q (w 0x19045ff82191511 0xc063118ca483df 0xe66003800b1bcd 0x109e26c80d51c31) (w 0x1dc4224c339122d 0x150c0b2491b80f2 0x28de0ff88c482cb 0x25e252ac77100f1)) (q (w 0x2a2620984171bee 0x1fba30fc5430c3d 0x21d43078abb1a36 0xbac110863506a2) (w 0x2954472891b00f2 0x246e03c89590082 0x179252ac1e31071 0x217a569c6350cae))) (q (q (w 0xd4403c8b018672 0x2c7443b4c9980f2 0x1e42c48c9906a2 0xe5c61d4c999236) (w 0x32962a18e0a9937 0x1f642ca816f0ef1 0x130c641416f8aa2 0xf0c52c4551840a)) (q (w 0xc2455886bb1c72 0x165611086e31876 0x2ac4641c23504e5 0x204c02d87f70c6a) (w 0x884307859501ea 0x10448c88cf0e5a 0xf0c5b24db38796 0x2c962538b2496cb))))) (q (q (q (q (w 0x1e42c483391b65 0x4826d9cc991236 0x124c2c884f9018a 0x214c03b807b02de) (w 0x6440c980750aa2 0x1e7c3a683cd079e 0x1fb43f2802700b6 0x35407284dd100e)) (q (w 0x343458e8d8f11da 0xf8c6d9830f1b0a 0x1b3c2628c990296 0x1e42c485130de2) (w 0x37c42e40759236 0x1e2090cadd10aa 0x21721e6c075127e 0xe146d743cf86a2))) (q (q (w 0x1546320883c8927 0xd14386873b0545 0x1e448d8075079a 0x214e1a28900879b) (w 0x1d603c8075079a 0x278c4c18c3b11a1 0xf361a88b0080f3 0x278c44080f100f1)) (q (w 0x246e71a89e080f3 0x240a49fc22115cd 0x38224f0c89b1baa 0x31b41e689030406) (w 0x2c063b8886095bb 0x2b7419f8cd10406 0x162438a84f109aa 0x215256ec0750ac6)))) (q (q (q (w 0x2b7656e887f067e 0x245c64cc33f10e9 0x363a56ecadd1b1f 0x2b7603a8add0ada) (w 0x2b7656e8d9b00e9 0x21fc68c877113c1 0x278656e814b1b2a 0x27842b6891b122d)) (q (w 0x1d42b185891136 0xce403c8df09237 0x27866e988d080f3 0x3c45028389131d) (w 0x3c44f0832f131f 0x10439d8dbd0ac6 0x21ec7048880940b 0x1dc46de8041140a))) (q (q (w 0x158c02080790b12 0x1e648d8add00ea 0x2342502c1f31b6d 0x38344964c5798ae) (w 0x34644f185949a33 0x24b268cc04118ae 0x4a45b24d8f9c12 0x1d2c44e87e91562)) (q (w 0x363c39686e313c6 0x315c68c80e501ea 0x15b450283390082 0x158c2c4891b00f2) (w 0x278203ccadd00ea 0x21ec07881ff0ee2 0x246e2b685890082 0x7fc4f0c7711101))))))) (q (q (q (q (q (q (w 0xcba502c56d040e 0x1dc42b1898f0e76 0x2b742c48a051236 0x38244f04c5780ea) (w 0x15b448d8a0518ae 0x32e248dcadd00ea 0x9b40058a058556 0x315e65b8235090a)) (q (w 0xbf40ca88130b8a 0x39407a815d02be 0x1042ca88ce9a33 0x16c62b4d8f8b12) (w 0x346440981810b92 0x363c07280f505fa 0xe0c558894f0d72 0x36544eb818b0e8e))) (q (q (w 0x245c58f872d0dc6 0x158c2c48041119e 0x1e40d28add00ea 0x316c4724c579236) (w 0x346603a85630082 0x28160da8a0504d9 0x171465b8235090a 0x5740af81950fd2)) (q (w 0x165407280f505fa 0xe0c558894f0d72 0x1cb437189d70e8e 0xce46c7c207125a) (w 0x69403a85630b12 0x326c4964d959a32 0x22026cdc0f1131e 0xce46cd889313c6)))) (q (q (q (w 0x8d45024d9b8ac6 0x1ae40c087e9196e 0x39407a82fd02c2 0xe0c5588595129e) (w 0x275c2e485c7090a 0x24b439686e30e8e 0x366c0c583391c12 0x246c62b8d191b2a)) (q (w 0x162456e8079034a 0x290a03cc0750ac6 0x21ec3448d6918aa 0x246e175804118da) (w 0xa9a4a7c7710fd1 0x1ab410c869d1bba 0x1c341758ae50606 0x2bcc34e8bfa940b))) (q (q (w 0x290e38682eb0726 0x8e419186890d39 0x281456ec0e90fd2 0xbac2788a43132a) (w 0x1d42b6891b0e1a 0x1dc410180790b12 0xc8c11c87e8940b 0xa6c6b4869d019e)) (q (w 0xbac0d1819f0606 0x2b74579c9950e1a 0xbac3868a43132a 0x246c6f989e1140a) (w 0x1d42b1856d00f2 0x2bc452349e18b12 0x2782502c3bf0d3a 0x290c57949e18ee2))))) (q (q (q (q (w 0x7fc4c78771148f 0x8e453d498f81e2 0x3c579c12f15bb 0x263c47680e501ea) (w 0x158c2b6891b13c2 0x246e03c82eb00ea 0x263e0208de311c9 0x27866f983511259)) (q (w 0x26ce37189b313ad 0xc3c6f28de313c1 0x150c0b449e1931e 0xc3c3fd4c5780d6) (w 0x2bcc3f74d198296 0x378c68c80e501ea 0xbac48d898f13c2 0x1d42b1858900f2))) (q (q (w 0x1e419f885c80f3 0x263e3b888ea9237 0x7fc02088cd071a 0x1d448d856d10fa) (w 0x104c30f49e180f2 0xce471588ea95e7 0x233448d89e111fe 0x23aa48dc0790082)) (q (w 0x2174668820306a2 0x162438a84f109aa 0x1d42b6887d0ac6 0x256447549e180f2) (w 0x15b443e89e106aa 0x1d439d891b11d2 0xefc249495980f2 0x124e386872d0ec6)))) (q (q (q (w 0x1d8c1df86df19e1 0x23fc68cc72d13c3 0x246c474870d12b2 0x1d42b1858900f2) (w 0x246e0978a5080f3 0x256616282d1050d 0x1fba138c64104e2 0x2394457892d0e72)) (q (w 0x2946101838c8e73 0x1e26cac85510c2 0xd146ca4d9b8696 0x366e03c8c6d1b36) (w 0x21826d7c1f91135 0x36ce42f887518de 0x366c2b6834b1b11 0x362603c80750ac6))) (q (q (w 0x233c43f838d1205 0x21ec1aa88d09b37 0x38c07787e89b6f 0x22741e081e71236) (w 0x252443c41e7871a 0x36f46cd8db703ce 0x21fc0ff8d9a83cf 0x81c0ff88809ba7)) (q (w 0x111402384ac9bab 0x13e43fa87d1087e 0x231408e891f0832 0x131406a84d7041a) (w 0x52c1f185130de2 0x387c049411d8ad2 0x35ec49244d787ea 0x1ccc3f58c490fa2)))))) (q (q (q (q (w 0x12cc26b81b509be 0x17246e184a70976 0x52c28986cf098a 0x37540208dd31b6e) (w 0x2844669891e89af 0xe3408e84d69423 0x374c6db81e70ac6 0x1dca08ecdd50082)) (q (w 0xf7c3ca8d7b859a 0x370e1d78e311b8a 0x1ddc3f0811d1102 0x153439d856908c2) (w 0xf8c03c82f500ea 0x16240f385910296 0x37540208dd31b6e 0x124c440411d9b12))) (q (q (w 0x374c08e8dad18de 0x1d42b185890082 0x1e41a28d890296 0x1cb438689e0823b) (w 0x158c2c4892d1206 0x81c03a811d0ada 0x79e03c83451b12 0x11864818e29122d)) (q (w 0x23944678c6f11a1 0x34646e1892c8a9b 0x1042a684610e1a 0x62c17a85630b12) (w 0x1d408e856d00f2 0x47603c834503ce 0x79e442838d123d 0x1e603c83330239)))) (q (q (q (w 0xe2408ec6e7127d 0x240403a856d112a 0x1e402088e71232 0xef41db82868a9b) (w 0x1dde3b8892e8ad3 0x15361a580790a9a 0x36ea3f0cce912f5 0x1e403a856d0a9a)) (q (w 0x24022a6c0790eee 0x24bc49e87778666 0x15b444a804111ce 0x153419f887700ea) (w 0x294a2a6c77100f2 0x32ac04782030192 0x24046dc8c53149a 0x24bc4c6856309aa))) (q (q (w 0xe44718493d9232 0x37fc142493f8406 0x1d41a5893c93c3 0x21dc2a6804111ce) (w 0x1e443b835100f2 0x24bc1038e32927b 0x23c2eb4d199232 0x343454e85631a1e)) (q (w 0x263448c804111ce 0x1e403a893d0a9a 0x239c49e8d1910a6 0x1e42a6898d0082) (w 0xeb 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,792726454290980997),(32,41),(39,139654620700759),(41,1376296),(58,311997463817137342027427127350),(60,631387505663451305596750061653),(69,2821381864612648941406658212781343248725803032),(71,9335183005420361162902),(72,127007083143303),(73,140202632208556),(74,73753072152125359902728340),(80,4503234736435614099234905578946695),(81,954848893111279751),(82,4503205020737253030085446568378502),(86,3547423),(87,846786653983331405525146026057),(93,1121500773102297223),(97,16321605477540953281576964),(99,1072080858845255452864521863187),(126,990910679572783237),(131,954862087519273109),(132,58035006949893827085934615),(134,1071984270166769830),(137,7895918079571503816727),(142,103366375415977),(144,810733705034899477),(163,1491011),(166,19608465954859358163311341174744358932),(167,103669226351078687398985736),(178,7416352313939464470676),(183,20937491104262596397206989831781007364),(184,102763306898245296610058260),(186,47525620721578901624694724067850338318),(188,77078245219249011094184093),(198,5801001907481576239178095651897365),(202,837758051981418645),(204,8154415732221512163463),(211,2393611563733162676467502080507924),(212,6494006103054195196039),(213,136351657132073),(214,73752444949314401467441285),(217,1108016912255041711),(218,981897982156210240),(226,8486452634044358377606),(227,6715425574331791884309),(233,869295344537821334),(243,77076400459258396496363548),(245,106114684543133),(247,631416522834947927998547173512),(248,869299194304913561),(250,106115020087441),(262,15089819494550180372486),(263,140200686035104),(264,118210990121095),(266,1148518522441425049),(267,1071984270166646959),(279,136905573982409),(291,136901480063129),(295,2040023),(296,9113664467040757555333),(297,106115154485408),(298,1139529467276443796),(299,9150485846462082768921),(300,9076622340863510519943),(303,1148524020133863584),(304,124825391300854247923982358),(305,959367336615452819),(312,7416428880081804624008),(316,1040451924943102153),(319,963883583378350231),(321,100617462030357),(322,869295345208918175),(323,12483674284),(324,136351522684969),(325,2040054),(326,1130537662727880868),(327,106114684649631),(330,136903694672053),(331,9335151500565008490670),(337,9335160485769869492276),(339,347129556975131640576322072719664191119512),(342,139101174423712),(351,9408947485157673500831),(361,106115355779217),(368,136349642825769),(370,1139516820744831124),(381,999920077515251865),(384,1099005315826131108),(385,103366241058964),(390,140203706269886),(397,1116998269227999352),(398,7896021713497137275014),(400,104465886920854),(404,99517413433477),(407,631425590553398821209200861248),(410,1139538264241643693),(422,113260906135695),(426,1148524020133765273),(427,140204713099471),(428,1144052860663316671),(433,139101174423697),(434,9002826357370961207429),(436,1148553159809392795),(439,1144045712428351662),(442,1148555909729329329),(444,869295345141883030),(446,106115557081245),(450,139100905914525),(454,1148524019194265757),(460,1135026966690889852),(467,106115691282591),(472,106115624206489),(483,130872307921278477994967060),(486,100065759666241),(487,810731503931105332),(492,7121289989798958989471),(497,548888),(499,1040449724912705683),(500,16980025501),(501,27381252195),(502,108311694327940),(503,109411205955716),(504,116008275722372),(505,124804368744580),(507,17614096571487847391846150224063021060),(509,22972247214609227875139588),(510,9002984002601856114889),(520,954875284611965060),(531,6896467450617185189524312102158357),(534,8191327264457945718919),(536,139101174472878),(537,963883583378350214),(538,1035941177416278150),(539,1035945575462789254),(540,1035945575865442438),(545,981902380739747986),(548,1135007169977983041),(551,118211393167510),(560,77075736376471746442166326),(562,112709740839044),(564,5608377720133963186200),(565,113809252466820),(567,855784545655709849),(568,120406322233476),(569,7969952809929397239961),(570,1121499673590669445),(571,99517748904069),(574,1144013269788205108),(575,1135006070667681844),(583,77078245228254011124416646),(585,9408979010358152192157),(596,1148524020133961878),(597,963870386419851397),(611,17282053251296826546201529867038933014),(617,1144045712428294318),(619,23295158027158689623872905598357433684091704934420),(621,12544200349672429617172),(625,1148524019664019609),(627,990910679573102740),(631,1040435979809628310),(634,12617996333166656798742),(637,139104060407996),(639,1107989974220185766),(642,999917878962077846),(645,1121499673590669476),(646,1148536116573946006),(654,1117009261793714201),(655,990910129481719961),(663,1148545462221480112),(669,9187586568371679437001),(678,311998673296368291015482335317),(680,129755862401193),(681,1121500773102297238),(690,119688268305299409180672066),(692,105015642783903),(699,16980336853),(706,1139544860438995101),(714,631425892784853725417055789204),(727,140201625632927),(743,1121496924677243028),(744,815235655193903188),(746,136904768413877),(747,16980590812),(749,1139547609419448501),(750,9187577555123835412633),(751,981897982156251301),(754,129757942939812),(757,1130533811484336284),(763,886400735498763035597200875593),(765,140204712566957),(767,108205022599515166208704582),(768,77078245421935184387170482),(769,995397782700515474),(773,11275280449),(775,99517144965267),(783,110514207531161),(789,972869339471618183),(795,124523196739434889154707464),(801,136903694819497),(806,130857722839185),(807,6235720159176139391109),(808,1035941177416278183),(809,954875284611965065),(822,67102393539577835217404049),(832,968391031027835033),(836,100617462063261),(844,1035925232349929606),(845,1148522370866495638),(846,140200551833772),(847,9408812373322977894598),(848,7748766872050519959116362566647870),(850,1148557007965823149),(852,126035018231867610875183154),(855,124806717800596),(869,2231322579062941979623303044972566),(886,16980287676),(887,120960709157065),(889,136353804632183),(894,1108012515215138985),(908,986407080079966358),(912,1121530462130856105),(913,16712007896),(914,16980345051),(917,1032480380512733986576573022258),(923,74357940935341591244529842),(924,623977093543122840681919610910),(929,1044959372659728548),(934,3383639),(935,1099008067021627556),(936,1139538264241578148),(946,1044959372659425413),(947,103367843513964111937658905),(948,77078245480485829779841196),(953,140204578291884),(954,1098981675319402643),(955,1144013269855313975),(956,1787965337157812228),(957,1121526065158439108),(958,262470492037476332790507159556),(959,7748447747163028619411),(960,102763306749625409193877524),(961,15237542093418975084594),(963,139100369068205),(964,103366958002694580072947734),(965,16711876809),(968,102763306749625409194074141),(969,869298644079460476),(970,1135011022027219100),(971,69520245214845237038596230),(972,3186971),(973,130855844028592),(974,972891882077593760),(975,3547421),(976,1040435979809554582),(977,8781695134059420057773),(978,3350817),(979,1148557006153900192),(980,628947897897755379059177734292),(981,103065279950113134065795094),(982,2535556242401824443232662807896093),(983,9261116804849248575636),(984,9076770979995400183955),(985,972895730301067411),(986,9372081014208897974367),(987,12953534641),(988,3416373),(989,69822882570179408582328452),(990,3547445),(991,1148555360443285615),(992,3547447),(993,139102651064516),(994,1108020211259728038),(995,307041169708493860410606764060),(996,287233222348656069942127542292),(999,707149264204234888),(1000,3481929),(1001,77078356115904377541337238),(1002,140203236335792),(1003,756685010740740136),(1004,14610298737421724516418),(1005,900800198816596040),(1006,16980582615),(1007,954843394345042004),(1008,9371837802787327950950),(1011,6896645719727638112269359454502980),(1012,864771401797632064),(1015,1134987379439861884),(1017,1148544911525994671),(1019,16980590780),(1021,76167787439489182427676696),(1023,1044945627757707400),(1025,959376134184804486),(1026,139104663568436),(1027,1143994578694602878),(1028,963850593599782998),(1029,3383655),(1031,3481959),(1033,819735405523927094),(1034,122060287893664),(1035,9408979023550479843517),(1036,1035947774888738918),(1037,9298023808193663434908),(1038,1148536666665402518),(1039,684627416702812184),(1040,810728206269186100),(1041,657604719426961424),(1042,1144050657679876216),(1043,1108016365787996358),(1044,7084373967159050666048),(1045,869295345141809302),(1046,972894631460675720),(1047,14295834760),(1049,1117012568181407864),(1054,129757942980784),(1058,118211795869897),(1059,118760745795717),(1060,887309742174822532),(1065,1144013269855313985),(1068,120960776265888),(1073,120960709206217),(1074,9150409303414520447096),(1080,63475357754257671850197139),(1089,8560329705973257527462),(1095,8560329705973257527465),(1103,711649014467035166),(1109,76472675594872015193186460),(1113,136905573720233),(1114,1139548161054310557),(1115,120960574890144),(1116,120959769247897),(1117,9298023803795214139540),(1118,972894630990749843),(1119,589329584920792349826102902918),(1120,106115422920873),(1121,6752269527285920596103),(1122,905316444572688532),(1123,7969754636150751002757),(1124,954875284611965093),(1125,16711852215),(1129,631418940022481845457115127958),(1130,15973810381),(1132,122059280875673),(1133,140202162593952),(1134,103366404595866019574505497),(1136,140204712583327),(1142,100617462030484),(1143,140202699489415),(1149,140204511256735),(1154,1062977069301235887),(1155,9408969986663605567636),(1161,135802303979684),(1165,855784545856987271),(1166,117112082866324),(1172,140204712976606),(1176,972894631594893460),(1177,1148518522240204950),(1178,1148547662922514639),(1179,7969930299079226892424),(1180,4990042282019735149658621567631494),(1181,972888033719558280),(1183,1139516820879122589),(1184,981901280825409620),(1185,8486403092793753395252),(1187,1148547662922703024),(1188,1148539963052384409),(1189,1148547662855143593),(1190,117111478493331),(1191,7084207323526202368121),(1196,12483698857),(1202,8523395679932774531204),(1206,981902380337037398),(1215,1148538861997252753),(1217,1139514621720789020),(1219,47153641555681391724101660),(1223,864790092891234356),(1224,9002826357370692731013),(1225,1107989974220185750),(1226,846776247090651269),(1227,103367511432038939215175702),(1228,140200686117036),(1229,9002835366219214913669),(1230,73752444805181622010978437),(1231,3416445),(1232,9334876759545986842757),(1233,1071984270166614182),(1234,138551351042169),(1235,140203706269907),(1236,16980590805),(1237,66498890031610683836121220),(1238,544759509646406076895413289100),(1239,465521675725584822268471689356),(1240,1148524020469334161),(1241,1148557007965839541),(1242,9408839395470833500310),(1243,74357129233564152391721113),(1244,56826191963905616159858828),(1245,139654889152577),(1246,103366367693365725098336287),(1247,12618117933655130808342),(1248,1144052856032010294),(1249,7969952822025367494789),(1250,130304208502836),(1251,130306355986516),(1252,134702322122872),(1253,1139546511787262172),(1254,1134995625105424414),(1255,972864940955320456),(1256,792717656788680840),(1257,119307280253000),(1258,119305065267224),(1259,1148557009576755388),(1260,990909030104211609),(1261,122060556402895),(1262,1116981226327506974),(1263,1148557005482770607),(1264,76471679385118693416763551),(1265,1148557007965921461),(1266,103669669072943054303297556),(1267,19608465930100859682899665421626540052),(1268,74357940935336641697374386),(1269,1116981228542558238),(1270,140202498261199),(1271,7969682573058013397022),(1272,106114684666013),(1273,7969813160950237675560),(1274,1148518522240098454),(1275,3416405),(1276,1049444274347180072),(1277,1049444271125954600),(1278,139103792021700),(1279,9003074081740625051817),(1280,968378385771675798),(1281,959382732328190084),(1282,77076068480927015890034836),(1283,16712007833),(1284,103065538357668497993728060),(1285,2793757),(1286,19275672131039408277628379748389519372),(1287,1121514518809403542),(1288,58034675061659177300066368),(1289,1144033612632408136),(1290,1148557009576886460),(1291,120960574963913),(1292,36573474423088291454156820),(1293,9335052399928568274998),(1294,689132662241525788),(1295,135802303979668),(1296,106115355779241),(1297,140204444647656),(1298,7822288786995836600404),(1299,106115489931424),(1300,4503239673990855957787666187206804),(1301,139103791849648),(1302,7969961814378463568020),(1303,136905640345652),(1304,9150274193224595308596),(1305,16980345020),(1306,1148544910854791304),(1307,905316444371361940),(1308,1044934631164813448),(1309,968374537145360519),(1310,1144050653183541313),(1311,9408695262137929769110),(1312,37555153535983706809372754620659744921),(1313,5172489875034758844498768365617180),(1314,106115624304809),(1315,347124571923917102584775182574192570138652),(1316,1148557008771088559),(1317,16980566204),(1318,1139548159443738805),(1319,8560185559446818193543),(1320,140200685936797),(1321,626461740068109465145184551058),(1322,5756032705080064180249),(1323,819738703185747992),(1324,1148557009710989502),(1325,105015844151461),(1326,1116972980930379896),(1327,16980222140),(1328,1148524019664150688),(1329,1139511323186667668),(1330,855784546259771542),(1331,1107986125795221654),(1332,810736453880905780),(1333,963858841211682880),(1334,1098977826827509908),(1335,869298094457749649),(1336,972895730300870806),(1337,139104194724048),(1338,74357129233564150579642518),(1339,1139532766012637389),(1340,139104194724016),(1341,1148518522240155798),(1342,140204444647640),(1343,9371806280889343991966),(1344,9334921799941246754976),(1345,9003002018649834406021),(1346,4989925902356382320894994415714439),(1347,139104060407987),(1348,631425589114449169326841339975),(1349,8560158544446727987336),(1350,106115624149152),(1351,1139538263033618601),(1352,999920078052401305),(1353,1098981675319574661),(1354,64079746868077093224218708),(1355,968374537145335958),(1356,9261373529272213880982),(1357,905329639316308104),(1358,9371635123209427206198),(1359,1139516820409262233),(1360,8560262141533687939208),(1361,9002984002601855647877),(1362,136905708208297),(1363,7969754636151019479173),(1364,1148555360442638431),(1365,869299739899117598),(1366,21103969179244283185913056284169977878),(1367,1148557009711120606),(1368,139100905971886),(1369,999920078052106393),(1370,887303695062114436),(1371,923324245609709713),(1372,62871706505693199774892168),(1373,99517748945029),(1374,1144034165945630846),(1375,9150553435095270719608),(1376,3514711),(1377,1785067471473744778998824801976342),(1378,1044931881915957381),(1379,74355948493290008633311256),(1380,136905574121703),(1381,139102181204144),(1382,106115154313373),(1383,139104933036264),(1384,1099005867595505860),(1385,139101375635620),(1386,130857454665901),(1387,16712007863),(1388,19275672138467955724088101795205906440),(1389,3547417),(1390,9408663734191557623943),(1391,136905708339381),(1392,106115489980583),(1393,67102393593621030745907350),(1394,1098981675453816980),(1395,1098981675453816996),(1396,9335183005420965167254),(1397,1040433780048076967),(1398,1098981675453817005),(1399,16980082781),(1400,103915996954781),(1401,110512261242951),(1402,1139544861714432164),(1403,7379400237759766667285),(1404,1139542110049312935),(1405,136352328237097),(1406,100067638255641),(1407,105565331554329),(1408,864774699728445464),(1409,869298644079050780),(1410,9002898420463094104198),(1411,9224227824150620070042),(1412,6715326459403781218327),(1413,1139516820879220884),(1414,1148545463832150192),(1415,1139516820879220900),(1416,1139516820744962208),(1417,1148524020469522608),(1418,7674624745369370738828),(1419,76169447826614099730939934),(1420,140203236507838),(1421,1139529467276435661),(1422,1148557008100057269),(1423,66498041341771702936240182),(1424,8523260544995784310824),(1425,122060287778961),(1426,99139628564472732379062342),(1427,1108007568553975958),(1428,53199193175658590463164552),(1429,122060287451281),(1430,1121531562716496053),(1431,106115557138606),(1432,623995531359238162279860240532),(1433,8191178623676855869590),(1434,134702322122836),(1435,614092010897345138692159750264),(1436,9002984003701568995476),(1437,2576083923407838528698169916964895),(1438,130857454641328),(1439,108312969494662),(1440,1107994922022486151),(1441,2040009),(1442,140202632265903),(1443,16980082875),(1444,968378385771700374),(1445,8043748802220925706372),(1446,9334899274795613192332),(1447,65289927183388373549236359),(1448,9076843046387410460847),(1449,1022571721747150195846537592854),(1450,2039991),(1451,869298094457880751),(1452,869299193835159697),(1453,6715317451105014849557),(1454,614085362838499057492575682680),(1455,102763306745121808962527257),(1456,1044931881915711621),(1457,1148544912331448513),(1458,9408839372927153725590),(1459,13490135173),(1460,1148553159809441964),(1461,84630304899092368748363784),(1462,9335183041156771053688),(1463,1148544912331448496),(1464,959366238379032733),(1465,2040024),(1466,74357129256082150528393366),(1467,1139544861982556347),(1468,2039961),(1469,106115489857695),(1470,990910679573217428),(1471,127005338443912),(1472,1148555360443285663),(1473,1139548161054310573),(1474,1139548157161939118),(1475,103366240837765),(1476,1044953874296242312),(1477,17282053251296826546188019068156821526),(1478,16712122581),(1479,1067469673342738564),(1480,16712122537),(1481,1144019871287582878),(1482,869295345208918173),(1483,963857191877664901),(1484,16711868597),(1485,99139185693987378546917384),(1486,1035937876733272169),(1487,9076770979996205965510),(1488,9408708777335462297748),(1489,106115020202144),(1490,140203236270257),(1491,1148557006153883817),(1492,124807187701924),(1493,959366236432547868),(1494,1148555360443490494),(1495,1148555358362935479),(1496,9076766473646993842326),(1497,7674633752568625479820),(1498,9372062948129113825311),(1499,7969808679346279424133),(1500,990910679036272800),(1501,1139529466739499168),(1502,972895730971967647),(1503,118761685901472),(1504,986407080079655069),(1505,8560262142083443769477),(1506,73752444949314404689027219),(1507,103366643851433),(1508,972865490711134341),(1509,8191327264457543311495),(1510,869299193432563872),(1511,9335115477817450897565),(1512,1148555360443285679),(1513,122060555944081),(1514,7674633752569565028492),(1515,106115490046112),(1516,2040039),(1517,36573474445607390108893204),(1518,1004422026868801712),(1519,544751652403305787060518387766),(1520,1148554810553467081),(1521,15973556400),(1522,1134990677504892952),(1523,968361891083763848),(1524,102763306749625409193877529),(1525,140204176105679),(1526,1148524020133937318),(1527,8523251546600475107475),(1528,56497220306621171344277607955120693330),(1529,1144052854018744344),(1530,9076843046387410083975),(1531,7674638256168252850309),(1532,118211795820692),(1533,9076653868811560542377),(1534,1148538315999994054),(1535,1148539963052540076),(1536,136905573982361),(1537,515044718053547161499015979150),(1538,999917878425231520),(1539,972891332455694495),(1540,1035950524204638342),(1541,9187451443338951557268),(1542,4340960596770880803947945057755282),(1543,74357719601440902302261449),(1544,7969898762884168753285),(1545,9408884439714182586569),(1546,855784546259615879),(1547,139102986404013),(1548,2040021),(1549,9335178535359261147297),(1550,609136020532996765652469596297),(1551,7969961813278951940243),(1552,16711491737),(1553,7785431306752970793092),(1554,4990042280206309504225034221305990),(1555,7121127828872801714200),(1556,140204444647593),(1557,103367622112502831582208031),(1558,1139532214645030940),(1559,972865490711117959),(1560,107764287611028),(1561,135805256892580),(1562,16980582646),(1563,1099005867595309229),(1564,846786653651258485350775316511),(1565,103366241099924),(1566,117110136520837),(1567,9076770979996407218326),(1568,990909029500231833),(1569,103366958029716727928528918),(1570,74357424264358147099312296),(1571,136905708183705),(1572,140204511650014),(1573,4462669916623847844076646281920645),(1574,16980582620),(1575,74960817064825511073480744),(1576,2576153250166027710283027342082068),(1577,9334921796642577686697),(1578,99517748977797),(1579,905316444102901908),(1580,139105000063196),(1581,17114833116),(1582,140203706147006),(1583,17114456254),(1584,1108001519562055830),(1585,1139529467276443844),(1586,7969898763983680381063),(1587,972883632652992660),(1588,117110136447123),(1589,1067452079008948356),(1590,11275534457),(1591,1148557008100139191),(1592,1139516819939500185),(1593,140203706007711),(1594,1098994319703179412),(1595,140204712665261),(1596,136905708437720),(1597,16711876777),(1598,9076770979996205965462),(1599,972864940955320468),(1600,9002984002601856114836),(1601,8560077473055761301639),(1602,140202632405182),(1603,2089209),(1604,106114684551231),(1605,139101979844796),(1606,972894631259308180),(1607,140204444549301),(1608,1148536666195222673),(1609,9076798002144061571207),(1610,136905574121687),(1611,9076798003793396162710),(1612,1134990677303566391),(1613,1139510222869733524),(1614,1139516820744904852),(1615,1130525566757953671),(1616,1108010315185176726),(1617,1032478869355459468289500438581),(1618,110514073313433),(1619,990910129817165977),(1620,139102986444981),(1621,1139516820744904864),(1622,1148538865755807952),(1623,9003002018649833898131),(1624,8560158541147924627616),(1625,99139628415845147576156168),(1626,995412079304810661),(1627,1148538865957093530),(1628,140201759989950),(1629,990910679573217476),(1630,76473745668179870252433608),(1631,999917878492274841),(1632,9002984002601856114884),(1633,9076798003793396162695),(1634,1107986124788383891),(1635,8560239617486827618436),(1636,8560329682331811217544),(1637,1040432131183288470),(1638,959366238378950809),(1639,100617461989524),(1640,74961592161385315866771608),(1641,7969898756287098986646),(1642,905316444572688534),(1643,8560140525649903517832),(1644,1040435979809603750),(1645,127556839121065),(1646,591805464962424588981524570308),(1647,9408911461862038323398),(1648,136905574121655),(1649,1148544911861424294),(1650,887308094182588581),(1651,55314997876959025681563678),(1652,127006882062505),(1653,614073574335811092039934705784),(1654,981897982155882520),(1655,999917878961578119),(1656,9335178535359059845294),(1657,792726454291046533),(1658,1148536115768516761),(1659,1139516820879220905),(1660,140204444647625),(1661,58035191665068833410031680),(1662,136901480063145),(1663,9076667379610442653865),(1664,129757941899301),(1665,74356907868128918665355417),(1666,959366238378991749),(1667,2353014557480190524965911041089556),(1668,1148557009174192318),(1669,136354877857879),(1670,9334876759545986883717),(1671,139102986346669),(1672,8560104498502420471974),(1673,9039706321523815121043),(1674,122060556378313),(1675,8560104494653659848837),(1677,8560113501852780404871),(1678,9371914347487110922366),(1679,954862087519248519),(1680,959372833770864776),(1681,6494042136800291520647),(1682,815248300920062088),(1683,1103508914581086358),(1684,6641395388261832491038),(1685,110511657263254),(1686,119860794368133),(1687,1139548161054572717),(1688,9150292209824074612856),(1689,11274821685),(1690,74357719601440899416244374),(1691,9076870067985174569126),(1692,130857387352233),(1693,628944875140655635248625090734),(1694,76168193389470842753155196),(1695,1071984268623061157),(1696,16711606441),(1697,1121530463204130870),(1698,139104932520105),(1699,7121294493398921978023),(1700,9408843900169233825816),(1701,130857722839209),(1702,999917878961954963),(1703,1144000075379777564),(1704,139103791816880),(1705,70125113921483229197443096),(1706,136351522816152),(1707,8744747577974843482260),(1708,71939646596761015184359593),(1709,103367511432038389324652566),(1710,549710667369995835210221011076),(1711,245138425051357206955090681877),(1712,864795044384989340),(1713,8560329705974398263431),(1714,65289816597521516652134553),(1715,66498890031625530464845957),(1716,1148518522441531542),(1717,963883583378350217),(1718,17114652838),(1719,76473782561661417514041396),(1720,972865490711109768),(1721,71335183601388607151308932),(1722,1044953874296258756),(1723,959372833770766469),(1724,7969952794534355206277),(1725,9408969987213093093545),(1726,1148555359906750654),(1727,954875284611965077),(1728,73753182904654541010337960),(1729,1040450274668888260),(1730,168),(1731,7969952794534355320979),(1733,1139511323186667673),(1734,990890882524741684),(1735,347124904798821041835911614140080597205056),(1736,74357498236005667501957255),(1737,9076667379610442629270),(1738,9408600669496075845656),(1739,1148518522441482390),(1740,76169005104756330500464694),(1741,77075736335886568539881500),(1742,1139516820744962201),(1743,139104194527408),(1744,110514207752345),(1745,869298094457749663),(1746,4649138011756768444440),(1747,76471679218466258032164888),(1748,1139531664218636342),(1749,17114652870),(1750,76166975773709754603634712),(1751,869294794445602846),(1752,139101711401124),(1753,77077212039416654305083416),(1754,995382387389218844),(1755,77075773265452441916473372),(1756,76773910655343426886090804),(1758,88520953937948),(1759,9371513478185497100312),(1760,140204511649982),(1762,1148555358832697527),(1763,76169078833186381616939132),(1764,1062977069368598727),(1765,67102024384000181699788852),(1766,1130537662728175812),(1767,134156258173124),(1768,810739200848347188),(1769,77075736304361371148288028),(1770,88520954216476),(1771,106113676853272),(1772,65894058146388948185825332),(1773,855784545655709831),(1775,8043708269823003770934),(1780,1144034166146932862),(1781,9408915944018437120176),(1782,869295344739156127),(1783,54710129021675300871979032),(1785,9408839382824302059689),(1786,106115020169373),(1788,1148555906642223273),(1789,864774699459543093),(1790,864790094703173696),(1792,869298643810984093),(1793,9408839377326139867295),(1794,869294245227528351),(1795,1148524020670898357),(1796,1148524019999645856),(1799,981897982156111924),(1800,1148524020469407904),(1801,9371761233895671971894),(1802,134155586609321),(1803,140201222865071),(1804,99517144924229),(1805,1148524019194265753),(1806,864791192133959705),(1807,13154754729),(1808,8560158548845311369376),(1809,21559736276661381891671598922556082557883049984073),(1810,8043708269822064246824),(1811,4706043976286440924873786215661721),(1812,1148557006153785504),(1814,1148557006153785497),(1816,869298094457823392),(1817,1139516820879122592),(1819,1148557005482795156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2604342 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d403c833f10ed 0x81c19c892e927b 0x24f603c893d00ea 0x2b4a68cccab125d) (w 0x34626c4c3f50442 0x263402088e70672 0x24f403a80790a9a 0x1d603c80750eee)) (q (w 0x42203ccc2710c1 0xb3415341098952 0xa9e1d783db0582 0x23aa061c0e10185) (w 0x153649689031c6e 0x1dde0b38aa71051 0x126c49ec49d0ebd 0x97c230449b8872))) (q (q (w 0x28fe34e8a3e984f 0x239443d81fd0f4d 0x136243dc8cf11a2 0x370e4fb8dbb9c32) (w 0x2ac44ac86770d25 0x1d1c3a484830706 0x3776371872d0cba 0x3a6f0c21915cd)) (q (w 0x378e003800d0016 0x62c48182031b35 0x379652888ea9b37 0x2d6c42f4de791da) (w 0xf6c6a38bec96b7 0x22046f8c3af05b2 0x379c6cd4df785d6 0x37c44304de781aa)))) (q (q (q (w 0x2d6c1758df701b6 0x31b40208de70242 0x4225adc07517b6 0x3794084c10f05d6) (w 0x379e0c58d9b1b2a 0x23a470481151b5d 0x21826f8c85f1206 0x42608784a90212)) (q (w 0x339c44c86c11701 0x21744758115075e 0x43c6f8870d0212 0xf6a5adcc6d16b6) (w 0xe2471882a71bf2 0x290c08e4ce7875e 0x366c0c584f119ce 0x31b46f2804118da))) (q (q (w 0x23a42b68b1e9487 0x2c7e2b1890310fe 0x2cbc1538d7b07b5 0xebc5f682331c12) (w 0x26cc4964ce785d6 0x158c67388810ada 0x115401e849a9af7 0xe3c47887f3147e)) (q (w 0x16e402180510862 0x544153883f0b76 0x74439683631c52 0x34a46e588ff07ea) (w 0x48443e817109be 0x1c346bd885d11d6 0x2b6c4fb8a43163e 0x13c44cb87f90fe2))))) (q (q (q (q (w 0x144c37886cf098a 0x4546944a4398da 0x261c084856d10ba 0x290c0878de71be2) (w 0x31b403a804116b6 0x15b421387808213 0x1fc410189f710aa 0x21846f78c2b1c12)) (q (w 0x42419f885d00f2 0x144c36784c518da 0x81c704407980ea 0x1e0648188e90213) (w 0x36143c0828317b5 0x39407a87e88507 0x29ec254823911da 0x1e041758283021e))) (q (q (w 0x97c47542839b0a 0x261e6c2878114d2 0x62c0ff80f1148d 0x153467d8bde9487) (w 0x42452188810ada 0x261c14185630f02 0x198c0da42839b0a 0x1fc406a8dc28a9b)) (q (w 0x13144cb8bdb0f03 0x261e28986f10d9e 0x16c521c60f0fd1 0x7cc523c16300c6) (w 0x864168826c94f7 0x2494384823d057e 0x16c3a684f3082e 0x3d426e87e90fca)))) (q (q (q (w 0x2d9453d80d501ca 0x22742d381f31422 0x261c087811f0212 0x144c37886cf098a) (w 0x16642a68746857f 0x1cb4371854d8b46 0x37542b6892d1b1e 0x4242b1830f03e6)) (q (w 0x29024c3c075057e 0xe042d385990312 0x183c61d832f0d5e 0x1cec2b688810442) (w 0xcbe462856309aa 0x198c2d185990369 0x1cb437187470b2a 0x4242b1832f125a))) (q (q (w 0x8d4162826c865f 0x1d2c2cacab105fa 0x16c496872d0dc6 0x3d444087e90ada) (w 0x261c19780f101ca 0xafc0848563061e 0x5dc514410980ea 0xa0c0848d84857f)) (q (w 0x23aa084c07500f2 0x36140848a691c36 0x38dc43a407980f2 0x2f6c1a883cd01aa) (w 0x21d42fd8a3e8213 0x4240878351079a 0x1d403c8c6d0ee2 0x3a407d881e8213)))))) (q (q (q (q (q (w 0x26cc43a428390aa 0x158c3b88351079a 0x1e41e780790212 0xcbe1758adc8213) (w 0x182a1e6c543139d 0x13144cb8bdb0f02 0xf3e28986f10d9e 0x15fc072800b0fad)) (q (w 0x29b41b285a30b32 0x35a43718b1d0d4a 0x10446788e505d6 0x16644778dde86cb) (w 0x243c3848c4906ae 0x242439684171bba 0x2a244ae460b922e 0x1d34279860b1c6e))) (q (q (w 0x131470c84d90fca 0x315c28986f10d9e 0x187c3054781821e 0x17ec3f7460b8826) (w 0xbac6b483270472 0x1d34279860b0e1a 0x39407a84dd0fca 0x13141b2878101aa)) (q (w 0x43c28986f10d9e 0x4243b88339079e 0x23fa1b2c07500f2 0xf3e38682a38546) (w 0x1dc41b2833911d2 0x52c3fd436580f2 0x12fc32086948c17 0x182e62d860a8f03)))) (q (q (q (w 0x9da3ebcdc7122d 0xe0c17e89590d16 0x1cb4371874713ae 0x55c0aa85cd0fae) (w 0x182c0a980e501ea 0x158c305468b9b0a 0x366411c87ee8c17 0x28fc6d447d7922e)) (q (w 0x39407a87d70d4a 0x158c6c2868b0c16 0x42403c877106ca 0x158c6c680790672) (w 0x1e603c877106ca 0xf6a063c2e7018d 0x198c5434109871e 0x33b4153843113be))) (q (q (w 0x168c2cc872d1c52 0x2f6c6d988750ac6 0x217c4fb80df0f22 0xd2c3f888611b2a) (w 0x1bc426284f1132e 0x12421b2cc6d0a26 0x105c67688670802 0x16ec2d185990b6a)) (q (w 0x207c43682a1053e 0x8ec1ed83df1b8a 0xb3436082f30472 0xebc51f869b0642) (w 0x43c1a5886110be 0x1e4636807506ca 0x21d416681088c17 0x217c1d78791147e))))) (q (q (q (q (w 0x27dc1a588611b2a 0x43c30584f30fe2 0x144c37884c506ca 0xccc636807900ea) (w 0x42603c834500f2 0x33a449283551115 0x1efa1aac413082e 0xb4436583658ee6)) (q (w 0x9dc11682330632 0x249431a822304e6 0x1ddc414815b146a 0x1c3428984c5071a) (w 0x37540208dd31b6e 0x1a2e1fa8e1e8c17 0x58c51f8043088a 0x1a6c087860a8d37))) (q (q (w 0x1fd43e8825f1102 0x23140f3835509e6 0x1bc42628dd31b6e 0x35403a80410a26) (w 0x42403c80df1baa 0x332a1aac0790666 0x182e3f4892505e6 0x1a6e0928c4b1051)) (q (w 0x1a6c3e98d57147d 0x124c2d18599036a 0x1e9c4708c2d1102 0x52c43d8dd31b5a) (w 0x21c012469b9baa 0x166403180ef000e 0x1fa41fa82230b46 0x97c26f888109ae)))) (q (q (q (w 0x2f6c3f8856313ee 0x43c092812f132e 0x144c37886cf098a 0x1046e98db71baa) (w 0x131434584de810f 0x338a26bc5130d9e 0x1a2e20b89251642 0x1f943a684f30826)) (q (w 0x1bc4262838d09ae 0x374c6db81e70a26 0xb341ef41e79baa 0x10ec0f344d7875e) (w 0x28fc26b8a111102 0x37546e98db7010e 0x187c48f40878082 0x1de43ec841503cf))) (q (q (w 0x1ec03b80c502e6 0x64c0c88843113a 0x73c103820503e6 0xb4209814b07c6) (w 0x2664150894a818b 0xb6420b83df121e 0x28fa0b9ce111212 0x28420b9c17309ae)) (q (w 0x31469581730d16 0x43c279841300a6 0x1f945ed879f0e9a 0x1e442b683770fda) (w 0x144c37884c5010e 0x42403c80750082 0x21e03c833306aa 0x6d43e98667147d))))))) (q (q (q (q (q (q (w 0x3bc2d185991052 0x1e9c61688810926 0x374c34d887b1b5a 0x1e9a062c14b1baa) (w 0x234446788e5040e 0x198c332808c82e7 0x1b7c1118747004a 0x158c4fb84df07ea)) (q (w 0x54c4cb8bdb0fe2 0x131408781591052 0x81c28986f10d9e 0x1d1a012c72d040a) (w 0x116c36f86650b82 0x81c51f872d13f6 0x2362a1806b0876 0x347c0468a350935))) (q (q (w 0x13c426a806b18ae 0x81c481870d0082 0x1b7c697408d8e5a 0x6d2345c4dd0ac6) (w 0x18442b9857f0cf6 0x349c19086c519e2 0x105c4928b211996 0x1f943a684f30826)) (q (w 0x23448f869b8d16 0x1cb40128a3f04f6 0x81c481892d0e1a 0x144c37886cf098a) (w 0x2962012c04102e6 0x1a2c34e86df0a9a 0x27dc613892d0e5a 0x265c5ed87f10ac6)))) (q (q (q (w 0x144c37886cf098a 0x1040b984610e1a 0x2844396869a811b 0x28fc13d84d7125a) (w 0x1184386808d021e 0x3140c58173004a 0x144c37886cf098a 0xd5404383330082)) (q (w 0x42403c82f500ea 0x19bc168868e804b 0x2c71240878c52 0x31666a895c811b) (w 0x92084c00b1bbd 0xa1a012c079068a 0xf6c5ab8079874a 0x225406d817082e7))) (q (q (w 0x23c52643559bea 0x294c26e80c90ac6 0x36e4629893f01aa 0x1fc44fb8355131a) (w 0x1b3c26284d5132e 0xcfc48c85130de2 0x240402088e710ee 0xc1412d83d886ab)) (q (w 0x264c11986ab165e 0x22c455581d303f2 0xbac1aa810f022a 0x21dc19f89191202) (w 0x21dc1a5804111ce 0x96e012892f00ea 0x22540b8856d084d 0x265c3f88df513ee))))) (q (q (q (q (w 0x144c37886cf098a 0x5c64c6804111ce 0xd565098cd312bd 0x246408f8e051161) (w 0x81c68c817104a6 0x239c12d80751202 0x5c6012892f0082 0x26321ecc7911b7d)) (q (w 0x38c44fb83d91502 0x265c19987f11232 0x239c28986f1098a 0x1f82213c92f0082) (w 0x1044738413082e 0x1fc44fb83d888c3 0x131448c846109e6 0xd5419985130de2))) (q (q (w 0x52c0b88427021e 0x96c497820700ea 0xd56012804111ce 0xf66718882b0861) (w 0x26341ec83331231 0x81c213810f06aa 0x24bc12d814b02e2 0x9402088e700ea)) (q (w 0x941a8887682e3 0xbac665425b82e2 0x109e19c817086ab 0x9447380d51c26) (w 0x34344dd44618082 0x246402088e7153a 0x131457984f289af 0x239c4af85130de2)))) (q (q (q (w 0x9403a825b0082 0x137c1fa8ca48a9b 0x257c2a687f113ee 0x239c28986cf098a) (w 0x9412d84610082 0x88456989ba8a9b 0x153420b8a1907ea 0x246426b835512f6)) (q (w 0x239c03a8461084e 0x96c0b88041004a 0x96e32b8bce80eb 0x18bc66586c5111d) (w 0x5c403a8852884f 0x369c43a4025804a 0x298c440407590c2 0x20820b8c903125a))) (q (q (w 0x1dac01244618192 0x153619f8dae89af 0x18be6eb89cd1616 0x1ce2345ccab10e9) (w 0x245c1758d93026a 0x86410f82e5115e 0x1ce234dc303143e 0xc8c09a86ab1322)) (q (w 0xeac11982eb162e 0xe2c3c988af122e 0x18bc345833f0d36 0x33743c0462f8082) (w 0x153234dc2d90c82 0x15366eb89cd19ee 0x1ce2352ccab122d 0x8cc58b8cf30192)))))) (q (q (q (q (q (w 0x4741bd87931442 0x153402086a51956 0x942c984d70c5e 0x1534345833f1b0a) (w 0x946c2859309ae 0x1ce609a87e88c5f 0x8cc1de83210276 0x1b8c4d08ae51562)) (q (w 0xcfc08e89028eef 0xb1467947bf90c2 0xef419080c9020a 0x1efc3ebcab10466) (w 0x240c3bb84d503da 0x164c44e8861067e 0x8e46ed47bf804a 0x32406581c88fc3))) (q (q (w 0x8642b487e10fd2 0x1fee1758ae71526 0x1efc3fd83970fad 0x1b8c19f89030eee) (w 0x18bc430892d113a 0x164c2c48d8509aa 0x38c2317c4d7004a 0xcfc47487bf93c2)) (q (w 0x217447f889903f2 0x164c6c2862f11d6 0x21fa317c4d7004a 0x1a923ebc8931616) (w 0x2c0c3eb82031c62 0x1d606a807501b6 0x1d419f8c9d10e9 0x1d66c280d509ae)))) (q (q (q (w 0x36142a682530d49 0x8ec269454d89ae 0x33dc42f46a58466 0x32a448b47d790ea) (w 0x25743208a388ff7 0x544428804300a2 0xb6412981cf0412 0xa1c5108b569057)) (q (w 0xe2c6298a4d0e62 0x158c56d87fb1056 0x4544cb8c510ff2 0x1bc4367854d0fae) (w 0x135c6c280250a26 0x31422a6c62f00ea 0xe2c6eb811f15de 0x153419f88750d16))) (q (q (w 0x144c367807509ae 0x1d63178d85004a 0x35406d876b02e1 0x3240474171867e) (w 0xbac549874b0fd2 0x33cc39c454d8dc6 0x2ac411982c50642 0x343c2b487e10a9a)) (q (w 0x144c3678c510ac6 0xdac143454d8eee 0xc843f482330196 0x8642b4808f0fc2) (w 0x1b8c1758ae71526 0x15a453240cb8eee 0x32c1cac3951562 0x240a065c54d021e))))) (q (q (q (q (w 0x10c136454d91da 0x74411982c502a2 0x4744c18ab105fa 0x265c3fc8adb0a9a) (w 0x24b4065889d022a 0xcfc481817109ae 0x144c378807510c2 0x1d63178d85004a)) (q (w 0x4843b5893f11fd 0x217419f88e911d6 0x5c60fc87be8197 0x1e0454d86a50ffd) (w 0x1441fa88f10c82 0xb640a884df0086 0x1fe43f88adb13ee 0x5c444c8115132e))) (q (q (w 0x24fc41f887d03ba 0x32c26b88ff06c6 0x23ac42e833f11d2 0x1b3c262862f00ea) (w 0x943a985130de2 0x38143da40759b0a 0x81c3a984f11956 0x1d46c284d7004a)) (q (w 0x16c09481628197 0xafe09182be8c5f 0xc1c10f82ef0fd1 0x8b4263468b8606) (w 0x2dfc136810f124a 0xb14031821f02c6 0x2ac43ac8a43098f 0x1ddc48f89030d16)))) (q (q (q (w 0x144c26288c50c5e 0x942c9889d03e6 0x1a2e26b892d0dc6 0xbb45c289591a45) (w 0x1b8c11083050d82 0x3d43f4805b0b2a 0x135c496868b01ca 0x32e03a8d850196)) (q (w 0xf84345c2cd074d 0x288414741f183e2 0x7c4352c38f06fe 0x23ac44c847f03e3) (w 0x942c980cb14d2 0x1e2065c0751b0a 0x81c03a40798756 0x18c30787ee8e73))) (q (q (w 0xf7c1588d2500b6 0xe2c1bd87931442 0x1d439c84d7144e 0x158c6dd47399b0a) (w 0x30ac3f889f70e96 0x240c36081f3113a 0x1b3c2628ae5060e 0x137a3acc6e30a26)) (q (w 0x27dc1d18dbb031a 0x1fe43f88903015a 0x1b3c262899711da 0x6366c485130de2) (w 0x22740c6811f0a99 0x943ac898303e6 0xd54492454d839e 0x30ac48f8903082e)))))))) (q (q (q (q (q (q (q (w 0x1f94209874d0c3e 0x13146c487e71432 0x27bc2ca85130d9e 0x57c0ae81530fd2) (w 0x153406a80e501ea 0x1d46c284d7125a 0x1b2a0aec7390196 0x1d5c1888925082e)) (q (w 0x290c03184c716fe 0x63c0c6889d0c5e 0x1fc44fb8dbb09be 0x1bc436784c5132e) (w 0x43c523415f8a26 0x3624476890302be 0x24b461d89831562 0x574462891f09ae))) (q (q (w 0x361403a80cb0e72 0x1a145bb415d804a 0x434558827512b2 0x249411e8b7f0c52) (w 0x104c30f891f082e 0x16c3718d891432 0x3d426b87e9125a 0x1ce40ae80d501ca)) (q (w 0x32e06580751b0a 0x352a0aec63504e9 0xf7c21882b9138a 0x1dac47f82d907c2) (w 0x1d40658a6911d6 0x319203ac0251b0a 0xfe41fb40cb8a86 0x6362b4846e82bf)))) (q (q (q (w 0x9b20c7c3bd14c9 0x9ca188cab10556 0x3121aac23d0c46 0x1ac1e643f783e6) (w 0xfae1f5872a879b 0x1d6012876f00e9 0x22741fcc2070559 0x5c44bc44c7915e)) (q (w 0x33c44d2454d924a 0x332c0e9846f0d82 0x2ccc2a6823b1a4e 0x4ac3b5876f03e6) (w 0x17f401580c28b2b 0x27dc4058b5309be 0x129c21f87cd0f96 0x7cc2ca85c9082e))) (q (q (w 0x1dbc3b58755098e 0x1bc436784c50296 0x164c2c480750a26 0x3342015c563004a) (w 0x1dbc1a588611bae 0x1d438a84f109aa 0x158c01285930b12 0x1a160f889028187)) (q (w 0x1dac48181f1122d 0xac44d81f30ede 0xae01285930186 0x332c3628629111d) (w 0x104c20b854d0187 0x26943148a8e8d97 0x8ec23781d30ad2 0x18d4547472b8256))))) (q (q (q (q (w 0x74c1db89a5050e 0x15342fe822d08de 0x1b2c21f84a70e56 0x131c09581f31666) (w 0x1dac2c985890de2 0x5c443a41d38eaa 0xbd40e98dfd10ae 0x1f94405834b0b26)) (q (w 0x1d41a287eb0fa2 0x131401584d90ed6 0xae01285130d9e 0x245c0e9c1f303e1) (w 0xac44d885f1206 0x1d41a583450ed6 0x2842015c0250b26 0xfdc0f9872b82e2))) (q (q (w 0x1d41a284c70256 0x94015876b0b26 0x37c6de81628e73 0x37b4508475781aa) (w 0x21d40b888608eb3 0xd2c3dac8570eef 0x164c03a84d70ede 0x236239cc739004a)) (q (w 0x1efe484858903e6 0x1efc3e6c34b10bd 0x1d401587391136 0x1722015c0250b26) (w 0xac02947398966 0x2b8c143402b8082 0x1dbc01247bf8ad2 0x347c2b480a48faf)))) (q (q (q (w 0x130c223804302c6 0x387c2e484a70966 0x1b2c0f9812b1666 0x33a42a640a58256) (w 0xa1a3f3c413082e 0x8b423783b71c3e 0x202c3aa85950bfa 0x2ccc37880a50f96)) (q (w 0x1f9c2c481f30256 0x1f1c0c587d7014b 0xbd428984d509ae 0x11ec2b183f500ea) (w 0xf94012858f0b16 0x1f5c39543b78056 0x4ac1db876b07ee 0x131a1dbc02503e6))) (q (q (w 0x942c984d70fae 0x15a40e443b7876e 0x160c3f78e1f02ee 0x230c09583f505f6) (w 0x9740c642fb83e6 0xbec4498e1f15a6 0x269217dc06307ea 0x16f404580a5159a)) (q (w 0x37c3ab816705f6 0x1c5427884d501aa 0xfd403a82f50a26 0x16242c9876f0296) (w 0x7cc095802509ae 0x17f42a6408b8056 0x15a40c687a1045a 0x1f94405812b1c3e)))))) (q (q (q (q (q (w 0x1d54365808b09ba 0x1bc436784c50ede 0x4ac26b83f50a26 0xae012802b076e) (w 0x4ac015876f0eb1 0x131a015c02503e6 0x164c01584d70ede 0xb640f5402b804a)) (q (w 0x1dbc0f986848117 0xac44d84d7122e 0x1d2015c0250b26 0x164c3eb87b50696) (w 0x1f3426b802b004a 0xf72015c0750056 0x234459983ad0862 0x1f5c467812b03e6))) (q (q (w 0x31b444b84d711ca 0x1042c485930056 0x24fc4bc402b804a 0x29611d888b124a) (w 0x1b2c0a7c14f09e5 0x247c1c88da2831b 0x10c0c680c5110a 0x3754462812b02c6)) (q (w 0x8341f587c6831b 0x131420c8415082e 0xbdc06f80250d9e 0x1bc44cb87f100ea) (w 0x2a40d841eb8a26 0x15bc02a854f0156 0x83400088010f0a 0x38406f80d707c6)))) (q (q (q (w 0x1e940f281748003 0x15bc3fe88010f32 0x1f8c3d281e480ab 0x117c2a784ad0362) (w 0x4023802900aa 0x1040f58445087e 0x35c012876f07c6 0x1fe4056807501be)) (q (w 0x1bc44cb87f50fa2 0x175c4bc40018a26 0x105c3548ce90e4e 0x11e421f8d5f0826) (w 0x135c36784c50002 0x1d417b83e30ac6 0x265c3fa87d10fe2 0x6289802b0de2))) (q (q (w 0x221448f893f12b9 0x23140a5810f0002 0x37c0c684c71baa 0x144c01580d500ea) (w 0x135c3b784c50de2 0x2b344494001804a 0x182c023c3d90053 0x2a620b814e80ab)) (q (w 0x2a406283d9123d 0x58c021806300aa 0x375446188c50002 0x1bc426280d501be) (w 0x135c01580750a26 0x33c2000c0250ede 0x23c3888d270dfa 0x1d4c4d289251726))))) (q (q (q (q (w 0xc8402380558ede 0x11e3b78dd5014a 0x1dbc02a891b0c15 0x296061897880ab) (w 0x294055c20707b1 0x1f643bc801100aa 0x46c023856b0ace 0x1b2c20a8417098e)) (q (w 0x1dbc0a583e30ac6 0x46016810f0826 0xb606283d91421 0xb6016820703cd) (w 0x1d344df810f0022 0x137c50c87e50826 0x1b3c262876f0002 0x135c01580250a26))) (q (q (w 0x243c314810c8003 0xae450c8413082e 0x21fc21882b101be 0x2a7c1f083df1212) (w 0x240c10382d91172 0xac03a80250ede 0x135c00089170ac6 0x21d449f88608003)) (q (w 0x4617a80dd0242 0x105c43386411aa5 0x30c16c804790da 0x26fc1a5810f10c2) (w 0x28643f284130e9a 0x13143b7801109be 0x1d401285130d9e 0x1f3400084d70056)))) (q (q (q (w 0x3732000c0750002 0x175c31a86570dbe 0xa2056c9a500ab 0xe941cf4029855a) (w 0x2a0416c8e1f07be 0x81c71880290316 0xbd401283f5015a 0x42b184d700ea)) (q (w 0x21d449f8854815b 0xd2c02a8874818b 0x3863dd842681af 0x135c03a80ad01ad) (w 0x2b600083f50ac6 0x35e1fa856300a9 0x135c05689170002 0x240c63889168003))) (q (q (w 0x46e0618924815b 0xb2052c0a50156 0x104c1a280a5082e 0x1d344df84f3021e) (w 0x144c37884c50fca 0xb626b802b00ea 0xa44d28c2d00a9 0xfd406f876f1baa)) (q (w 0x1b3c01684d909ba 0x1d400084d7004a 0x11a014c4c50a26 0x1d3427984130186) (w 0x13745ed87e5021e 0x1dbc6fe82d90022 0xbd401286cf0052 0x41a584d70056))))))) (q (q (q (q (q (q (w 0x1314378851300ea 0xa60ff81648023 0x104c48786291ab1 0x1d3448484f3082e) (w 0x137415c87e50f02 0x37c1c7837f0862 0xb6443f83e107be 0x1dbc48180ad040e)) (q (w 0xd2c008891710be 0x1b3c26284d70002 0x1d401285130de2 0xfe447240018056) (w 0x233c3b7876b11a2 0x94020800118da 0x2602000c0750666 0x1dbc3b5892719ee))) (q (q (w 0x81c19f886e8023 0x249c4c08cab004b 0x446f876f0ed6 0x44488402b8082) (w 0x23e402088df0056 0x17e44ba40118002 0x1924323822d0476 0x1dc450d89808057)) (q (w 0x24444c28df3124e 0x4402088df0b12 0x2602016c00111f2 0x1a74023c7710bf6) (w 0x1c345f68323124e 0x11c493407585d6 0x26fc08784a91ad2 0x1d401588111582)))) (q (q (q (w 0x237c3788911005a 0x444c288f90082 0x3c451b402b8002 0x249c0128e08805b) (w 0x23e402088df0ee2 0xac0008011130a 0xae19c802a804b 0x26040158ba7124d)) (q (w 0x23e402088df004a 0x460008011130a 0x2e52012c5830925 0x42015ce311c02) (w 0xd2c4374047868a 0x1dac4c082ad040e 0x15b41bb8a0880eb 0xd2c6d240a58f22))) (q (q (w 0x1914528888d014a 0x249c03a89850c96 0x13141998911008e 0x144c02088df0022) (w 0x5b2000c0010d9e 0x4ac63f401184d2 0x4ec09a8a5c808f 0x224406d887280eb)) (q (w 0x2b62a086428157 0x59a06dc6d91851 0x24020a7c1ff0a8a 0xa4c34e416581b6) (w 0x5d6386832304da 0x1ea20c6c8651ad1 0x6c61758a6d1b26 0x2cba015c2030055))))) (q (q (q (q (w 0x2bc46f041e599fe 0x47417e831083d7 0x86410f818c841b 0x219456e8a5c84d3) (w 0x137a17bc0f501ca 0x4bc08242fb82be 0x2cc217ec0c90006 0x792188c3071562)) (q (w 0x35ac13a41e585d6 0xbee4fb82fa8673 0x23b417bc2eb05ed 0x32419043b79316) (w 0x9bc13982ab189e 0x23b4126863b1a2e 0x2b221ecc2330442 0xf6455843eb8c5a))) (q (q (w 0xf664c4895b023a 0x29721fbc21d0ea1 0x1822091c1230252 0x15d441944158ce6) (w 0xa1c3b981788833 0x109e56a877282f3 0x3a40bb8d13060d 0x3044091417785de)) (q (w 0x256c43989d503e6 0x111619b8872887f 0x117e16c8deb0619 0xf32237c4c30b99) (w 0x20ca1e6c95b087e 0x169439c443f8b4a 0x11ee32e883288f3 0x1a4a1e6c14b0799)))) (q (q (q (w 0x2ac43a282c50cf2 0x12241628e26895b 0x1abc6188af10bc6 0x1b9c01680f10606) (w 0x2972263c6350442 0x187c4ad44d78066 0x13e401f8977082e 0x16c3a6827306aa)) (q (w 0x3d45f88a5d0fca 0x135431a84c71176 0x183c39d8221098a 0x58c0318a5c86ab) (w 0x18d42f1454d8c5e 0x1994143454f8cae 0x16563a882868adf 0x293a2fdc4870821))) (q (q (w 0x182e035861f0c82 0x2ac45e38ba90b29 0x165613982770552 0x18b6110806b0c76) (w 0xfb41438c4f1905 0x179c3a882ef0042 0x2f1c1818ba9060a 0x18be31d8221049a)) (q (w 0x1fba322c05b100d 0xc0a342c06300b6 0x1652365c0f115e2 0x845c745958442) (w 0xc24378c5e70bc6 0x2e2a37ec6b70d76 0xf82118c41d0462 0x7e4147872b8532)))))) (q (q (q (q (q (w 0x1dec11185fa8e73 0x313461a86b70a9e 0x18e436b873b138a 0x120411184108ea3) (w 0x1d1c35e877b0bc6 0x111a3aac6d90c72 0x20d435044478fa2 0x13cc3fa8ac1101e)) (q (w 0x1d5e20d858f0cd6 0xede000876d076d 0xedc495820704a5 0x16c10643b78002) (w 0x39452e891b0472 0x26240008d0d11da 0x448a8873076e 0x308467e885e841b))) (q (q (w 0x7ac34e420d841a 0x1c340f5c323077e 0x3ec52e82390dce 0x1db44c588ed01d2) (w 0x15b4448802b1256 0x31421dbc2eb0002 0x27743acc1150b26 0x24ac01582530156)) (q (w 0x1e16368814b0eda 0x43c08a89f51159 0x297411c81ea8f33 0xbac47680e901f6) (w 0x7ae000898b0e1a 0x1f242c481ef12b5 0x28d46858977034e 0x2ac0ef8ad90086)))) (q (q (q (w 0x1e6437381eb1122 0x1e144c58ce71256 0x131427886d1076e 0x7ae17580010296) (w 0x5444bb82610f19 0x9b413780430c52 0x2ac44ac82330442 0x7be00084c50706)) (q (w 0x1d2c08280c915d1 0x4161758ae51526 0x43c08a83951159 0x4141ec800103de) (w 0xfa444880ab03be 0x27240a584d51a1e 0x4120f7c0011312 0x4161c58c53127e))) (q (q (w 0x135408281ef1255 0x44c489c90296 0x7be25984ac820b 0x15cc2bf8833023a) (w 0x24540f58989020a 0x18e46a141058002 0x88437e8ade83d7 0xe5605682618c72)) (q (w 0x135410681050dba 0x346c483849a820b 0x28d438682f704d2 0x1db44c586410c3e) (w 0x836016806b0796 0x81c608886519a9 0x834316898884d3 0x21cc4ad82691256))))) (q (q (q (q (w 0x1c1c4f9420d922a 0x144410686dd0e3e 0x13c4082850f0a2a 0x1362082c24d0002) (w 0x22b42b6811f0f56 0xf3444883f50826 0x13140168ca50c3e 0xb621d86d10dfe)) (q (w 0x2e041dd895904ed 0x1af41f988ad00b6 0x1bf4378811f01ea 0x183c26383551176) (w 0x1bfc26a86350442 0x1db44c5873b0796 0x111400081050dce 0x1112106c001020a))) (q (q (w 0x4082820d005a 0x2d9c3058a5c805b 0x21cc4ad82210c1e 0x401685150a22) (w 0x289c31a8e20805b 0x2774702420d840e 0x256a134c92b115a 0x213c54580510c82)) (q (w 0x382422f82091332 0x164c56c898b0086 0x4640d3858903a2 0x131410688730156) (w 0x22442b686d10dfe 0x12fc3ce420d9bea 0xbde652861f040e 0x1454288887312b6)))) (q (q (q (w 0x24ac134820d0a1e 0xb60008105005a 0x153c031805b07e5 0x88430786350b2a) (w 0x1af42bf85d6820b 0x2b4c2a780190822 0x135411086350b2a 0x83600089891392)) (q (w 0x195c1c189591079 0x272410686410c5e 0xb601680011312 0x1792106c5810831) (w 0x20ca134c65907fe 0x1bc21aac5990b46 0xe521dbcc3b1752 0xb41cac6dd09aa))) (q (q (w 0x98636e8260805b 0x23f21ddc5470c85 0x1a521e6c0011a82 0xae4158815d164a) (w 0x21f410189f107be 0x1fd44fb87d116be 0x23dc4a187890fe2 0x23a408c86d907d6)) (q (w 0x23c4287885d079a 0x18fc0568c7b140e 0x13143b688eb05b2 0x23f40b2800111fa) (w 0x59601688ff0002 0x23f426a80ad0ea1 0xb601681650002 0x5962b9857f1c1d))))))))) (q (q (q (q (q (q (q (q (w 0x1d241ee8665074d 0xce21e6c1f90d4a 0xbc44d1849d12b2 0xce611d8ccb0186) (w 0x21941ecc32d1229 0x1ac0ff8aa702d6 0x34f21f4c95b13a6 0x125421c41298252)) (q (w 0x153220cc45908ba 0x7543d642bf857e 0x88c20385e4888b 0x332420c445f8c76) (w 0x21940978223080e 0x224224dc06b0c76 0xa606a80df0052 0x3322256c2a90495))) (q (q (w 0x33a44bb44c78c46 0x15361798a5c89b3 0x42cac76d1311 0xb441b285fc8c17) (w 0x9dc11682330632 0x203c31a822304e6 0x25dc20b87890fea 0x42628a351a16)) (q (w 0x256a116c10f0e1a 0x18c11689d50936 0x182c4c584f110ca 0x8b600088731256) (w 0x33aa1b2c5a71291 0x7fc327816301c6 0x28d44bb84451122 0x38e0008a3f05a2)))) (q (q (q (w 0x1a5c222c4bb0821 0xc9c132865b1c3e 0x18c02d8a5d05e6 0x1c3426a82d101c6) (w 0x41b288ad147e 0x262c4c4802d0876 0x38e000892b0c16 0x28d42fec52f0871)) (q (w 0x1ac16886410c3e 0xfa4307cc571a3e 0x8b451f80e312b6 0xb417a84f109aa) (w 0x24ac439860b1316 0xcb401640e38002 0x448a892b045b 0x187c3ce8ca487d3))) (q (q (w 0x38c1f4460b897e 0xfa632d869281c7 0x24ac07183430059 0x18d471140e38002) (w 0x1ce444882a10ada 0xf8436a808b051e 0x30c4bb462f85b2 0x43c2798413082e)) (q (w 0x15b43f28c510e9a 0x2b3444880df0f22 0x35aa061c6d5098a 0x2dfc6ac86950966) (w 0x1d6c2fa89770c52 0x1f043548835062a 0x265c3fc87f11582 0xb8c08f827b0572))))) (q (q (q (q (w 0x164c06189150792 0x262c394862f115a 0x426284f1009e 0xf841ad843b0daa) (w 0x30e16c83df0742 0x15b404387c912ed 0x2244150811f01be 0xe344cc88ad122a)) (q (w 0xf7c06184e304be 0x21cc36a820707c2 0xbda043c2d90002 0xbde4ad887313aa) (w 0x26240168001010e 0x1732043c0e30002 0x7e431743158976 0x224410180c2871b))) (q (q (w 0x4542c98c510ada 0x13144c5838d115a 0x30e06e86d50002 0x158c3378d0712ed) (w 0x169c48a8cd1061a 0x13540fc8285076a 0xe3616c814b09e2 0x97c1dac3311229)) (q (w 0x15b40288ad889c7 0x80c1048891109e 0x22b408a84e3039e 0x426280c3071a) (w 0xed2061c0dd0daa 0xb2142c2d9050a 0x80c14240c38186 0x262c39480a51122)))) (q (q (q (w 0xe3626286d50caa 0x2b0441a8c890eb5 0x22b408a85931ab6 0x2944488203071a) (w 0x1314027898b0e52 0xe3632a82d90daa 0x2452142c1f90509 0x1c9c19885891b8a)) (q (w 0x22442b680a5034e 0x22b408a84e30406 0xe343378d0b050a 0x1e0441e86690caa) (w 0xb6406e86d5098a 0x12e434b42858c82 0x30c142895a871b 0x21c07180011312))) (q (q (w 0x7cc3054087805a 0x256c28a88730a1e 0x11b421c40c38a22 0x5bc24380270b0e) (w 0x13c42c485910b8a 0x43c3078a3e81c7 0x342c0c880e309fa 0x1f9451a879f0e9a)) (q (w 0x245403d80770fda 0xcb450684e11316 0x213c06f856d0eda 0x81420983f51122) (w 0x329425f81cf03fe 0x13c426a860b0c3e 0x251436a82f5098a 0x22b44c4837300d6)))))) (q (q (q (q (q (w 0x143c016892b0186 0x1454439851112b6 0x144417b8001010e 0x21e00080870a2a) (w 0x1db443040c39a82 0x5be17a8afe81c7 0x2184061832d10bd 0xa160438c21005a)) (q (w 0xbd414280c315fd 0x1bfc48740c3805a 0xdf41f042858df6 0x129c223437383fa) (w 0x9d434a87f50086 0xac415c89bd088f 0x22c4f883df10ae 0xbe2270c2d90406))) (q (q (w 0x19543de85e30426 0x1e441bb80a50fda 0x105c270812110aa 0x308442f886d05c6) (w 0x350436a82f5098a 0x1b6438e86b707d6 0x1c8c00089d50c7e 0x281c43b44e18c7e)) (q (w 0x18fc64384e10e52 0x138604380c3005a 0x1d9a271c9d518f5 0x226c15882b9088e) (w 0x80c04589f107be 0x226a223c41705b2 0x195408a85e30e72 0x21fc2b680a50f92)))) (q (q (q (w 0x1b54262890f088e 0xcc416c872901ba 0xfac38e86b7005a 0x30c31c86d91a82) (w 0x2422061c4e1010e 0x35041988447815a 0xb427080870186 0x1b641988d428187)) (q (w 0x21c01680c30c72 0x308443a40c389c2 0x245a270c0c3010e 0x30c0438d410662) (w 0x1df2061c02d09c2 0x138a20dc41d0836 0x145428880870002 0x153466540878186))) (q (q (w 0xfd44f340c38c9e 0x104c26c441d8826 0xafa26cc4f90f12 0x262c2c988ad0256) (w 0x7fc2c185890926 0x15cc2bf8832857f 0x38a45da88ac89c3 0x21cc495820703e2)) (q (w 0x301c2b9883289fb 0x256c4ea8bbb0b8e 0x30c05489768a9b 0x27545dd40a98086) (w 0x2a40b140c392b6 0x166c41940a99186 0x199c4194591980e 0x124c3e985a30b32))))) (q (q (q (q (w 0xf62249ca3f0b06 0x35406f8891057e 0x4016808710e6 0x19940ba8a148c1f) (w 0x296434e83170632 0x88c2c9898b0e1a 0x4ac43288ad00c6 0xcb42c486df122a)) (q (w 0x137c06b84dc8c5f 0x136431fc7f113ee 0x136600084c5009e 0x1f24419867b12ed) (w 0x33c42b185730afe 0x28fc5578a5904f6 0x256c26c872d0e1a 0x24542c486df19aa))) (q (q (w 0x1ec20d44d98002 0x25dc0c984f900ee 0x1e7c063874d1a16 0x20cc3f687e50cf6) (w 0x158c2b9857f09ba 0x2abc52c827b19e2 0x262c396870d147e 0x22b41b885930b1a)) (q (w 0x8140f98891109e 0x245426c81cf03fe 0x251401686d5098a 0x21c00086df10e6) (w 0x183c317832d0b12 0x40438873005a 0x37c15f889080ef 0x12ec5b6407b81aa)))) (q (q (q (w 0x42e484790bae 0x15a425181cc8327 0x195c2598a8f0d1a 0x15fc15fc8330c6a) (w 0x164c45681930ae6 0x64e00085891316 0x158c0c88a0b09b9 0x33c41b881d5035e)) (q (w 0x296413d8891115a 0x1c3451f802506ca 0x43c2c486d50e5a 0x64c2c989ea804b) (w 0x245403d80251316 0x43c00086df098a 0x21cc0f9854c804b 0x1dc196802480f7))) (q (q (w 0x40438873005a 0x175c35e854e804b 0x166423d40778dbe 0x1da0c9c7470b46) (w 0x406f88910b06 0x69c2b1807686e3 0x88c2638d0b06e2 0x245436a886500c6)) (q (w 0x1521b8c00110e6 0x35c26f441b87ea 0x106c05440d7834e 0x22444ad858303fe) (w 0x131406a80df0052 0x35c37b8001122a 0x1bdc4cb87f113ee 0x34e2014c6d5098a))))))) (q (q (q (q (q (q (w 0x69c4198d0b0cf6 0x37c2b185730afe 0x124c33288910e8e 0xa44c5872d147e) (w 0x245436f86d506e2 0x2242014c00110e6 0x87404740a981be 0x1b7c32b874700ee)) (q (w 0x13cc20b895a81af 0x19c43a6861f12ee 0x137434687e5093a 0x224441980df0966) (w 0x158c2c185730afe 0x1bdc31a865701ae 0xdc600086d5098a 0x256c4ea806b126d))) (q (q (w 0x342c4bb84f3082e 0x2abc24c867b093a 0x20cc3f285a30e9a 0x158c2b9857f09ba) (w 0x1994448874701be 0x1cb43868a3f0926 0xa408783711316 0x21cc36a84c5122a)) (q (w 0x1642014c0010dbe 0x256c4ea807b0186 0xa203dc87303e6 0x21c0168025065a) (w 0xe441608296804b 0x106c26f4029953e 0x1314014889101be 0x27dc01686df0daa)))) (q (q (q (w 0x245408f89970fe2 0x13c0f888ad1c66 0x24ac43982071c52 0x4043802509fa) (w 0x160c0548c508187 0x245408f80c30ac6 0x38a4456898b1c66 0x24ac27e820703e2)) (q (w 0x21c01686d5004a 0xa1a012c00110e6 0x12ec2ef40a9882a 0x22ac02a872f0966) (w 0x1d1a061c5d700ee 0x1b7c33183ff1b9a 0xb41a1802483e3 0xdc6637898a852f))) (q (q (w 0xfea20dc5890b26 0x137c022804b00a2 0x2b6c06389f702a2 0x356c2b587f90fe2) (w 0x1b5426286f718a2 0x31ba022c11501ba 0x1144c5872d0326 0x944a2802d0dbe)) (q (w 0xd8c427893f1122 0x22b420d8e33039e 0x21c14b892b02e2 0x31441b8404b8002) (w 0x106c02585630b6a 0x5c471988ad022a 0x9406e80870daa 0x414b892b005a))))) (q (q (q (q (w 0x40168025076a 0xb6432f8172804b 0x38cc39682a68097 0x64e610885e82e7) (w 0x243a12dc58304b5 0x64a153c3eb1a82 0x940438d45045a 0x217a043c02d0686)) (q (w 0x31320c9cc211a82 0xe9c1ee422d8ac6 0xfee38a84e286e3 0x1fc42b380c705f5) (w 0x1f2411887570ff2 0x215c08f83a3137a 0x4845c886b5079a 0x1b5417a84c510aa))) (q (q (w 0x105c37f83e3005a 0x31e36b83eb10da 0x22d41f087311441 0x8c636b83910406) (w 0x8c406380db10ed 0x30840c983fb10c2 0xf8434583dc818f 0x31a0c9c1f90d4a)) (q (w 0x111a118c02d0662 0x350444d42fb9a82 0x27dc11684dc879b 0x1bdc20b84f30fe2) (w 0x8b606e86d5098a 0x8b42c981930799 0x31c016823105f6 0x240c4fc8ce0818f)))) (q (q (q (w 0x8c41268715018e 0x1b5c15340c78dae 0x31c36b81ea8327 0x1e2a063c2310326) (w 0xe4445a41938a8e 0x1d842508a5883d7 0x1e1c1d3422d8e5a 0x14a118cb1107ba)) (q (w 0xf940af42a7868e 0x31e0638d8482bf 0xbee1918ae11889 0x1d6a0f5c6d703d5) (w 0x20c427b85f90626 0x328a189c7f1101a 0x7e42e343918daa 0x255c45485630a82))) (q (q (w 0x17dc2c4859309ba 0x1e0c40683130fca 0x1b54171839101be 0x1924323864b098a) (w 0xe2c2a285da8627 0xdc60fc8370879b 0x22a42c983a31559 0xf34437811906e2)) (q (w 0xe2c4898749053a 0x7ac446831311f2 0x1c1c4c289751222 0x1ad437587010e06) (w 0x192c3238927186a 0x2b3a063c6d7018e 0x24220f5c0c70c26 0x1b5c65e43138a82)))))) (q (q (q (q (q (w 0x184c26a8b4306e3 0x31e06381eb0d6e 0x20ca0f5c6710d19 0x28544eb848d0aaa) (w 0x3424116867d0862 0x1b7c63b899914b2 0x10441c78c8a845b 0x17842f1802319ca)) (q (w 0x174c36f86570c3a 0x8b6384822c879b 0x4012804111c5 0xaa408643e3818e) (w 0xfae08f88ac87cb 0x42a17bc2f71b09 0x38cc6b884ab18e2 0x361403588c519aa))) (q (q (w 0x13544ea820700f6 0x256c17a887309e2 0x8b44c5407b818e 0xfee21d83cc845b) (w 0x37c65883c70ff1 0x22441b68431132e 0x22b454f83e1023e 0xfec0e984fd05b2)) (q (w 0x184c156891505c6 0x81c26a82f50daa 0xa21e3c0c710e6 0x1bdc1e340298b06) (w 0x25dc1f1807b045a 0x8a42f3407b818e 0x31c17b422d880e 0xf1e645841085ef)))) (q (q (q (w 0x178c2f083fb8452 0x10ec30985d30cae 0x23f417b838b09aa 0x31c4bb807b100a) (w 0x19c42ef407b87c6 0xb543fb868f0e5e 0x17841ff8ce5071e 0x1b7c2e986570bc6)) (q (w 0x12c52b441b8c26 0x20f43c086730862 0x219c20d861305b2 0xf8c03d82f510da) (w 0x177c25886968837 0x178439787b707fe 0x19cc53c44478bc6 0x184c53c44798862))) (q (q (w 0x124e5a387b688f7 0x2bd2255c20707c1 0x124c25544c78dbe 0x19cc23d441b8836) (w 0x106c1bf84310f6e 0xb64255441b87c6 0x1366510827488f7 0x1fdc5a386bd088d)) (q (w 0x20f2223c6570dbe 0x195c223837f0f6e 0xf8c20d89550c26 0x13763db84788837) (w 0x23c226fc67d0c11 0x111c2f185e107f6 0x135436f85d30cae 0x138e20d83e30c26))))) (q (q (q (q (w 0x138c26ec37f09b9 0x111a271c3e30c26 0x23dc1c584f38c26 0x106c1f184e312aa) (w 0x17841c583fa8837 0x174c32b83cd0bc6 0xf363098b9d0dbe 0x195c11183c70bc1)) (q (w 0xf1e36f85d30a9e 0x21b21fdc61309aa 0x10ec1e683fb08f6 0xb6423c43fb89aa) (w 0x564190890e88f3 0xae426c83df0666 0x10c432b868f056a 0x11e443688f705b2))) (q (q (w 0xf341fd837f0716 0x184c26a841b0876 0xc0203dc07b07c6 0x2180c4070446) (w 0x255c063897d09e6 0x184c4ba84dd00f6 0x31c03d897d0002 0x237c23c83c687c7)) (q (w 0x184c1f1843b0c36 0x1ec4be89750002 0x256a03dc0c709aa 0x31c4ad8633088e) (w 0xfee223886687c7 0x11ec203c44711ad 0x185c000861307f6 0xfee03d83e30002)))) (q (q (q (w 0x219c42d8a211aa5 0x1a3a20dc0010c26 0x195c23cc4d9056a 0x13666a888d688f7) (w 0x242223dc06b08f5 0x11ec10383331c66 0x430987b709b2 0xdfc20d837f0862)) (q (w 0xbdc000861707f6 0x2884524441b80f6 0xdfc42d88770862 0x138e52488e689bb) (w 0x138c23d8e2d12bd 0x430b86130f6e 0x106c26e837f0862 0x430b861307f6))) (q (q (w 0x11e220dc07b05ee 0x271403584311442 0x106c478885d119a 0xfec1c5837f0e76) (w 0xbdc00086170c26 0x2f5c0d542f780f6 0x238a1fdc20705ea 0x21cc10383fb144e)) (q (w 0x1edc6ce43fb818e 0xfec47e841b968e 0x29e21fdc0c710e6 0x288430983df0572) (w 0x81c02088e3004a 0x25f41fd837f0862 0x21fdc0c710e6 0x1ec17b83fb0c2a)))))))) (q (q (q (q (q (w 0xbde3988b0680f7 0x164c4488045109d 0x73c4ee82030412 0xeb445640459c66) (w 0x111e319844687f7 0x1edc23cc4bf1595 0x256c1f1847b86fe 0x184c20343e3818e)) (q (w 0x1f6a203c3530002 0x137600680070016 0x28cc34b85730966 0xb642238a2b0cae) (w 0xf8c0008613080e 0x1edc26c440780f6 0x242226cc0010c26 0x11e403744e388f2))) (q (q (w 0x9d45628031016a 0x1e411982ad14ca 0xcfc32b84e30d2e 0x288400086130296) (w 0xdfc1c7843109b2 0x11e44af40b586a6 0xf8c05a8406855b 0x52c14440b580f6)) (q (w 0xdfe063807b0513 0x24521c7c33100f5 0xdfc471838f008a 0x1ec063894511fa) (w 0x1a3c3398430808b 0x23dc4e282d9078e 0xdfe1a586130e76 0x1140008615079a)))) (q (q (q (w 0x2d421d807b09aa 0xe3e19d807a808b 0x89c03c849307b5 0xe3c48a8b0f0716) (w 0xeda1c7c0c7008a 0x9430983b78442 0x10ec26a838f11c6 0x1141c586e3016a)) (q (w 0xf321c7c0c712fa 0x1b8c21d84d5076e 0xe3c00086130716 0x205a022c0b5008a) (w 0xed40b983af0e1a 0x13c447e828911c6 0x66459b41738296 0x1b8c58584a90f4e))) (q (q (w 0x238a0ccc9e30716 0x66448a833b174e 0x31c26a898b02e6 0x116022807b0296) (w 0xf3430a837f00f5 0x11400080b50876 0xe2c1db407b89aa 0x184c1e6807b0dc6)) (q (w 0x2d421d80450002 0x19c40da404589aa 0x322c3fb868f0e5e 0x36042f082990522) (w 0x1b7c32b85d30bc6 0x184c1268617124a 0x24ac19988ea80f7 0x11e205ac045018e))))) (q (q (q (w 0x1ec4688b4712b2 0x31c495891f0002 0xf1c4924173808a 0x13540b9843b0c2a) (w 0x403d88d10c26 0x5ce02280c71256 0x46e49287bb0235 0xe14162823302b9)) (q (w 0x12fc269868c8333 0x6646b0891f03ce 0x240c414811b0bda 0x184c32b845f016a) (w 0x218403581730ea6 0x24ac000807b11a2 0xd2c022891f018e 0x114063892b11d6))) (q (q (w 0x121c5e788aa816b 0x178411184110902 0x195c36f85d30a9e 0x184c21d8615124a) (w 0x335a08dc07b11a2 0x240c4148a3f0532 0x195c3fb845f0666 0x23ac309886100d6)) (q (w 0x1cb448f807b11a2 0x408d80b5125e 0x11426a80c71256 0x31c49588eb0696) (w 0x7b808a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,70427898747191049426509972),(9,792726454290980997),(18,74959636293042663672438869),(20,9335151485720326283417),(21,106115154387101),(22,761165517469425716),(32,41),(34,9334921744409466413120),(35,972878135497531540),(37,9335119960524209971369),(39,139654620700759),(41,1376296),(42,139102986469545),(58,9150409306713055330424),(59,139102986248356),(60,106115691372716),(61,9334863197614310596672),(67,51081027056884454653599809),(69,106114214781085),(70,981897982156013608),(71,9335183005420361162902),(72,127007083143303),(73,140202632208556),(74,73753072152125359902728340),(80,4503234736435614099234905578946695),(81,954848893111279751),(82,2535603292888878097688151082835997),(84,74357498236005666696560806),(85,9150287705672744869909),(86,16711753897),(87,846786653983331405525146026057),(93,1121500773102297223),(97,9335043398780251873436),(98,58337423065928743606517784),(99,9335173945988599160896),(101,905324141154082951),(107,1139531664286097558),(109,17114800297),(112,8523301086195570884740),(113,864774699862695960),(126,990910679572783237),(130,1139544858291413145),(131,954862087519273109),(132,981897982156128310),(134,1071984270166769830),(137,7895918079571503816727),(142,103366375415977),(144,810733705034899477),(145,9150301217023463555192),(148,9297875169613139968124),(163,1491011),(166,19608465954859358163311341174744358932),(167,1121482629146919060),(174,96768366002312),(175,262470492295739760873408970758),(178,1139532215585505332),(183,105565330513945),(184,1139516820879122591),(186,631406548532830796058300022920),(187,6936791010669057196179),(188,77075957791451526288629917),(198,631424380188683624285903814776),(199,824254950418931862),(201,16711753881),(202,837758051981418645),(211,2393611563733162676467502080507924),(212,6494006103054195196039),(213,136351657132073),(214,73752444949314401467441285),(216,76775866442592144233513108),(217,1108016912255041711),(218,981897982156210240),(226,8486452634044358377606),(227,6715425574331791884309),(233,1139516819939516569),(242,9076667382909313130665),(245,1062977070912110799),(247,9335047910626820530345),(248,1139538263839187145),(250,106115020087441),(262,1117014217448464504),(263,140200686035104),(264,118210990121095),(266,1148518522441425049),(267,1071984270166646959),(278,9003056067342115446917),(279,136905573982409),(280,9334921799391356649631),(291,136901480063129),(295,2040023),(296,9113664467040757555333),(297,106115154485408),(298,1139529467276443796),(299,9150485846462082768921),(300,9076622340863510519943),(301,139103724445853),(303,1148524020133863584),(304,1121512868871053481),(305,959367336615452819),(308,127557107785892),(312,7416428880081804624008),(316,1040451924943102153),(319,963883583378350231),(321,6678405983748827086872),(322,126456051982423),(323,12483674284),(325,2040054),(326,1130537662727880868),(327,106114684649631),(330,136903694672053),(331,614069340512605500804619214913),(337,1107984472836374580),(339,11274723353),(342,1144053405385211976),(351,344406965895093792946763450529338157613176),(361,106115355779217),(368,136349642825769),(370,1139516820744831124),(379,9334908288592877379738),(381,609136019684333936175377432744),(382,7822243731756700311687),(384,1099005316161675397),(385,103366241058964),(390,140203706269886),(392,604172774658078561908974387348),(393,1121515616441270326),(394,120960776249504),(397,1116998269227999352),(398,7896021713497137275014),(400,104465886920854),(404,99517413433477),(407,9408663735840825065607),(410,1139538264241643693),(412,70126220897290829648175254),(422,113260906135695),(426,1148554259388268664),(427,140204713099471),(428,1144052860663316671),(433,139101174423697),(434,140200014766233),(436,1148553159809392795),(439,1144045712428351662),(440,9335174025162765533384),(441,869291496783978649),(442,1148555909729329329),(444,869295345141883030),(446,106115557081245),(450,139100905914525),(454,1062977069167222960),(456,1032478869355378396349382189109),(458,136901345747029),(460,1135026966690889852),(467,106115691282591),(472,106115624206489),(474,1116992771199508505),(477,136902687924377),(487,9408663735288183357492),(492,1116992771199606837),(498,8781695141206178537647),(499,1040449724912705683),(500,130855843791021),(501,9150296695277598728215),(502,108311694327940),(503,109411205955716),(504,116008275722372),(505,124804368744580),(507,1139538264241578153),(508,139101174423705),(509,9150454360303662465054),(510,9002984002601856114889),(520,954875284611965060),(522,9076843046387410395302),(524,574473699433001609407595872390),(525,1139516821214765209),(526,33068542322030613306058537814301753364),(531,9408970011955795984558),(534,8191327264457945718919),(536,139101174472878),(537,963883583378350214),(538,1035941177416278150),(539,1035945575462789254),(540,1035945575865442438),(543,9150589483137300160632),(545,981902380739747986),(546,954878033391034500),(547,139101711376572),(548,1135007169977983041),(551,118211393167510),(559,129755862343813),(560,6641507992001781465140),(562,112709740839044),(564,5608377720133963186200),(565,113809252466820),(567,120960775880849),(568,120406322233476),(569,7969952809929397239961),(570,1121499673590669445),(571,99517748904069),(572,16980189360),(573,139101711376573),(574,1144013269788205108),(575,1135006070667681844),(583,77078245228254011124416646),(585,139101174464689),(589,5030572436487533314169617637367928),(596,1148524020133961878),(597,106115489988761),(598,1035927981732978822),(611,139103792021668),(617,1144045712428294318),(619,9150337241971252297848),(621,12544200349672429617172),(622,981897982156275784),(623,77078097843478997297914022),(624,1139547059999326328),(627,990910679573102740),(631,1040435979809628310),(634,12617996333166656798742),(637,139104060407996),(639,1107989974220185766),(642,999917878962077846),(645,1121499673590669476),(646,1148536116573946006),(654,1117009261793714201),(655,990910129481719961),(663,1148545462221480112),(669,9187586568371679437001),(679,1139544861311312036),(680,129755862401193),(681,1121500773102297238),(690,119688268305299409180672066),(692,105015642783903),(695,139104127238318),(699,16980336853),(706,1139544860438995101),(714,1135043454063018049),(727,140201625632927),(743,1121496924677243028),(744,815235655193903188),(746,136904768413877),(747,16980590812),(750,9187577555123835412633),(751,981897982156251301),(754,129757942939812),(757,1130533811484336284),(765,995412079304810628),(766,631419546219547743431612039302),(767,108205022599515166208704582),(768,77078245421935184387170482),(769,995397782700515474),(773,972888031773327513),(783,110514207531161),(789,972869339471618183),(790,1139521218791415961),(795,124523196739434889154707464),(799,849303337743383456730919354388),(802,76773025234156882953797758),(806,130857722839185),(807,6235720159176139391109),(808,1035941177416278183),(809,954875284611965065),(822,67102393539577835217404049),(832,968391031027835033),(834,9297920205609078169724),(836,100617462063261),(844,1035925232349929606),(845,569517707961677439213285941417),(846,140200551833772),(847,9408812373322977894598),(848,7748766872050519959116362566647870),(855,124806717800596),(869,815247201072816281),(886,16980287676),(887,120960709157065),(888,73753035303672658330419349),(889,136353804632183),(894,74660172417262997005050020),(908,986407080079966358),(912,1121530462130856105),(913,16712007896),(914,16980345051),(917,869291496716935328),(923,74357940935341591244529842),(924,106114684592287),(929,1044959372659728548),(934,3383639),(935,1099008067021627556),(938,626472924218527541036272124073),(939,2576158204948905229210321284620350),(940,2576153249561417222018420315463700),(946,1044959372659425413),(947,103367843513964111937658905),(948,77078245480485829779841196),(953,140204578291884),(954,1098981675319402643),(955,55314591963022110528897048),(956,1787965337157812228),(957,1121526065158439108),(959,7748447747163028619411),(960,130855374028969),(964,103366958002694580072947734),(968,102763306749625409194074141),(969,869298644079460476),(970,1135011022027219100),(971,69520245214845237038596230),(973,130855844028592),(974,972891882077593760),(975,3547421),(977,8781695134059420057773),(980,628947897897755379059177734292),(982,2535556242401824443232662807896093),(983,9261116804849248575636),(984,9076770979995400183955),(985,972895730301067411),(987,12953534641),(988,3416373),(990,3547445),(991,549700692219197856098387468438),(993,139102651064516),(994,1108020211259728038),(996,287233222348656069942127542292),(999,707149264204234888),(1000,3481929),(1002,140203236335792),(1006,16980582615),(1007,954843394345042004),(1008,855784545857036423),(1012,864771401797632064),(1015,1134987379439861884),(1017,1148544911525994671),(1019,16980590780),(1025,959376134184804486),(1027,1143994578694602878),(1028,963850593599782998),(1029,3383655),(1031,3481959),(1033,819735405523927094),(1034,122060287893664),(1036,1035947774888738918),(1037,9298023808193663434908),(1038,1148536666665402518),(1039,684627416702812184),(1040,810728206269186100),(1041,657604719426961424),(1042,1144050657679876216),(1043,1108016365787996358),(1046,972894631460675720),(1047,14295834760),(1049,1117012568181407864),(1054,129757942980784),(1058,118211795869897),(1059,118760745795717),(1060,887309742174822532),(1068,120960776265888),(1073,120960709206217),(1074,9150409303414520447096),(1080,63475357754257671850197139),(1089,8560329705973257527462),(1103,711649014467035166),(1113,136905573720233),(1115,120960574890144),(1116,120959769247897),(1117,9298023803795214139540),(1118,972894630990749843),(1119,589329584920792349826102902918),(1120,106115422920873),(1121,6752269527285920596103),(1122,905316444572688532),(1123,7969754636150751002757),(1124,954875284611965093),(1125,16711852215),(1129,631418940022481845457115127958),(1130,15973810381),(1132,122059280875673),(1133,140202162593952),(1134,103366404595866019574505497),(1136,140204712583327),(1142,100617462030484),(1143,140202699489415),(1149,140204511256735),(1154,1062977069301235887),(1155,9408969986663605567636),(1166,117112082866324),(1172,140204712976606),(1176,972894631594893460),(1177,1148518522240204950),(1178,1148547662922514639),(1180,4990042282019735149658621567631494),(1181,972888033719558280),(1182,9408965512753544028359),(1184,981901280825409620),(1185,8486403092793753395252),(1187,1148547662922703024),(1190,117111478493331),(1191,7084207323526202368121),(1196,12483698857),(1202,8523395679932774531204),(1206,981902380337037398),(1215,1148538861997252753),(1223,864790092891234356),(1225,1107989974220185750),(1226,846776247090651269),(1228,140200686117036),(1229,9002835366219214913669),(1230,73752444805181622010978437),(1231,3416445),(1233,1071984270166614182),(1234,138551351042169),(1235,140203706269907),(1236,16980590805),(1237,66498890031610683836121220),(1238,544759509646406076895413289100),(1239,465521675725584822268471689356),(1240,1148524020469334161),(1242,9408839395470833500310),(1243,74357129233564152391721113),(1244,56826191963905616159858828),(1245,139654889152577),(1248,1144052856032010294),(1249,7969952822025367494789),(1250,130304208502836),(1251,130306355986516),(1253,1139546511787262172),(1256,792717656788680840),(1257,119307280253000),(1258,119305065267224),(1260,990909030104211609),(1261,122060556402895),(1266,103669669072943054303297556),(1268,74357940935336641697374386),(1270,140202498261199),(1271,7969682573058013397022),(1272,106114684666013),(1274,1148518522240098454),(1275,3416405),(1278,139103792021700),(1279,9003074081740625051817),(1280,968378385771675798),(1281,959382732328190084),(1282,77076068480927015890034836),(1283,16712007833),(1287,1121514518809403542),(1291,120960574963913),(1294,689132662241525788),(1296,106115355779241),(1297,140204444647656),(1298,7822288786995836600404),(1299,106115489931424),(1301,139103791849648),(1302,7969961814378463568020),(1303,136905640345652),(1304,9150274193224595308596),(1305,16980345020),(1309,968374537145360519),(1310,1144050653183541313),(1314,106115624304809),(1317,16980566204),(1318,1139548159443738805),(1321,626461740068109465145184551058),(1322,5756032705080064180249),(1323,819738703185747992),(1325,105015844151461),(1326,1116972980930379896),(1327,16980222140),(1328,1148524019664150688),(1329,1139511323186667668),(1330,855784546259771542),(1331,1107986125795221654),(1332,810736453880905780),(1333,963858841211682880),(1334,1098977826827509908),(1335,869298094457749649),(1336,972895730300870806),(1337,139104194724048),(1338,74357129233564150579642518),(1339,1139532766012637389),(1340,139104194724016),(1342,140204444647640),(1343,9371806280889343991966),(1345,9003002018649834406021),(1346,4989925902356382320894994415714439),(1347,139104060407987),(1350,106115624149152),(1352,999920078052401305),(1353,1098981675319574661),(1354,64079746868077093224218708),(1355,968374537145335958),(1356,9261373529272213880982),(1358,9371635123209427206198),(1359,1139516820409262233),(1360,8560262141533687939208),(1361,9002984002601855647877),(1362,136905708208297),(1364,1148555360442638431),(1365,869299739899117598),(1367,1148557009711120606),(1368,139100905971886),(1369,999920078052106393),(1370,887303695062114436),(1371,923324245609709713),(1372,62871706505693199774892168),(1373,99517748945029),(1374,1144034165945630846),(1375,9150553435095270719608),(1376,3514711),(1377,1785067471473744778998824801976342),(1378,1044931881915957381),(1379,74355948493290008633311256),(1382,106115154313373),(1384,1099005867595505860),(1385,139101375635620),(1386,130857454665901),(1387,16712007863),(1388,19275672138467955724088101795205906440),(1389,3547417),(1392,106115489980583),(1394,1098981675453816980),(1395,1098981675453816996),(1397,1040433780048076967),(1398,1098981675453817005),(1400,103915996954781),(1403,7379400237759766667285),(1404,1139542110049312935),(1405,136352328237097),(1406,100067638255641),(1408,864774699728445464),(1410,9002898420463094104198),(1412,6715326459403781218327),(1414,1148545463832150192),(1417,1148524020469522608),(1418,7674624745369370738828),(1420,140203236507838),(1421,1139529467276435661),(1425,122060287778961),(1427,1108007568553975958),(1428,53199193175658590463164552),(1429,122060287451281),(1430,1121531562716496053),(1431,106115557138606),(1432,623995531359238162279860240532),(1434,134702322122836),(1436,9002984003701568995476),(1437,2576083923407838528698169916964895),(1438,130857454641328),(1439,108312969494662),(1440,1107994922022486151),(1441,2040009),(1442,140202632265903),(1443,16980082875),(1444,968378385771700374),(1445,8043748802220925706372),(1446,9334899274795613192332),(1447,65289927183388373549236359),(1448,9076843046387410460847),(1449,1022571721747150195846537592854),(1450,2039991),(1452,869299193835159697),(1454,614085362838499057492575682680),(1455,102763306745121808962527257),(1456,1044931881915711621),(1457,1148544912331448513),(1459,13490135173),(1460,1148553159809441964),(1461,84630304899092368748363784),(1463,1148544912331448496),(1464,959366238379032733),(1465,2040024),(1466,74357129256082150528393366),(1468,2039961),(1469,106115489857695),(1470,990910679573217428),(1471,127005338443912),(1472,1148555360443285663),(1473,1139548161054310573),(1475,103366240837765),(1476,1044953874296242312),(1478,16712122581),(1480,16712122537),(1481,1144019871287582878),(1483,963857191877664901),(1484,16711868597),(1485,99139185693987378546917384),(1486,1035937876733272169),(1487,9076770979996205965510),(1488,9408708777335462297748),(1489,106115020202144),(1490,140203236270257),(1492,124807187701924),(1493,959366236432547868),(1494,1148555360443490494),(1495,1148555358362935479),(1496,9076766473646993842326),(1497,7674633752568625479820),(1499,7969808679346279424133),(1500,990910679036272800),(1501,1139529466739499168),(1502,972895730971967647),(1503,118761685901472),(1504,986407080079655069),(1505,8560262142083443769477),(1506,73752444949314404689027219),(1508,972865490711134341),(1509,8191327264457543311495),(1510,869299193432563872),(1512,1148555360443285679),(1513,122060555944081),(1514,7674633752569565028492),(1516,2040039),(1518,1004422026868801712),(1520,1148554810553467081),(1521,15973556400),(1522,1134990677504892952),(1523,968361891083763848),(1524,102763306749625409193877529),(1525,140204176105679),(1526,1148524020133937318),(1527,8523251546600475107475),(1529,1144052854018744344),(1530,9076843046387410083975),(1531,7674638256168252850309),(1532,118211795820692),(1533,9076653868811560542377),(1534,1148538315999994054),(1535,1148539963052540076),(1536,136905573982361),(1537,515044718053547161499015979150),(1538,999917878425231520),(1540,1035950524204638342),(1541,9187451443338951557268),(1542,4340960596770880803947945057755282),(1543,74357719601440902302261449),(1544,7969898762884168753285),(1545,9408884439714182586569),(1546,855784546259615879),(1547,139102986404013),(1548,2040021),(1549,9335178535359261147297),(1550,609136020532996765652469596297),(1551,7969961813278951940243),(1552,16711491737),(1553,7785431306752970793092),(1554,4990042280206309504225034221305990),(1559,972865490711117959),(1561,135805256892580),(1562,16980582646),(1563,1099005867595309229),(1564,846786653651258485350775316511),(1566,117110136520837),(1567,9076770979996407218326),(1568,990909029500231833),(1569,103366958029716727928528918),(1570,74357424264358147099312296),(1571,136905708183705),(1572,140204511650014),(1573,4462669916623847844076646281920645),(1574,16980582620),(1576,2576153250166027710283027342082068),(1577,9334921796642577686697),(1578,99517748977797),(1579,905316444102901908),(1580,139105000063196),(1581,17114833116),(1582,140203706147006),(1583,17114456254),(1584,1108001519562055830),(1585,1139529467276443844),(1587,972883632652992660),(1588,117110136447123),(1589,1067452079008948356),(1593,140203706007711),(1594,1098994319703179412),(1596,136905708437720),(1597,16711876777),(1598,9076770979996205965462),(1600,9002984002601856114836),(1602,140202632405182),(1603,2089209),(1605,139101979844796),(1606,972894631259308180),(1607,140204444549301),(1608,1148536666195222673),(1609,9076798002144061571207),(1610,136905574121687),(1611,9076798003793396162710),(1612,1134990677303566391),(1613,1139510222869733524),(1615,1130525566757953671),(1616,1108010315185176726),(1618,110514073313433),(1619,990910129817165977),(1620,139102986444981),(1621,1139516820744904864),(1622,1148538865755807952),(1623,9003002018649833898131),(1624,8560158541147924627616),(1625,99139628415845147576156168),(1626,995412079304810661),(1627,1148538865957093530),(1628,140201759989950),(1629,990910679573217476),(1631,999917878492274841),(1632,9002984002601856114884),(1633,9076798003793396162695),(1634,1107986124788383891),(1635,8560239617486827618436),(1637,1040432131183288470),(1638,959366238378950809),(1639,100617461989524),(1642,905316444572688534),(1644,1040435979809603750),(1645,127556839121065),(1646,591805464962424588981524570308),(1647,9408911461862038323398),(1648,136905574121655),(1652,127006882062505),(1654,981897982155882520),(1655,999917878961578119),(1657,792726454291046533),(1658,1148536115768516761),(1659,1139516820879220905),(1660,140204444647625),(1664,129757941899301),(1665,74356907868128918665355417),(1666,959366238378991749),(1669,136354877857879),(1672,8560104498502420471974),(1674,122060556378313),(1678,9371914347487110922366),(1679,954862087519248519),(1680,959372833770864776),(1686,119860794368133),(1688,9150292209824074612856),(1689,11274821685),(1690,74357719601440899416244374),(1691,9076870067985174569126),(1692,130857387352233),(1693,628944875140655635248625090734),(1695,1071984268623061157),(1696,16711606441),(1697,1121530463204130870),(1699,7121294493398921978023),(1700,9408843900169233825816),(1702,999917878961954963),(1703,1144000075379777564),(1706,136351522816152),(1708,71939646596761015184359593),(1710,549710667369995835210221011076),(1713,8560329705974398263431),(1714,65289816597521516652134553),(1715,66498890031625530464845957),(1716,1148518522441531542),(1717,963883583378350217),(1718,17114652838),(1719,76473782561661417514041396),(1720,972865490711109768),(1721,71335183601388607151308932),(1722,1044953874296258756),(1723,959372833770766469),(1724,7969952794534355206277),(1726,1148555359906750654),(1727,954875284611965077),(1728,73753182904654541010337960),(1729,1040450274668888260),(1730,168),(1731,7969952794534355320979),(1733,1139511323186667673),(1736,74357498236005667501957255),(1737,9076667379610442629270),(1739,1148518522441482390),(1743,139104194527408),(1744,110514207752345),(1749,17114652870),(1752,139101711401124),(1754,995382387389218844),(1760,140204511649982),(1762,1148555358832697527),(1764,1062977069368598727),(1767,134156258173124),(1768,810739200848347188),(1772,65894058146388948185825332),(1777,981897982155915292),(1780,1144034166146932862),(1782,869295344739156127),(1789,864774699459543093),(1793,9408839377326139867295),(1795,1148524020670898357),(1796,1148524019999645856),(1799,981897982156111924),(1802,134155586609321),(1803,140201222865071),(1806,864791192133959705),(1807,13154754729),(1817,1139516820879122592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2604342 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c241438aeb09bd 0x19cc258868c816b 0x2d1c3978287036a 0xf9208dc6570fee) (w 0x19cc346868f0896 0x17841ff811b1562 0x247c49285d3066a 0x1b8c309861b0c2e)) (q (w 0x1144138411b8cae 0x247c347869715f2 0x2ac41c18615058a 0x1af42e987f7124a) (w 0x23441108ad30bc6 0x430986570236 0x1b8c06380451256 0xfdc047404580f6))) (q (q (w 0x19c455e407b8d7a 0x189c4ad408f8cde 0x1c4469a40c78c4a 0x5ce3388c0e8237) (w 0x178a0ccc6790d19 0x1adc3fb8d810532 0x18c432b86df0d6a 0xd5c27041e7986a)) (q (w 0x178a138cc5b0e1a 0xa1a144cd810522 0x1af4398837f96a2 0xede30e874e871f) (w 0x79c47e834111c5 0x4ac0b541e7808a 0x13ec398856e8683 0x2ba1c2c3850e96)))) (q (q (q (w 0xd6c1cd40af8df6 0xe162c183848737 0x2ad20c4c55d0311 0x14a413c43c7803a) (w 0xf361758d0484f3 0x9a21f1c2eb1575 0x1b9c2c242698c66 0x101e0fb897e87cb)) (q (w 0x8b2228c6df0a9d 0x1c445a8422d8dce 0x5ce313817289b3 0x1da226fc6db0bb9) (w 0x1c4c53a44e38e1a 0x5e6578817889e7 0x182a27bc2031599 0x1b7c1c244f98a86))) (q (q (w 0x28600480a0870b 0x1bf2052c6d30149 0x1bd43ab44fd8d56 0xdc631883708a8f) (w 0x1c8a19cc6290671 0x14dc35c84e50bb2 0x2e3435a857b0e8e 0x1b7c082454d8dae)) (q (w 0x28623680a0820b 0xdc661a86b706e1 0xb1434b454f89aa 0x2d0c43345678eaa) (w 0x15be5a183708ad7 0x2b4433458589aa 0x1122c6c5150a22 0x23f443985150686))))) (q (q (q (q (w 0x166c21f45918b0a 0x15cc2bf82bf087f 0x4ac0f9807b0bae 0x79c14b86130b22) (w 0xf642c2897d008a 0x1ee2c2804511fa 0x131430f841d1949 0xce424e827e852f)) (q (w 0x2ba13fcd3919d2 0x256c13f89770c7e 0x1b5426284f1052e 0x164448a8593009e) (w 0x22b44c5832d03ce 0x161447e804500f6 0xcb4138891480f7 0x1142c288fd00f6))) (q (q (w 0x1dc0f784e080f7 0x1ec6c28221023a 0x1efa0f3c585122a 0x1a138c5690cda) (w 0x2ac214bc4b7095e 0x12ec645868d0ce6 0xedc2f082290822 0x195c371861d0ba6)) (q (w 0x36140828872857f 0x1142c281e7066e 0x126c66a407b80f6 0x256c6c283d903cf) (w 0x143c28a88730a22 0x161447e84f100f6 0x35c46068cd4883b 0x24ac0e9802902da)))) (q (q (q (w 0x135427881e7083a 0x256c6c2806b0a1e 0x1ec28a88730a22 0x382014c5850dbe) (w 0x372421c40e18602 0x18ec49d84bf0cae 0x126c62b8d1f01c2 0x81c495832d122a)) (q (w 0x23f436f802903fe 0x1ac28784d509e2 0x21cc288895b1b0a 0x18b42c2807b0a2a) (w 0x14444ad851510e6 0xa66c2858500f6 0xbac1f18a6d0319 0x38657b886680f7))) (q (q (w 0x35ba0c6c4b50b91 0x1cec2a0871b0d6a 0xb430981210b06 0x1b5c6c2802901ba) (w 0x23bc0068dd883a7 0x159a0f3c5a30b32 0x160c26a873b138a 0x184c0e98121070a)) (q (w 0xa46c280dd005a 0x2174196804483a7 0x21c3098ce1038e 0x361402281d310de) (w 0x36142c680290dae 0xe542a78d850776 0x199c00341c79b0a 0x1dc011886483a7)))))) (q (q (q (q (q (w 0xf642c180d700aa 0x361406f8891008a 0x71c01480dd10e6 0x326a06bc1c711fa) (w 0x35c6c2802901aa 0x2ac0828d848603 0x71c06b80290602 0x37c31688fc81af)) (q (w 0x256c46281ff1122 0x35c28a851110e6 0xa406a8d85038e 0x239c30b897a8053) (w 0x239c30d82ac81af 0xa400086130512 0x41636f86570ba6 0x1ad439781731579))) (q (q (w 0xab62258444838f 0x12fc55886770d19 0xc0632b872d0fee 0x184c14489470209) (w 0x195c36f80290002 0x1b1419241058ba6 0x185c04643958d6e 0x15cc2bf86751032)) (q (w 0x35c25f8c5b0d1a 0x23632b8613173a 0x1a343a38573011d 0xffc25f8301038e) (w 0x174c08285e1057e 0x430984d5011a 0x23632b86df0052 0x174c1db82991b01)))) (q (q (q (w 0x1143b7808c81af 0x2d2046c0290a26 0x240205ac9590f46 0x12fc0f541058ede) (w 0x15cc2bf84110bbe 0x1784111825b0186 0x184c26a85d3076e 0x144c02283cb0002)) (q (w 0x195c36f808d0052 0x144c1a28044838f 0x19d408241eb8052 0xb141c280c302ca) (w 0x23c425f84790d1a 0x71c0f588f70c2a 0xf2c00086130cae 0x2340148513008a))) (q (q (w 0x21541418a62808b 0x71e006889e8187 0x35620f5c5991a91 0xa043398b7f1ad6) (w 0x3400383f284b7 0x1af43fb81ef0016 0x1dc22885730afe 0x11604680450442)) (q (w 0x139a03bc72f0e8d 0x2362078765003e 0x2e20f7c2d30179 0x6f60bd81bd1a5a) (w 0x7362d2809d0399 0xafe2b9857f1281 0xc062e986210e85 0xa1a1ddc66500f1))))) (q (q (q (q (w 0x7b40de441d8556 0x146c12b41bd80fa 0x95e1008bd283db 0x1024005800d07d9) (w 0x4645844445881e 0x114604b80b88897 0x341f883ed18c5 0x15dc25d800b000e)) (q (w 0x14e42bd85cd10b2 0x153e36f83b68937 0x35a26fc4df0e45 0x29e206bc6570c3a) (w 0x19cc14345678c52 0x213c028895a8aef 0x9ec13e83c88b0b 0x47c08c88568b1b))) (q (q (w 0x9ec13e83c4823f 0x14ee31e853a878b 0x175c02a872f0889 0x137e29f84de80ab) (w 0x312224dc2070935 0x241414345918b32 0x1af439883f712b2 0x219a1fbc6350cae)) (q (w 0x15228bc51b0a2e 0x1562bd85d707ee 0x1b0418243f79b0a 0x176e1c58a4d0442) (w 0x17122eec0c90205 0x259a2efc535096e 0xe2c20d437186e2 0xafc03b89408837)))) (q (q (q (w 0xb6451586970966 0x1de36f86570c6a 0x17de1fb8d85008a 0x18d415f84b31269) (w 0x1dbc4b589c718b6 0x11439d85f71242 0x1141b88d8507ee 0x11ec223437187ee)) (q (w 0x1a3433a82be888f 0x271c62d84bf0c66 0xafe39d876f12d6 0x248415f8b4312cd) (w 0xdc41fb80450bee 0xdc610384f8857f 0x11ee05e829f1805 0x72a165c2cb050d))) (q (q (w 0x1c1f8409d813a 0x23dc30a88f089f3 0x17e607b8cc68bef 0x182e22e803508a5) (w 0x1ae421883d317f5 0x40440f460f8d8e 0x5ac07386448c43 0x1c4427f46259792)) (q (w 0x2ca413644ff8476 0x1f410f86cb0586 0x140a0fdc06903f6 0xa1a161c59f0a52) (w 0x1cd426c86070f46 0x2e946be86bd0e66 0x2a8a316c3af0cde 0x18be36d84c90a4a))))))) (q (q (q (q (q (q (w 0x140a29dc6db0a75 0x141a31ec4c90a42 0x18cc5e1463f98c2 0x191633888268c87) (w 0x472323c6b10a05 0x1114272464983ca 0x12e41b78d3e8c97 0x139232fc27b08c6)) (q (w 0x1c822fcc4e70bf2 0xfc12246658db2 0x30e2333c6090c0e 0x1eda336c6f90b26) (w 0x2e8c5bd828f06f6 0x17bc1c888fc8cf3 0x96c65889770442 0x1a541e482a10966))) (q (q (w 0xf84309835b0d1e 0x238c16c802507be 0x81c3ad86690082 0x1fc4560892b106a) (w 0xe8c2c9866d0eda 0x10ec262897d115a 0x1d4c27886f30a22 0xa44c489150e52)) (q (w 0x96e1588bcc8053 0x33c1af81970301 0x15cc39241b7836e 0x17be1a58a568793) (w 0x258233ecc930869 0xd4470e468b857e 0x78c0ec883a8d1f 0x21ac1a5896e8d4b)))) (q (q (q (w 0x1bae35587c48d53 0xf6a379c5991b89 0x107c28146f79442 0x294c09c8d928df3) (w 0x1da37ec2eb18a6 0x1bf203bcd8507ee 0xe940c243f78e26 0x134409c832501a6)) (q (w 0x13ea37ec71305e6 0x14242da83ef03a6 0x74e294844f0a0e 0x167428385bf182d) (w 0xf240e98bb10ca2 0x2e0a0e9ce330e26 0xf4c0e986bf0d62 0x332c1928d93064e))) (q (q (w 0x1bf471987131476 0x74e1e4802b02e2 0x1bfe1e98a650861 0x1bfc60d8b750e95) (w 0x74c36086b30d8e 0x1bda0e9ce330e26 0x288218bc2f1062e 0x1d241dd83db06d6)) (q (w 0xf240b8802b0306 0x4c1524317862e 0x1d0428183ef0436 0xeee35f85b50b7e) (w 0x1bde419834b1c1d 0x1e418c83bb182d 0xc5c3988a2107b6 0x1b7c0a08e330e26))))) (q (q (q (q (w 0xf240b8802b0dfa 0x127415e431783a6 0x140c1f78007093e 0xaf62bf85b50b7e) (w 0x171424a8485000d 0x198c00343bb8a06 0x1bda1ddc3bb0b3a 0x1f741dd846b08ca)) (q (w 0x1bc13a43bb857a 0xeec2948635158a 0x8cc19182bd150e 0xf4c1eb84310c1e) (w 0x1bf40e98141062e 0x38cc1b183f7020e 0x13541e4802b02e2 0xbda0b8c71300ee))) (q (q (w 0x74e1ea8a2107ae 0x4e10d80131699 0x306c3a585bf09e5 0x8e437f86c10d66) (w 0xaf671981411476 0x141417bc49d0d25 0x16d42df85c119da 0x74c02584fb0afe)) (q (w 0xfdc08386fd0306 0xf2c3bb807709aa 0xf2439d80c50316 0x4c18c81711c66) (w 0x60c0e983db00f2 0x1bf415e881f1c66 0x1dc26a83f7020e 0x3140c583cb0eee)))) (q (q (q (w 0x4e1e4873b02e2 0x10c411986351589 0x38cc0c181d30026 0x41c37e82bd103e) (w 0x1ddc03b84d507ee 0x5c4062818b0796 0x23d2009c3c90e76 0x350467b804b8d52)) (q (w 0x36140098077008a 0x167429486f88027 0x35345e183f080ef 0x12bc20f80771796) (w 0x3162ce87130a52 0x41e294859d1809 0x20641f68b4b1b05 0x14a4005800d000e))) (q (q (w 0x4e1fc801282e3 0x25020c1c7131a05 0x2aba0e9c96d008a 0x2c21a42bd8e16) (w 0x1b5c6004317892a 0xeee25d8e0e86c7 0x55421a87190019 0x5742b38d1f0216)) (q (w 0x96c655852d0936 0xb041ef82b9153e 0x272a0aac2071b0a 0x1af469b43f78d56) (w 0xb041ef82b904b6 0xfdc60e8c59040e 0x42c0938d7109a2 0x15fc28f8b1b090a)))))) (q (q (q (q (q (w 0x2a7c2968cab02aa 0x5561038d850582 0x204c52e83331041 0x5540b38c2f024e) (w 0x32ac1b1852d0026 0x231a0aac2071b0a 0xb0412d815519e6 0x5566c2852d040e)) (q (w 0x81c0aa8431144d 0x1aac32341559b0a 0x81c5df815487ef 0x1c2c16141558a5a) (w 0x2d2c1f68da08587 0x41c003800d0016 0x14b41e481551776 0x16840a14155840e))) (q (q (w 0x126e35a8a9887f3 0x10da24fc0030285 0x10ac66f45018a02 0x4e41f645678cf6) (w 0xfc6b6460f8282 0x111466046479b56 0x1acc3638c808cc7 0x8a435787648d53)) (q (w 0x1aec36385028daf 0xfbc1f885028def 0x2434022890a8df3 0x1dcc1ae86008dfb) (w 0xf7c1ee8293050e 0x2fd2300c3af0fe6 0xbc43db46ff9942 0x1c0e62283df0e03)))) (q (q (q (w 0x1d345a98aa909e9 0x80c1be83dc89eb 0x1c66064814486fb 0x34ea390c1f91bd9) (w 0x23d2392c4630902 0x31ac3bd4727857e 0x1d0631886d90bce 0x172a2a7c6570a9d)) (q (w 0x125421a47478a5a 0x1d3e2bc8bb88e93 0x1d1a3a8cb551025 0x15f427347478b3e) (w 0x1d5e2cf8b268eab 0x50c3a481f91779 0x171a3b4c5070a06 0x15c42e347778906))) (q (q (w 0xc323c1c5970efb 0x10d43b4849d075e 0x29c23b4c59f0e16 0xf823c2c52d025a) (w 0xf723c3c3dd14b6 0xdd618683df06ea 0xf7636d857d09c9 0x1d523c5c53714f9)) (q (w 0x7cc05047558a72 0x167464940a18b4a 0x1e862cb8c928f33 0x1ccc39a80b519bd) (w 0x312433786290d7a 0x1143688988816b 0x1e9615f89888f47 0x13aa3d3c23904d9))))) (q (q (q (q (w 0xec5f647ab81ee 0x2022254c2eb0952 0xcba3dac0e501ea 0x4bc404432f825e) (w 0x3c43e747bb824a 0x16c03188088f7f 0x1c1c19d89188f83 0x240426f896a8f8b)) (q (w 0x1f3611089008f8f 0x21dc4c587c50515 0x10ac322428b91ce 0x1f1c3e6828a8c8b) (w 0xa9c43b428b9316 0x1f162018cc6854f 0x94411582910e55 0xbd429f8207188e))) (q (q (w 0x14fe3e2893084a3 0xa9c1288d33125d 0x14dc63d42519316 0x4dc09e8806854f) (w 0x944153898a827b 0xa1a128c96b0516 0x50a145cd9305e2 0x4f406487130062)) (q (w 0x37a4227807708aa 0xff42b88b4b157a 0x2af222ac5230992 0x16742cb84451982) (w 0x113a395c6e50992 0x11542b88abd1a3a 0xff629184c907fa 0xd4c480822111cd)))) (q (q (q (w 0x7c1fe44558696 0x1b945fc840310c6 0x115412843fd92d6 0xc5a3e2c8770a47) (w 0x171c2e585710af2 0x24bc4d489ba8f8f 0x259464f87c7040e 0x3474403872b0a0a)) (q (w 0x7c3e2852701ce 0x1f161fe825112d6 0x94412a87711319 0x25ac26487c50a4e) (w 0x1f3c65f892e8f9f 0x15c42828965062e 0xff464084e90e56 0x149c27580231a3a))) (q (q (w 0x25ac37287c50992 0x1274250850487fb 0xff422a88768a0b 0x10ac5cf43fd84a2) (w 0x1ba45e244558e1e 0x1f162bc83148e57 0x66a312c62502cd 0x1caa3e7c0c9019e)) (q (w 0x26ec497472b899a 0x25cc15f89ba8fa7 0x231a1fec25107fa 0x2a7431247d7803e) (w 0x189419987cc8c4b 0x25ac29c82070fae 0x21dc1fe892f04a2 0x325a128cd850a46)))))))) (q (q (q (q (q (q (q (w 0x14cc59643fd8b2e 0x14ce16c826e8a47 0x1eaa312c4251b05 0x3cc3aa47ab880a) (w 0x1f362d08d5c8eab 0x5b427480191405 0x7fc2be8755185e 0xe36330838c8faf)) (q (w 0x1f6632c86350d2d 0x107e5a5841f000d 0x155424b84831c1d 0x1f6e0648bf8892f) (w 0x383a204c4091919 0xafc47f47e38ae2 0x119c2c08c4a8fcf 0xaee15d80a68fd7))) (q (q (w 0x2082102c20508dd 0xa1a237c131024e 0x1f7447a47f38572 0x40a3eec8ff0fce) (w 0xc5470747e78006 0xc561e48bbf02ca 0x20821ddc4b30775 0x31e23fdc1410272)) (q (w 0x165c1dd47fd945e 0x57a3ffc5c70b9a 0x1bc2a582e9004e 0x130c1dd8b3b0882) (w 0x10c2f9866b094e 0x88c0ae875b0d2a 0x96c1d185930572 0x27c444c83df1962)))) (q (q (q (w 0x2d7c43e808b0406 0x27dc3e8883505b2 0x23743f887f51582 0x14dc47984c5005a) (w 0x250c39188e90a32 0x23e40568ce111e2 0x1f7439488f70dea 0x93c47a8b7910ba)) (q (w 0x9e6c286310db2 0x1a5c34a82a10fe5 0x1c9c23f415d86b6 0x9c174c8fd09e2) (w 0x2efc3e287e28883 0xdba28cc5210ffe 0x172a2a5c68d0592 0x1c041ed45f39972))) (q (q (w 0x7f453083728cd7 0xdce64388fc83fb 0x18fa2a5c54b0d2d 0x9a31fc3ad027e) (w 0x23f41b9890117b2 0x1c44316847c804f 0x23dc02288ff0c26 0xdce01380010c2e)) (q (w 0x11447f876b004d 0xecc39987608deb 0x2dbc33782451c1e 0x1c245d286471826) (w 0xdcc37a89011ba2 0x185c47888f70ba6 0x9c00086130c36 0x1c540d54373849a))))) (q (q (q (q (w 0x1b045d741ab804e 0x6ac1d78133064a 0xdcc47a89010e16 0x9c12687151aaa) (w 0xb2421884928357 0x10c6534851886e7 0x124e37286631c1d 0x373a28cc70f0c89)) (q (w 0x1182322c4450cb2 0xff43d084e91506 0x132422a84930ae2 0x1186290870f0dca) (w 0x198e5fe8cc30869 0x1de215dc4a30575 0x17da024c04d0092 0x170418a404d897e))) (q (q (w 0x26da251c7270b7a 0x191c21946f58e26 0x1dc447f47019b56 0xe7a3bcc4a30ec3) (w 0x35941ef835b1c3e 0x23ac46682d907c2 0x23a41d681c88fc7 0x43c08a81191132)) (q (w 0x4840ee805115b2 0x156c43e87e310ba 0x23c430d83bb0aea 0x1b3424184970ac6) (w 0x17042de84a311fe 0x131428984c3107e 0x1de447588f311ea 0x9e47074121897e)))) (q (q (q (w 0x2d423e41c9895e 0x724478861b119a 0x120c24b804d0242 0xeea026c4a311fe) (w 0x13602681218ae2 0xeec2ac8c4908f9 0x72625188ff092e 0x2ff42ab87a10e91)) (q (w 0x24042de83bb0e16 0x72425188ff0ed6 0x269c34f41c9897e 0x409088f288fb) (w 0x13602681c911ea 0x1f74013876d11d5 0x72602688fd0243 0x23f40e48c871201))) (q (q (w 0x125423e41c9809a 0x4dc410447d8932 0x1284227820b19de 0x107c707845b0c3e) (w 0x59209bc529097e 0x1b0c35b872700ee 0x195c31986df0512 0x1b7c14486bd0bae)) (q (w 0x1a3203bc6330cae 0xc542c1857f026e 0x13439383c90a52 0x175c39d87dd11fa) (w 0x117c16d89590e62 0x18cc32b837300ee 0x1304648404d88f2 0x1960328c2280ef)))))) (q (q (q (q (q (w 0x4de33a85ad0579 0x17120b2c61d0a31 0x188c6b142898776 0x7242e342bd8ba6) (w 0x1c2c5b441c98b96 0x125e16e864c88bf 0x23f20d6c0f70359 0x126623780f70c5e)) (q (w 0x126624c87710861 0x126447f86e11545 0x11bc07b85270992 0x10c440e810488df) (w 0x416264852708de 0x4160828b7911f9 0x383a090c7150241 0x132424944318af2))) (q (q (w 0x1f9a237c46708c6 0x167470744938012 0x15ec14444998b2e 0x23fa144c76b11fe) (w 0x12643b582890792 0x148409088fd08de 0x1d2405a8d548243 0x324c2e284bf0e2a)) (q (w 0x1324290859f0c7a 0x484480870b020a 0x15c42184105804e 0x1407787ea8513) (w 0x122c20840ef83fe 0x1cd44ac401d803a 0x1f7a218c6950ebe 0x1072237c12f024a)))) (q (q (q (w 0x3642149c35b0526 0xcaa20ec7110852 0x1c4412082170572 0xbac1ad83068573) (w 0x10a406884ee8853 0x2b92066c6e7019a 0x1b241b0836717de 0xbac2e98711019a)) (q (w 0x30dc14340cd8dce 0x33437385d30482 0xbac06483268853 0xc2a245c7110852) (w 0x1b9c11385e30542 0x10a424580a90933 0xbac2e98711019a 0x8b437884768153))) (q (q (w 0x27a2066c6e70452 0x11b418582870886 0x178c21986f10cb6 0x1b9c0018229045a) (w 0x1d2c2fd85e08853 0xae45588657071e 0x10741218883007a 0xcd437382eb0e22)) (q (w 0xfb42f042b98ba6 0x174c06682b90cae 0xae605486e705d6 0x201a19ac76b12d5) (w 0x1dbc49644438ed6 0x90c21483ee8917 0x1c443048607042e 0x19bc05482eb0ba6))))) (q (q (q (q (w 0x1bc420e83ec842f 0x89c24c85e70042 0x2a437382eb0ba6 0x90c5a088828043) (w 0x10a617585d30e22 0x175424cc76b14b9 0x10a440384a38fde 0x33410b82b90152)) (q (w 0x30da066c2eb0ba6 0x2b4400542178dce 0xd9c36484cb088a 0x1814219803d0656) (w 0x85c14386e705d6 0x1c4406685d309b2 0x12643f742b98ce2 0x10a6121822904a2))) (q (q (w 0x12662f3876507d9 0x135432b85d50851 0x183412184990cde 0x174c37380a90572) (w 0x2cfc2f08711019a 0xae430682430932 0x33405486e70ba6 0x8a424c42b98e22)) (q (w 0x1824303824307de 0x33405486e70ba6 0x14d422942438e22 0x100c1f785e10d06) (w 0x90c15c841d045a 0x2a437385d3019a 0x181c251808e819b 0xfbc2328471071e)))) (q (q (q (w 0x2a424c8229044e 0xbac06684c90d92 0x90e37387110ba6 0xae6388842f1b21) (w 0xfb42068671000d 0x23c32b84a2871f 0x179c2f0822908ca 0x841438737071e)) (q (w 0x1c4430686070482 0x90c05486e705d6 0x23e2e980cd0572 0x1034003873706fd) (w 0x841f782290bce 0x2a437382eb0e22 0x10ac2e982b90486 0x8630e80cd011e))) (q (q (w 0x1b9c03c8b2f15d9 0x2a60ec8878811f 0xbac53689330f51 0x21a4022886a819b) (w 0x23f400088f48483 0x1144b7424391e6 0xbc452d42b992ce 0xe3e076862086ff)) (q (w 0x8c60fc838b0461 0x195c6e78cb50a9d 0x2d605a88d0881b 0x142220ec70b0ead) (w 0x28ec3898ccb086a 0x7cc2a283408853 0x15c42bc88328683 0x126636787a2885f))))))) (q (q (q (q (q (q (w 0x148a01ec03d0a01 0x4cc3dd44a38e0a 0xe3e07c838e895f 0x177a0e6c1f70399) (w 0x40436b41f78af2 0x136610387468983 0x1e82280c7330de5 0x14dc1ee4509899e)) (q (w 0x144e294862487bb 0x23a23ec5ad08f9 0x1b8c2ed408f8756 0x35e36f80d68a33) (w 0x1faa291c70d0c59 0xa4c0ae4557800a 0x15660978b4e82bb 0x1ea0f4c1e904e1))) (q (q (w 0x1224392407b8dce 0x160e37285f884e3 0x116a21bc769086d 0x1c5c00045bd8a86) (w 0x1e45108d108b83 0x13fe11d84ff074a 0x20f22eac7d91c1d 0x81c46c45db8cb6)) (q (w 0x182415486668bbf 0x1ccc2c845e38d22 0x177c2aa88b88b23 0x88429945f9840e) (w 0x21dc2978cec8a67 0x18165d28b0c8bf7 0x1af43b982a90c11 0x11fc48046098e12)))) (q (q (q (w 0x9e41ff81708c1b 0x5c62f6851302ca 0x204a13cc27b1035 0x60e1f783f10306) (w 0x248a30dc0790645 0x187e49589210b82 0x128a310c5751565 0x167c64944a38c72)) (q (w 0x3ac65746258e16 0x88415685e281d7 0x174c38786070452 0x1b9c30e8dcf076e) (w 0x178e19d88d6855b 0x18b62d087771779 0x2f240b580350f99 0x4b43c2852d03e6))) (q (q (w 0x18be2618bb2825b 0x10d2326c59d13b5 0x171464f8503096e 0x12de35f86b508c6) (w 0x2994333ce15050d 0xbc43334395872a 0x17044b846678d8a 0x14e4296867192d2)) (q (w 0x1a362cd877c8d07 0x2392348c4bb0731 0x11f42e546cd9842 0x171c24185ca8d9f) (w 0x13144f287888daf 0x19f633e83f68dc3 0x23fa056c0ad11c9 0x245c43a82610662))))) (q (q (q (q (w 0x239436680ad1166 0x2b647282a70db2 0x2b45bc833b10e9 0x2b45aa8916815b) (w 0xa9e3ce8b88815b 0x158203bc54100ed 0x285a0bdc17b0aea 0x19c22a0c4cb0ae2)) (q (w 0x5643428c69183e 0x4cc22446718d06 0x81c49685c112e2 0x1b3634180f502da) (w 0x1bce34181f302d9 0x1c5e05685c11311 0xcbc07a80e50fdd 0x1cc63ca8ae08e4b))) (q (q (w 0x16ae39985ab0ec5 0x25a445d86711a41 0x1d1e05689890e2e 0x22ec3a5c68318cd) (w 0x1d1e05689890e8e 0x1d2c3abc4df1311 0x2f23a5c71712d2 0x15c422284b5013e)) (q (w 0x26ac39582c7078e 0xc744ce87ef00e2 0x1d2c59a84f1034a 0xe1c3c98c2f0e8e) (w 0x5b438b896908e6 0x1b1c4ce42c7840e 0x4a609483c7835a 0x25a40b682c7115e)))) (q (q (q (w 0x81c3a58717166a 0x30bc3f742c78d06 0x11ce29e88bd1822 0x81c23982c70ead) (w 0x25a2163c71712d2 0x111226fc71709be 0x26ec59585710b46 0x1fbc03889ab0e56)) (q (w 0x1c5c4b4816d185e 0x137e3a384df1312 0x1fba3a5c79315cd 0x27623abc131024e) (w 0x10223b2c4cb0ae2 0x36123b4c53901f2 0x3e437487d70e8e 0x1dde65389710a72))) (q (q (w 0x1a5216fc2ab05bd 0x13ac16f86930bb2 0x2cac18689a7078a 0x12cc29c85a30cea) (w 0xe6437480f9061e 0xb7e0d287650ed2 0xbac0978b31091d 0xb7c48b870d019a)) (q (w 0x15f407c89070dd2 0x4a40b342df8eee 0x1ba407c81f30de6 0x4a605689890a72) (w 0xb7c1038ba10be5 0xe6429c80f90b46 0x4a445787650ed2 0xb1c26f892c8253)))))) (q (q (q (q (q (w 0x11cc1e3875712e2 0x1ba407c816702da 0xb1e3bb857d0a72 0x263416382071349) (w 0x4a605689890252 0x2634385893d0d3d 0x81c13c87af0916 0x25c42ce80ad1312)) (q (w 0x19c40b642c78e8e 0x10b458282c702ce 0x25c434084c90b3a 0x1ddc2be81290e8e) (w 0x1d944c487690732 0x1ba407c80ad0a72 0x6b400b8c748253 0x31d20d6c6e901f2))) (q (q (w 0x15740c242c78d62 0x65c35585070372 0xbbc3bf830906be 0x1c5c4b881690d0a) (w 0xb1c181812912d2 0x1d5c0ac86cc832f 0x25a438b8971032e 0x307c34241978252)) (q (w 0x1c5c4b8819702da 0x25c4296812912d2 0x88409489690e2e 0x1c5c2518970832f) (w 0x26240dcc12912d2 0x1c942244197832e 0x26240cb89a50fa6 0x2f9c103892d0372)))) (q (q (q (w 0x3d407287570d0a 0x25a438b8971032e 0x65e6c281298252 0x20720dcc2eb152d) (w 0xb1e296812709a2 0xde43f780310f4d 0xd7e359866685bf 0x79e3e281e70391)) (q (w 0x23f21e2c7270ec1 0x102c27344498ee2 0x6ce0d98c448817 0x1c540138afd11d5) (w 0x9e6a08b7910ba 0x3612165c2d70595 0x1ac433e4027804e 0x331c00b874288e7))) (q (q (w 0x9c174448b8d86 0x7e445b42e99202 0x128e0408b14891f 0x1dac36486df11fd) (w 0x4e4179832b06ce 0x874410828709a2 0xd9e01388fd0446 0x10541b3854f08fd)) (q (w 0x8ec31485d3057a 0x240417488f50e22 0x28ca15ec02711fa 0x13436f80d7081a) (w 0x9c47e812108fe 0xaf448082e911ea 0x9c3b788fc809b 0x187429140d791d6))))) (q (q (q (q (w 0x1c9c47f898f009a 0xc32090c02711fa 0x1d4c0d542bd8b3e 0x13433782bc8357) (w 0x11841e241218242 0xaf601388fd11e6 0x167c3b8892911fd 0x23ac15e85c111ea)) (q (w 0x23f40268121075e 0xf3c480404d804e 0x9c47e87710ede 0x197c652822a8243) (w 0x18cc13483ff16ce 0xba61af8324857b 0x104c4a1863d11e9 0xf1604180bc86cf))) (q (q (w 0x2d82174c37905d1 0x2474479437980ce 0x23d40a285c101a2 0xc8c3fd85dd0076) (w 0xde4390837105d2 0x1e41ed879506be 0xb6430985f719b6 0x48447580130056)) (q (w 0x13447b8617119a 0x24020a2c02711fa 0x1c4c38688f50882 0x484475804d028a) (w 0xa242d98c84828b 0x23340d588f303ce 0x1dac48083af04be 0x9c47e801311fe)))) (q (q (q (w 0x10da174c12111d6 0x140c34b88cd0c82 0x12340d58d4d193e 0xa2470788f30486) (w 0x371416a86750d7e 0x16d42df8093061a 0x1c3402682e9040e 0x14041dd8145075e)) (q (w 0x4c47f876b1202 0x9c47e812111d6 0x1af470a87728357 0x5141218baf0d5a) (w 0x240416c8b130f2a 0x9c47e88ff0ed6 0x48447580130406 0x1f2c5cd84908487))) (q (q (w 0x19d40288b531c1e 0xd9c150829f0cd2 0x3454049830d11e2 0xebc386804d11ee) (w 0x20fc28083bb028a 0x240416c8b130412 0x146c00988ff0ed6 0x23d408a802711fa)) (q (w 0x21740d58243020a 0x23ac0fc8899040e 0x168c2ea404d8242 0x14041dd82d9009a) (w 0x4c47f876b1202 0x484475802711fa 0x97c6c2404d9b0a 0x1dac480804d020b))))))))) (q (q (q (q (q (q (q (q (w 0x9c47e801311fe 0x79a026c12111d6 0x14b40e441218a72 0x23cc2e088f50b3e) (w 0x48601388fd0242 0x516393852d0629 0xa8a0d5c0270891 0x6ac47f87270e16)) (q (w 0x35e47580d71202 0x23f20d5c0330495 0x1344748027067e 0x4840a2860c809b) (w 0xf2c026885d14d2 0x9e01388fd01ae 0x1a4a026c5a31029 0x19d4259830d0526))) (q (q (w 0x15cc2bf896d0b46 0x1cb42eb86570fee 0x486107802681af 0x9a0a2ca8d1b09) (w 0x24320e4c20f0666 0x2a42082c1c9020a 0x41449141c98b32 0x41606b89710ee2)) (q (w 0x24320f3cb2f004d 0x1bb2107c0130666 0x12842e542438716 0x15fc0e984b30d26) (w 0x1fdc51985490e5e 0x90c32b8373088e 0x83c013841b0716 0x1dbc3b5892312e2)))) (q (q (q (w 0x41638a810512e6 0x414103833f10d5 0x90e009890d041f 0x181212fcca9004d) (w 0x1a6a144c4bf0c4e 0x79402542a3897e 0x1c346c282d91626 0x25cc38a820f121a)) (q (w 0x25c41e58a6b0ed6 0x25c2025c1050486 0x1dbc3b8897301ae 0x9a06bc04b1246) (w 0x3b416f41058716 0x1ba447683cd0e96 0x32620f2c8c11442 0x245a094c2bf0252))) (q (q (w 0xafc110812903ca 0x21d41a988e48253 0x2d544c441e5832e 0x23920f2c91703ca) (w 0x7940cb88750676 0x14243cc800a83cb 0x174c30e8216841f 0xb7e29087828487)) (q (w 0xba635886b90199 0xc5637286450369 0x102a010c021004d 0x5641e3435f8af2) (w 0x274a0acc6e902b6 0x178a1b3cb730e2a 0x2dcc29b886704c2 0x1c5c4b4438b9212))))) (q (q (q (q (w 0x2d0c1c543bb92e2 0xe2e1b3802704a6 0x2e221e3cc8712bd 0x12fc3ce8c09006a) (w 0xe2c198856a879f 0x1454628438b86ce 0x93c4a9440b81ba 0xe2c5aa8908881b)) (q (w 0x15b443f438b9686 0x106e198890c8827 0x384450856d0eb1 0x1b4410181f9110a) (w 0x14dc4a880450e2e 0xf1c2b58b730a1e 0x3861b3838b1686 0x3860708b430819))) (q (q (w 0x114a0bdc59b02f5 0x351c29943678846 0xf1e11986ea8717 0xde616c864106f1) (w 0xa2a206c59f0125 0x1c4c5a483210e62 0xd74622428b80f2 0xbea1aec795073e)) (q (w 0xbac1ae42fb8cd6 0x20f434986270366 0x108e25f801307ae 0x109631384251785) (w 0x12fc062836f0d29 0x1bbc31e8586886f 0x134c231846d0b3a 0xa84349844186de)))) (q (q (q (w 0x4c03c83ab07a2 0x1c0a1e8c713097e 0x1102164c2c907ae 0x4c349842304f6) (w 0xb241ef8713097e 0xb2627b871307a2 0x2ebc18686c10365 0xf4638983af0b3e)) (q (w 0x8a44238015199d 0xbec16482a106ba 0xf4427b87130026 0x14a41bc84bf084a) (w 0x1edc31984368453 0xf4411483a50756 0x12fc294842506f2 0xb2616a838c8453))) (q (q (w 0x1dac4b985c104a1 0x12fc22b84390512 0x1004001801708c6 0x8a41dd863304d2) (w 0x1704435435d8026 0x170419a438d90d2 0x10e21d5c0d7066b 0x123c6b385b116c6)) (q (w 0xd7429a81f70af2 0xc25f846308ce 0x317c00341f78452 0x2e221aec3af0a02) (w 0x139c21c80150c4e 0x12fc00385711ace 0xf4620285350006 0x1e5a200c4211b05)))))) (q (q (q (q (q (w 0x7e45cb8be307aa 0x302424e85df0b96 0x10041bc8003097e 0x190c29a840507a2) (w 0x17321bcc4bf0a6a 0xeaa1e8c5cb0aaa 0xd7600983bb06ba 0x10064b985c112d5)) (q (w 0x8a40fb837906b9 0x8a632a8d0083ef 0xd7644485c1110d 0x2af21bcc3ab0775) (w 0x94c01344238ed6 0xcc018832084a7 0x13fc20182a2886f 0x33b2220c5350c82))) (q (q (w 0x15042298cdd0842 0x9c1a585350806 0x19041b884bf0882 0x11066c282d90f02) (w 0xb641508b130755 0xe52224c0130776 0x230429986e7063e 0x9c22480790c92)) (q (w 0x1544220838d0696 0x361416c864106e2 0x183c1f78452863f 0x114a1b8c1410272) (w 0x107c005800d07da 0x14a4062837107fa 0xff420f43718e26 0x1c4c29481390f66)))) (q (q (q (w 0x12fc3198370872b 0x36120fbc1f7063e 0xb643ec431f9276 0x7dc25f83719b0a) (w 0xdc625d837083ef 0xebc20fc76b12bd 0x140462f84dc8883 0x4c4ae8441083e)) (q (w 0x148a0fbc1f706e2 0xe2c08e43718c02 0xeec09481e48717 0x65c43a412992e2) (w 0x29145d2869883cb 0x21a220fcbed07b6 0x1db4458444196f2 0x221c02288888893))) (q (q (w 0x16042ba800688af 0xa9e25f82a688c3 0x2a520d1caf10345 0xc2a233c88701f6) (w 0x317223fc2ef01da 0x1b7438f448f8cf6 0x26c47038b588943 0x26c1e181ca89bb)) (q (w 0xa5e14b8bc28787 0xc2a089c1190225 0x1d7c4d386c1012a 0x13e600584f889bf) (w 0x1ab41fb893d08e5 0x15405643f78b3e 0x247c06d895f0eda 0x2b202ac0e11686))))) (q (q (q (q (w 0x254c02284738eda 0x1544a88c7b0a56 0x3845a1895f123e 0x7fc2c3405581b6) (w 0x11b423185c50b96 0x14262be80ea89ff 0x9a28dc1df14a9 0x137401343898712)) (q (w 0x103e2078b3889bb 0x1ca291ca93004d 0x32ca299c0bf17ee 0x100c2c140498092) (w 0x3fc01345498a7a 0x154625d8a768a9f 0x9a078c0f1004d 0x16a433145538aa6))) (q (q (w 0xbbc013455588da 0x72c14980b685df 0x11d623a80268397 0xa3207fc0ff0345) (w 0x3dc1af41a38d5a 0xf042d5428d8a72 0x11f623e84d886bf 0x9a1c9c393004d)) (q (w 0x8640134225844a 0xc1618280268433 0x9a184c309004d 0x264c01343298652) (w 0xc1e18380268abb 0x9a1bdc37b004d 0x3e40134387870e 0xc2e185802681f3)))) (q (q (q (w 0x9a181c303004d 0x2654013456b9372 0x40e17a81028b07 0x9a2cdc6e7004d) (w 0xbd408540fb81f6 0x3a607480268217 0x9a072c0e5004d 0x3d401340ed81da)) (q (w 0x406080802681eb 0x9a2d5c6dd004d 0x1ba401345b38dc6 0x87e10f80268bab) (w 0xe7a175c2eb004d 0xbb4013439f85ea 0xe061c0802685db 0x9a1c1c383004d))) (q (q (w 0x89c01342218442 0x8ae17a822a844f 0x9a17fc2ff004d 0x2b9c0134397872e) (w 0x142e28580268bb3 0x9a2f1caf1004d 0x2e1c01345cf8b9e 0x85610a80268be7)) (q (w 0x9a2fbca6d004d 0x2ac401346019662 0x18366b480268c0b 0x9a307ca67004d) (w 0x2d64013447788ee 0x190e5d480268c53 0x1e52322c6af004d 0xb94013464985ea))))))) (q (q (q (q (q (q (w 0xc7618e802685cb 0x9a32fcb49004d 0x270c0134663917a 0x19ae5b880268ccf) (w 0x9a338cbab004d 0x2ec01341f583ea 0x19ee62080268177 0x9a33ec689004d)) (q (w 0x31540134681949a 0x17462e880268d0b 0x9a344cccd004d 0xbd4663469b8efe) (w 0x1abe66780268d3f 0x9a359cc1f004d 0xf9401346cd976e 0x1b76634802687cb))) (q (q (w 0x9a371c803004d 0xf3401346e7991e 0xf8e1f18026879b 0x9a374cd8b004d) (w 0x6c401346eb9b2e 0x13be27780268363 0x9a141c283004d 0xc44013417982f2)) (q (w 0x5de0bb80268623 0x9a08ec11d004d 0x32ac01346ed9c12 0x1c0e50280268de7) (w 0x9a365c6cb004d 0x1dd401344fd89fa 0x98613080268e3f 0x9a03dc07b004d)))) (q (q (q (w 0x1464013422d845a 0x30e06180268a33 0x9a1cdc2f50735 0x130401341fb83f6) (w 0x19e633c80268983 0x1d0214ac295004d 0x91c013472185ea 0x177617a85dc848f)) (q (w 0x9a392c7bf004d 0x2e64013432f865e 0x1cae39580268e4f 0x9a254c4a9004d) (w 0x8c4013408f811e 0x33606680268463 0x9a10bc217004d 0xbd4249438f871e))) (q (q (w 0x1cb661e80268927 0xaf2397c765004d 0xab401342bd85ea 0x6e60dc8026855b) (w 0x122a0cbc197004d 0x266c013448b85ea 0x6b60d680268e63 0x9a1c5c38b004d)) (q (w 0x1ed401341e583ca 0x4a609480268e83 0x9a174c2e9004d 0x564013447f88fe) (w 0x119e233802682b3 0x9a29fc2f50a7d 0x128401342438486 0x137e26f80268943))))) (q (q (q (q (w 0x9a17ac2f50a91 0x35c4b7402781fe 0x259c5ec896281ff 0x1d0e29685548a93) (w 0x25bc4c5802912b5 0x361419986f28053 0x4ec09a88088e8f 0x1a5c24085e48e97)) (q (w 0x1c0e344818cb2 0x13145f441c78016 0xe0418547598a2a 0xacc05f438185da) (w 0x8062f182010552 0x6123b0c2031121 0x1b9432541858ab6 0x1f5a2adc5210992))) (q (q (w 0x1b6c117464b8a72 0x1d960c1881e845f 0x15c400687db089d 0x108a3b4c8630af2) (w 0x1c1cc83ef0586 0x8bc422842f0016 0x15ec2b885790ed2 0xc0a117c4c910c6)) (q (w 0x1dc44b442c381ea 0x16a43af4423857e 0x1c5a2d4c70b0e66 0x15c40da4769808a) (w 0x1aec18447758af2 0x167c36746bb8d56 0xd761ae88908d9f 0x69c08783391b09)))) (q (q (q (w 0x15b406f84f1009e 0x25dc1b887690932 0x1d34103843b015e 0x131428887910fca) (w 0x13e3b484f71122 0x262c1d783751b89 0x81c02785890b26 0x1eb2027c20704a6)) (q (w 0x9fc448897703a2 0x1da4278843b0056 0x238a015c04f10e6 0x13c439802b068e) (w 0x94309838a8057 0xac6c2897d0a22 0x7ba012c5c1122a 0x20cc03884bd010a))) (q (q (w 0x5ac63e80a70852 0x1344103852d07fa 0xbcc6c9827d04f6 0x10ec099871314ba) (w 0x14b42ac402b834a 0xf7a015c02b040e 0x14b45e4404f875e 0xae103802b0266)) (q (w 0x25ba042c4c30a65 0x9601289150056 0x4b43c284951779 0x11b42c388588057) (w 0x120c54840a788c6 0x173206fc59f09b2 0x17820d3cbbf09c2 0x7be1ff86590c66)))))) (q (q (q (q (q (w 0x302c00f829d0455 0x1adc35c8c330ef6 0x9fe35d84a0803f 0x12ba19ccb7912dd) (w 0x35c19c437187c6 0xe2e177830686eb 0x19e217dca4505f5 0xafc4b743fd83f2)) (q (w 0x19429e882c87ff 0x18cc17a4429929a 0x120c25884f885eb 0x10a44a684cb08c7) (w 0x125427c42f585ea 0x18ec4ff8459090a 0x1b0c29e84030dca 0x10a44a680650996))) (q (q (w 0x118c33d406585ea 0x2534265842900ca 0x114c02e83ee80cb 0x1eac31984bf08ba) (w 0x1b944a6853d00ca 0x100c6ba405d8806 0x127434a40658c66 0x40c115800d04ce)) (q (w 0x17844988017053a 0x1b9435b86b91866 0x12fc319805d0806 0xbd641785790a82) (w 0x824498801500d9 0x302415185cb0916 0x12fc319805d0806 0x341f742a3905e)))) (q (q (q (w 0x174c1808173002e 0x10a64d287d282e7 0x1a5222cc4bf0862 0x1b4059c5cb0166) (w 0x3374604805d08b2 0xa8c2018633097e 0x15e42bd82f502e6 0x5ce032882f0a82)) (q (w 0x19c00a848b1261 0x20bc0b982f58806 0x1e020b9c22f0c66 0x127469f822b04ce) (w 0x106421c844d05ea 0x8bc03286330806 0x99c210842e84cf 0x262a133c17300ca))) (q (q (w 0x2cc036876d0862 0xbd424e82a31256 0x302421c8989089a 0x30cc1808db10832) (w 0x18cc02e840304ce 0x196117817300ca 0x10ec02a801f0a75 0x7e03286330806)) (q (w 0x124c29f805f105d 0x18cc02e801f0006 0x13340468102803f 0x7c27284e70d86) (w 0x18cc02e84030dca 0x17c550800a803f 0x132c34f83f103de 0x139407e80eb0d86))))) (q (q (q (q (w 0x7c31984030dca 0x2c258836680ab 0x7c2be805480bb 0x18cc1f78d74803f) (w 0x156201801f0e56 0x17602e84b90c15 0x19611686c30ccd 0x194201805d00a9)) (q (w 0x243200fc633003e 0x7a02ac44b0226 0x132c27c401f8a82 0x89c2f2405d899a) (w 0x14d400f40658cb6 0x1b60768308803f 0x1bd2046c1990c09 0x12dc18b40b38a5a))) (q (q (w 0x3ae35f85030b8a 0x2af207ec76d0ed1 0x14a41e481071776 0x12e022804a8227) (w 0x127a022c0450672 0x310c4b74005800a 0x2f6440c417392b6 0xcc443541999066)) (q (w 0x20ca0f7c2bf0672 0xcc4439422d8b2e 0x93c0f7815504cf 0x1a2a0f7c33303de) (w 0x81c02282e501f2 0x21a2022c1ef02aa 0x259c02282a3867e 0xb960f7868b0e4e)))) (q (q (q (w 0xb940f7857b04bd 0x167422a80ea84bf 0x126a075c6bf0d6a 0x341f786f907f2) (w 0x3ac32e820f000e 0x1a0427d86b50d7e 0x1140828447061e 0x1382075c3c903de)) (q (w 0x1c9c2ce85b50e8e 0x3572107c0eb03de 0x2c003800d0286 0x16cc082830685cb) (w 0x292c28342f585de 0x41426882f50192 0x1fda064c20f03de 0x414064846b193e))) (q (q (w 0x15fc10782e503de 0x111c02283c901d6 0xdcc6cf40c9861e 0x12cc06480050a0a) (w 0x111c187820f05ca 0x3ac2bf83c9008a 0x1462002c1ef0462 0x140f786f30b7e)) (q (w 0x9846c240059b0a 0x7bc02582b9088e 0x16002825f09aa 0x178c38f852314b9) (w 0xbac2ae818f0d56 0xf1c2f1404b8fc2 0x1d407d85830e62 0x1c0c191404b8096)))))))) (q (q (q (q (q (q (q (w 0x21da064c2eb0e1a 0x2ce2075c8610ede 0x4c5f2418f802a 0x21ca0f7c3af10ee) (w 0x7be0f7820f96aa 0x2c02118c11d00a5 0x170448641ef83de 0x81c463425f9216)) (q (w 0x15ec2b742618a5a 0x88402942e5989a 0x3fe17280fe85eb 0x65a180c27700a5) (w 0x1dac4b343178ed6 0x3d41308d8486cf 0x81c090426186ea 0x1acc0cb8a5d0886))) (q (q (w 0x1c9c10381550a5a 0xf1e2cd830686e7 0x9861ba826106e5 0x4c40b5805b1b09) (w 0xdd413082070a5a 0x39417783088263 0x4cc047865e84c3 0xdce072838a811f)) (q (w 0xdaa1c5c6cd109d 0x1b04183436b85da 0x2a9402943ef8d5a 0xcd4014896687f3) (w 0xbb41e3433589e2 0xf1e18182070f0e 0x484053c0a70b61 0x4c427881490cc6)))) (q (q (q (w 0x150c1038389020a 0x59c1fe85f90bbe 0x150c1038c2f078e 0x9443448a248807) (w 0x111425a847a8833 0x1a2417f84eb1902 0xd9c20c42ff8e5e 0x10660828197070e)) (q (w 0x1064210c5c10051 0xb4c31482b705fe 0xc7406881e709ba 0xe2409884f10292) (w 0x2de420183c706f6 0xade1038167185e 0x2c8c16e81c307bd 0xade1038167056e))) (q (q (w 0x13c42e084dd0051 0x1002169c2070262 0xb4c4b3836709ba 0x13c415b853903ea) (w 0xf1c08281970262 0x7d65bc8403040e 0x65c1b3812112d5 0x2de410383c7020a)) (q (w 0x6b46178070856f 0x1c61038d210a72 0xadc2e081210051 0x4c42788b79040e) (w 0xff420181f500e2 0x1c627884208053 0x281c2a2801104fd 0x32c40f34011840e))))) (q (q (q (q (w 0x52436e8334835b 0x4140cb813109e2 0x6b413583df074e 0x30bc0b681670442) (w 0xa40088207070e 0xcd20a4c3c70806 0x52429c8a21051e 0x65c1bd83870262)) (q (w 0x4420183c7020a 0x81c01486ed0052 0xa600f89668023 0x94a082c44112cd) (w 0x460088149840e 0x29e2ef85f9014d 0x5244858045062d 0x4407c81310b82))) (q (q (w 0x1140908400808b 0x4c400880f909e2 0x2de44c54045840e 0x4861038121008a) (w 0x94c0388543014d 0x2de415c8a3107fa 0x3e4078813109e2 0x1d4c02282070022)) (q (w 0x16c02940118242 0x17d42f886a0808b 0x2b041c8880f106a 0x147a02dc7f10fea) (w 0x192a053c5810976 0x18e4029412181e6 0x52613980528263 0x31220d6ca8d00a5)))) (q (q (q (w 0x7d62d685670d7a 0xa92110c1330c19 0x14b423e426b85aa 0xc8c11985e284e7) (w 0x1dc4439427f85d6 0x184c04381b2854b 0x29f45118c730a1e 0xbac2e088730b56)) (q (w 0x21e1e0886f0e1a 0x311215bc5d50f15 0xb4e175852304f2 0x21c43482b70549) (w 0x23840f2813f10d6 0x21e38683c10aba 0x2b1a152c4bd0789 0x92419342b78e1a))) (q (q (w 0x1c3417582b7077e 0x142c1488a84856f 0x7bc1c9808110e6 0x7be38682eb0d3a) (w 0x6a604082d70351 0x317c2618ab90015 0x1dcc143836b02fa 0xe411f85e30352)) (q (w 0xadc0f7832b0066 0x5f642a870d05d6 0x138a0f7c4c3017d 0x23bc13d82af0abe) (w 0x12f4013819d135a 0x153c2be80090162 0x20c4778256804f 0x15f40f780270172)))))) (q (q (q (q (q (w 0x2ec33e869c804f 0x9c43485c110e6 0x50401b803110d6 0x76c41b817d10aa) (w 0x215c0ea875308d2 0x26ba058c1cf010e 0x9f41c980810f9e 0x2ffc2db8200833b)) (q (w 0xbac53e8323060e 0x2e2100c69d0e1a 0x19fc25240b98986 0x33b401e84b50b46) (w 0x67c65b85350bc6 0x1704434857d0a12 0x33c068820110e6 0x21a201ec13910d6))) (q (q (w 0x16ac2ea88730b82 0x207c09c886b007a 0xf605c808300fa 0x16ac2ea838d10e5) (w 0x67e29a85088173 0xe3443989d514f9 0x4e421d80b9033e 0x178a039c81f00e6)) (q (w 0x5c2cd830b0c5e 0xbac01e807300fa 0x27c676403d833a 0x138c039c7330ee6) (w 0x27e5cb85570b3e 0x2adc03981eb09c5 0xaec04f881f019e 0x2c4141819d007a)))) (q (q (q (w 0x1d4c23481cf02fa 0x76c41b81d510aa 0xdaa01ec08710ae 0xfbc143881f019e) (w 0x9fc119819d0b06 0xa0c38180c90aba 0x1e9a039c8550e1a 0xc8c34e82cf0432)) (q (w 0xf4039823900b2 0x215c0ea81db106e 0x1c340e782eb010e 0x1660998be6807b) (w 0x1ce443802d1112 0x228c01680591149 0x1b2c309807303aa 0xb3c10c82770d12))) (q (q (w 0x1a40e782eb04f6 0x1661f1889e805b 0x1834092832f03aa 0x1ce01e8215005a) (w 0x7ec10f85cf06b9 0xb6c1a689d0810f 0x21a034c06908d6 0x1cc03480f5079a)) (q (w 0x8843068323024a 0x1c34175802d0d3a 0xb601e832f042a 0x4cc18c827f06b9) (w 0xb0c0b185cf02ea 0x3d410f83cd00c6 0x1a638681cf05d6 0x1ce41181db113d))))) (q (q (q (q (w 0x1c0c2d585d506b9 0x14b4386855d019a 0x1cc09280e502ce 0x8540e783cb00d2) (w 0x75441d4069865e 0xb4034807383c2 0x22b2016c03d042a 0x1a645288a30b82)) (q (w 0x18ac67a85390a8a 0x183c3758249007e 0x22b2043c2150e1a 0x16204fc8a30002) (w 0x166043812f024a 0xf410a81cf03aa 0x85402c4087805a 0x2c61c58a5c80b3))) (q (q (w 0x3c424875508dd 0x212a05cc125025e 0x5b405c86cd02b2 0x1b3440440cd943a) (w 0x2c406685c1109a 0x4940978133052a 0x5d61b8803c819b 0x1ec2e083e30171)) (q (w 0x3340ab854502ea 0xb4043805903b6 0xd7202cc03d039e 0x3c407c8cf50a8a) (w 0xcc01f862b02c6 0x16430786eb0492 0x73c01e802d010e 0xf042ae402d8e1a)))) (q (q (q (w 0x77c0ec870d10f2 0xa940e3403d805a 0xad418685990b46 0x92434c83bf0566) (w 0x73c19382eb11a6 0xf446986a50e1a 0x16601681d905d6 0x2c25a80991629)) (q (w 0x1ee04085750b02 0x1ec0d0818904ad 0x1a741dc83930102 0x2600482eb11a6) (w 0x43b98bad1149 0x9c30b88a30352 0xcc01c823f115a 0x164004832b0aa6))) (q (q (w 0x14c46986a5114e 0x76438681cf05d6 0x227a004c03d005a 0x1c0c11c832901d2) (w 0x15744fa83270c1a 0x1c34175803d0012 0x1a12004c02d03b2 0x1ab42ec403985d6)) (q (w 0x8cc0bc82191702 0x1c34175827f0646 0x6cc639403d8782 0xf41e0870d05d6) (w 0x71c2d1818c807b 0x33c0688ab7196e 0x1665cb889f0e32 0xc405d8027013d))))))) (q (q (q (q (q (w 0x1ee4528059006e 0x184c30b86e71159 0x296c28588ac810f 0x20445180b70b82) (w 0x1a741dc80270726 0x16403d80370062 0x229c0298087114a 0x67406a87c8804f)) (q (w 0x16ac67c8bff1142 0x168c36885c1115a 0x16042be81c71146 0xbac2b18db50aea) (w 0x8cc0644059821e 0x1704451854f0cd6 0x16401380db115a 0x9e45382eb114a))) (q (q (w 0x118202cc59f04ad 0x67434e805918be 0x4e40a0889f01f6 0x2401e86a5004e) (w 0xb40a581d903be 0x169c7014027839e 0x378c0c3809c807b 0x173c1ae85790ae2)) (q (w 0xf0a02cc27d044a 0x221203dc2810c06 0xd7436880770f92 0x16406a867108ce) (w 0x222c2b1807b007a 0x238444983c10b4e 0x4d4203800f1112 0x146c43c813f0276)))) (q (q (q (w 0x77c004810f004e 0x260e7802d03b2 0x9e0ef81d510ad 0x9e01380a910a9) (w 0x39400781d5113d 0x84004402d81ea 0x228c2e088a48013 0xd740ea8068807b)) (q (w 0x16629c85450a5a 0x227c0f080611075 0x18441c406990f2 0x1a40ea81db001e) (w 0x59c617816d024a 0x1cc1ae400f839e 0xc9c0dc80570e0e 0xb417e862b02d6))) (q (q (w 0xbac02c800f01f2 0x1704425400f839e 0x784016c84d109e 0x1c1c18880f906ba) (w 0xcc1de83270d56 0x4ac1758057086e 0xf2c0e780cb025a 0xdd202bc00f0142)) (q (w 0xae42ca40598b82 0x28c2034c0591316 0x3e403489610846 0x4b402b81630682) (w 0x240e780a10196 0x1d0202bc00f0256 0x17442968a5d0b82 0x5ac1a080f501ca))))) (q (q (q (w 0x20ca034c12b02c6 0x11c412387410b82 0x1744232846b0eca 0xc3c07a80e502c2) (w 0x14b402c40738296 0xdcc2fb839c80b3 0xae434d817f0b36 0x14e41e5805914ba)) (q (w 0x16603085450a5a 0x1644b084230209 0x14b41ae81e1005a 0x11c17485390a8a) (w 0x4ac02b806900e6 0x52c0e782eb001e 0x230c3ef400f8796 0x36143e0864f0b82))) (q (q (w 0x14b429c8725039e 0xf2c1748871008e 0x15e007812b01e2 0x15a419386ab0bed) (w 0x16617584370066 0x5c2b486bb0ab9 0x15c02c8a5d0652 0x53c39282e910e2)) (q (w 0x3c07883cb0256 0x14e41d58a3c80af 0x73c0a781670a5a 0x1ba40cb80f10012) (w 0x59801e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(2,16980123703),(3,119860593524869),(4,1148518514655920161),(5,119860593524871),(6,119860593524883),(7,6752210976636567715873),(8,12953264180),(9,16980123831),(14,116561655931021),(15,1745097),(16,15503646772),(18,614076595801589187452196012063),(19,711654513232584737),(20,136352931709012),(21,7969961823724312453273),(22,1117010369560313872),(28,100615851122740),(30,963886879094022174),(32,41),(34,84121834545192),(35,972878135497531540),(36,65969592438666819680305173564225691666),(37,614075690214249837972197146676),(38,140202229751968),(39,1148524020133920928),(41,1376296),(42,963870386418819095),(43,6752224487435449827361),(44,6752197464188418162721),(45,31332357613678741263237726394924723268940420522023),(46,117112150016204),(50,127556503576628),(54,9002970472558433034292),(56,628948500737306658145275928661),(58,9150409306713055330424),(60,106115691372716),(66,495229214649041821922741043334),(69,106114214781085),(70,76473265998777562860855348),(71,968380035038912564),(72,127007083143303),(73,140202632208556),(74,73753072152125359902728340),(81,954848893111279751),(82,309521886043736398337828888605),(83,968386632779800729),(85,9150287705672744869909),(86,16913473660),(87,103366958029716727928602697),(88,5030572420165263695288617780281360),(89,999917328870596761),(90,9408879931164470018088),(92,6752197464742670532636),(93,1121500773101920308),(97,76471310283577087125323800),(98,1044953324943122615),(99,128108607766600),(107,14362288214),(111,9408812373322642235545),(112,16711688264),(113,864774699862695960),(116,86321663205428),(117,1144019868669911064),(118,117107988783156),(119,923324795566891141),(120,86321931657268),(124,117108257234996),(125,86321663090740),(126,69824827531329),(127,16980295766),(128,117107988668468),(129,5756068780064155664437),(130,116556286296088),(131,118211393167520),(132,981897982156128310),(133,7822122130718134927413),(134,1071984270166769830),(137,9372085518361167134846),(141,8781695141205171814550),(142,103366375317556),(143,711652309847171095),(144,134154714063001),(145,9150301217023463555192),(148,9298122889581065871412),(150,968387183005393049),(152,16712015912),(155,140204712845519),(158,9371914350785645805694),(162,12953567392),(163,1491011),(164,1044926384022028328),(166,19608465954859358163311341174744358932),(170,139102650900633),(172,7859002109165579575348),(174,127557309030589),(175,262470492295739760873408970758),(178,15503909071),(183,105565330513945),(184,15503909065),(185,6937198167393267421107041015103510),(187,6936691930377273630772),(189,1126020317460029597),(193,65289927048272686871511094),(194,995397782834741403),(199,73752444958323253210849413),(201,16711753881),(202,837758051981418645),(203,138548733771828),(204,981897982155620454),(209,138004548583588),(211,76473708648581586209734776),(213,1035927981531652233),(214,106115624075304),(216,76775866442592142153121844),(218,981897982156210240),(219,103914654621847),(220,968374536339898420),(222,48060594305461619596001413),(226,8486452634044358377606),(228,9408830389920913170585),(229,4503162921708420250694875018789000),(230,932349587141869713),(233,9335034403677772824780),(242,138546787024920),(243,106115557081140),(244,67102135271649454511538321),(246,1117002664724062233),(247,792721505079378056),(248,1139538263839187145),(250,1148545463832207567),(251,106115153993800),(254,1148524019664003225),(258,120960775823505),(262,1117014217448464504),(263,100615515471896),(264,118210990121095),(267,127558516842548),(268,95119098552372),(275,11611185204),(276,127550664253477),(277,774711505958502453),(278,9150589481488167305336),(279,14430150857),(280,103366374359080),(288,1139528367697231896),(289,15503564852),(291,136901479833652),(295,2040023),(296,139649050722388),(297,106115154313268),(298,1139529467276443796),(300,9076622340863510519943),(301,106114617499808),(303,963886880704634934),(304,1098968479300739124),(305,959367336615452819),(307,1116976278525108277),(308,13758963876),(309,8707732500884695056524),(312,76775349870719781284741294),(313,1148536116372578457),(316,1135012671898640540),(321,5608481308422950846488),(322,126456051982423),(323,12483674284),(324,140203236335809),(325,76170259604968678054133910),(326,117111746928773),(327,106114684649631),(329,12819341489),(331,8560271153680745021573),(337,954846692007116855),(339,8560262138235018543240),(342,71939794170722952454520884),(348,1139547059529613432),(349,131402243891334),(350,9371981930072179417141),(351,2072663),(355,140202162200723),(356,1044947826982265005),(357,12483698833),(361,343045504566653811078702183229220159791156),(367,120410953392288),(368,136349642825769),(370,2072825),(373,12282388532),(374,12550823988),(375,12013690932),(378,11073388584),(379,1062963875161890992),(381,9076834018295018913975),(384,1044931881580167208),(385,103365100077108),(386,1098981675118133300),(388,1098976176620339252),(389,9002857882567748780084),(390,140203706269886),(392,604172774658065048909860995124),(393,1121515616441270326),(394,8523377663884393971776),(397,1116998269227999352),(399,118760746303624),(400,104465886920854),(404,95118292983860),(412,117658012811350),(426,1148554259388268664),(427,140204713099471),(428,1144052860663316671),(430,1117010369560412188),(431,1148553159608033439),(433,139104932782233),(434,140200014766233),(436,1148553159809392795),(439,1144045712428351662),(442,14362550358),(444,1144052858180239481),(445,106115557187636),(446,106115624190109),(447,860288146155643045),(448,9002853371271070253108),(449,139100906020916),(450,16979968157),(451,106115557072948),(452,106115556941876),(455,959348643239198744),(457,103915459944500),(458,968386083561070739),(459,139100905775156),(460,1135026966690889852),(461,7084410015748688412725),(463,9298010295745312423989),(469,1144031967324381305),(472,106115624206489),(474,1116992771199508505),(475,134156258173092),(477,138552828133500),(484,2072795),(487,574473699691265040785945976992),(488,120411020460192),(492,1116992771199606837),(494,1121513419298078877),(497,100615582687284),(498,139102516387892),(499,1040449724912705683),(500,130855843791021),(501,9150296695277598728215),(502,108311694327940),(504,116008275722372),(505,124804368744580),(507,77078097902025242027155656),(508,136905708208168),(509,9150454360303662465054),(510,12953313332),(511,139104865665144),(512,1144031967324389497),(516,118761551667348),(517,2576153250166027705778326055624726),(518,140202162446508),(519,9002984003701568602245),(520,954875284611965060),(521,6715317473097865142326),(522,9076843046387410395302),(525,963870381587210265),(526,140202162692246),(527,77076142299432357350228102),(530,8523368657784785150085),(531,9408970011955795984558),(532,139654889734265),(534,8191327264457945718919),(537,963883583378350214),(538,1035941177416278150),(539,104465886683271),(540,1035945575865442438),(543,1117015316825890936),(544,136903425425432),(546,119861063303365),(547,16980189377),(548,1144001175159840798),(549,819741999438700567),(551,118211393167510),(552,62870046294216368882516103),(555,1139528367697264668),(559,1148539965200146604),(562,112709740839044),(563,7822090597270244720668),(565,113809252466820),(568,120406322233476),(569,138555176247361),(570,1121499673590276148),(571,97866468073524),(572,16980189360),(575,9002970478055991173172),(576,127557107581092),(583,140203236384958),(585,702645114753835061),(587,130857722978449),(588,136347294294101),(593,7674624745370176069774),(596,1148524020133584948),(597,106115489988761),(598,1035927981732978822),(599,824242854582845526),(608,127557644099636),(611,139103792021668),(617,1144045712428294318),(619,9150337241971252297848),(621,12544200349672429617172),(622,1148524018590162996),(623,347128892969724892073561635916995078815796),(624,1139547059999326328),(627,990910679573102740),(631,1040435979809374260),(633,8191327264456335212694),(634,68626567915889585532600269657413828630),(635,12953510045),(638,9113736524087724113972),(639,76170517962984446752317593),(640,140202430963895),(642,1076479072627450006),(645,1121499673590530100),(646,1148536116573946006),(649,127008023060676),(651,900803496478711895),(654,1117009261793714201),(657,1098981675117879348),(663,1148545462221480112),(675,314468205850222213968555532350),(676,116556286443604),(677,76775497453693314849685697),(678,16980582613),(679,117108525670452),(680,139103120851149),(681,1121500773102043188),(682,77078097834465200302645448),(684,7969961814378463568007),(685,990911779219087566),(686,1107989974219931700),(690,119688268305299409180672066),(691,9408884439714182652111),(692,105015642783903),(693,56825417196149820548546612),(699,131407143190700),(706,9150485859658302169097),(710,1144019320927789214),(712,17114652891),(714,1135043454063018049),(717,2007092),(724,140203706245335),(725,16712114228),(727,140201625632927),(729,16980549684),(734,8560226109437932413064),(736,8120885333),(744,689132665597231156),(746,16443416628),(747,16980590812),(749,127556839145645),(750,5756068781163868618805),(753,103915527053364),(754,129757942939812),(757,1130533811484336284),(759,100065759666229),(761,103363288014900),(764,120410013704345),(765,574470072212762347209038479384),(766,631419546219547743431612039302),(767,108205022599515166208704582),(768,623995531359238160629116338228),(770,139100905914420),(772,77078282337941882249027756),(775,1107986125392363572),(781,9076667379610442629286),(783,1117010369560707136),(784,999919528296292505),(786,1148536666665402503),(789,972869339471618183),(790,972895730770641055),(791,788217905452007564),(795,124523196739434889154707464),(798,1108007568553976006),(799,74357129233564151250870431),(801,124807187562548),(802,124805576818740),(803,17114652807),(804,1135011021691519029),(806,120960776331471),(808,1035941177416278183),(809,954875284611965065),(818,136903694672041),(821,959364588843016244),(822,103367843441905418388299807),(830,100616925061172),(833,1135026413377650809),(834,97867072053300),(838,986407079945437343),(839,105565331071001),(840,1135026966892232828),(846,140200551833772),(848,7748766872050519959116362566647870),(850,711647910324084761),(852,972894631259168916),(855,100616321007668),(861,135800693096500),(869,783716505653289012),(871,1148536666665377952),(875,122060287877280),(880,2353014556271264705351282738774036),(881,959376132037197876),(887,120960709157065),(888,73753035303672658330419349),(891,999917878962077875),(894,1139528367697477686),(895,609136625549164755797656281223),(896,1148544912935469256),(907,138546787311701),(911,1098981673708707892),(912,9187496469986557329461),(913,16712007896),(918,117109934825524),(919,120410818682932),(923,74357940935341591244529842),(924,106114684592287),(929,77078097834465200235413657),(932,1035942826683719814),(933,7896030709700805820502),(934,3383639),(935,972894631259349152),(936,1121476580557750326),(938,117111142981785),(939,9298127371192272715900),(940,12544348967910376710169),(944,1116998821265473564),(947,103367843513964111937658905),(948,8322211925),(954,995412629463236672),(964,103366958002694580072947734),(973,130855844028592),(975,3547421),(978,136347764326487),(982,2535556242401824443232662807896093),(984,9076770979995400183955),(987,12953534641),(988,3416373),(990,3547445),(993,139102651064516),(994,118761551667360),(995,69521425955104535510311072),(996,287233222348656069942127542292),(1000,3481929),(1002,140203236335792),(1007,954843394345042004),(1012,864771401797632064),(1015,1134987379439861884),(1019,16980590780),(1022,1121531561642000436),(1028,963850593599782998),(1029,3383655),(1031,3481959),(1033,819735405523927094),(1039,684627416702812184),(1041,657604719426961424),(1042,1144050657679876216),(1049,1117012568181407864),(1054,129757942980784),(1068,120960776265888),(1074,9150409303414520447096),(1103,711649014467035166),(1113,136905573720233),(1119,589329584920792349826102902918),(1124,954875284611965093),(1125,16711852215),(1130,15973810381),(1132,122059280875673),(1133,140202162593952),(1143,140202699489415),(1149,140204511256735),(1177,1148518522240204950),(1180,4990042282019735149658621567631494),(1191,7084207323526202368121),(1228,140200686117036),(1231,3416445),(1233,1071984270166614182),(1235,140203706269907),(1242,9408839395470833500310),(1245,139654889152577),(1248,1144052856032010294),(1258,119305065267224),(1270,140202498261199),(1271,7969682573058013397022),(1272,106114684666013),(1275,3416405),(1278,139103792021700),(1280,968378385771675798),(1283,16712007833),(1287,1121514518809403542),(1301,139103791849648),(1302,7969961814378463568020),(1305,16980345020),(1310,1144050653183541313),(1325,105015844151461),(1326,1116972980930379896),(1327,16980222140),(1335,869298094457749649),(1337,139104194724048),(1343,9371806280889343991966),(1345,9003002018649834406021),(1347,139104060407987),(1365,869299739899117598),(1375,9150553435095270719608),(1376,3514711),(1377,1785067471473744778998824801976342),(1386,130857454665901),(1387,16712007863),(1388,19275672138467955724088101795205906440),(1389,3547417),(1405,136352328237097),(1414,1148545463832150192),(1420,140203236507838),(1427,1108007568553975958),(1438,130857454641328),(1439,108312969494662),(1440,1107994922022486151),(1441,2040009),(1442,140202632265903),(1443,16980082875),(1450,2039991),(1454,614085362838499057492575682680),(1455,102763306745121808962527257),(1459,13490135173),(1460,1148553159809441964),(1461,84630304899092368748363784),(1465,2040024),(1468,2039961),(1470,990910679573217428),(1472,1148555360443285663),(1476,1044953874296242312),(1478,16712122581),(1480,16712122537),(1481,1144019871287582878),(1496,9076766473646993842326),(1503,118761685901472),(1504,986407080079655069),(1508,972865490711134341),(1512,1148555360443285679),(1514,7674633752569565028492),(1516,2040039),(1518,1004422026868801712),(1520,1148554810553467081),(1525,140204176105679),(1526,1148524020133937318),(1529,1144052854018744344),(1541,9187451443338951557268),(1546,855784546259615879),(1548,2040021),(1554,4990042280206309504225034221305990),(1561,135805256892580),(1567,9076770979996407218326),(1569,103366958029716727928528918),(1570,74357424264358147099312296),(1572,140204511650014),(1581,17114833116),(1583,17114456254),(1596,136905708437720),(1598,9076770979996205965462),(1603,2089209),(1609,9076798002144061571207),(1610,136905574121687),(1622,1148538865755807952),(1627,1148538865957093530),(1629,990910679573217476),(1631,999917878492274841),(1634,1107986124788383891),(1644,1040435979809603750),(1654,981897982155882520),(1658,1148536115768516761),(1669,136354877857879),(1688,9150292209824074612856),(1697,1121530463204130870),(1703,1144000075379777564),(1710,549710667369995835210221011076),(1718,17114652838),(1720,972865490711109768),(1721,71335183601388607151308932),(1723,959372833770766469),(1724,7969952794534355206277),(1727,954875284611965077),(1730,168),(1731,7969952794534355320979),(1749,17114652870),(1760,140204511649982),(1762,1148555358832697527),(1789,864774699459543093),(1802,134155586609321),(1803,140201222865071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2604342 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c42e082471065 0xdd405c846508d6 0x494097813307c6 0x22b40ed80b080d3) (w 0x170405c4073839e 0x76c01e4077895e 0x1dc0308159005a 0x4940ad824700e6)) (q (w 0x62c02c8133025e 0x58a01ec057001e 0x73c01e818b00d2 0x6c2007c00f01e2) (w 0x207a01ec5ab0e0e 0x24075405788ee 0x1660ec800f0796 0x164004876f1161))) (q (q (w 0x2cfc09d8c1480b3 0x98c27686bb077a 0xbac2be854f0cd6 0x1002030c6b90d56) (w 0x2402c80610ede 0x19f42b440618e26 0x4ec12c845080d3 0xe4c040856b0fbe)) (q (w 0x66a039c2eb0652 0x1de03e85f3037a 0x4d423384770fbd 0x1cc2b4855d0276) (w 0x1142039c18b05d6 0x2040bb88090066 0xc9c30785690bc6 0x170401c874b0aba)))) (q (q (q (w 0xb426182eb00e6 0x18402c8715039e 0x2400780eb03c6 0xf944dd402d8796) (w 0x1572016c009005a 0x184016813f00d2 0x1a42a9402d80b2 0x26c03e862e8073)) (q (w 0x1d45a1808480b3 0x4ec11982a900b2 0x1a1403a40598136 0xef402c83230e0e) (w 0x3ec03b405985d6 0x74c1ac8c4480c3 0x16ac38388b30d92 0x119423583f317b2))) (q (q (w 0x18403a847107e2 0x4fc175866b0bc6 0x16602c81350276 0x1862f1811d1b09) (w 0x1ce45681d910e5 0xc405d8a5b03dd 0x18444f8281006e 0x16ac23a850b0e3e)) (q (w 0x2402c807303b2 0x1d6007802d039e 0xe5c05680090891 0x16403981d900ea) (w 0x3c01681cf0012 0x62c061847280eb 0x130c15580be80ef 0xdc01880bb00c2))))) (q (q (q (q (w 0x1d443b807300ee 0x24007802d00b2 0xa0c02b4037839e 0x76c42b813b026a) (w 0x62c00782eb106e 0x1a144114057806e 0x78c352813b026a 0xde175803700ae)) (q (w 0x78c3528039109d 0x215a01cc037005a 0x20dc2a981db00d2 0xb4007803910e6) (w 0x3c1074039806e 0x20c2284057805a 0x15a40f48437087e 0x16626180970946))) (q (q (w 0x5ec5ea80831065 0x12c35a86b90492 0x15742778321039a 0x2972025c0590986) (w 0x15a42f1832902ee 0x22b402c804b077a 0xe402b81d916aa 0xb60e7802d006e)) (q (w 0xde44881df10e5 0xb400481df1a9d 0x3c00483cb01d6 0xf45c680a28073) (w 0x2401c80370e0e 0x3c01680270276 0x14ac33281c4807b 0x12e5ec813f141e)))) (q (q (q (w 0xc9c30788b30491 0x2f6438385ab05d6 0x1662d588b280af 0xe3c2a6860105a5) (w 0x1c1c2d58bd905d6 0x1fc00a81ca80c3 0xc440e181bf0382 0x90416982790ad2)) (q (w 0x207c291805900c2 0x20dc0258057026a 0xf2c175885503c2 0x2f6401e8027039e) (w 0xe401b87070b56 0x922025c00f005a 0x15e17583270c1e 0x166239854d08ad))) (q (q (w 0x4fc295866500ad 0x12c0ef889500b2 0xe401b8bd90e0e 0x240168027007a) (w 0x57c0a64009801e 0x2bc555858b0b1e 0x1d3408b8111022a 0x2d7c2b687e50f92)) (q (w 0x131420b891110fe 0x3e06e87170da2 0xd1c013c08b00a5 0xb9c024402d9136) (w 0x19a417c82d90d2a 0x151c350873d0aca 0x30cc6a182130b26 0x1f4440788350db2)))))) (q (q (q (q (q (w 0xfd431c8b910f7a 0x14c3fc87f51582 0xd1c3c487c90dc2 0x51c007802d022a) (w 0x105c14283a11222 0x1b442628bd9121e 0x1a52007c0dd0e2e 0x75c33488410986)) (q (w 0x2b6c41a81510eb6 0x1b843fc8ac1087a 0x226c02a85930ece 0x1adc70a8729051e) (w 0x1b645c882d91a86 0x3c309861900a6 0xa1438b86d101ba 0x217c48686fd1216))) (q (q (w 0x14ac1898537121e 0xe842878bd90a8a 0x97c29c85ee801f 0x1632007c00f122a) (w 0x14e410381c90d1a 0x18d44fe402d8ae2 0x4c0028812806f 0x1c8201ec7ef0073)) (q (w 0x19040294037806e 0xe41a287e88093 0xdc41940398fde 0x11c41f683f30072) (w 0xde23584650fde 0x1da201cc5d508fd 0x1c341af404b8eb2 0x15e29a874e80ab)))) (q (q (q (w 0x37a02cc70b0aa9 0xecc5e840618a5a 0x1ce175861a80d3 0x1da203ac70b0e85) (w 0x1b5420540778f5a 0x1f638583f680f7 0x14a03fc7450119 0xb440294081859a)) (q (w 0x21610d80528107 0x14a043c21900a5 0xb64029408b8582 0x25e31a8052811b) (w 0x14a04cc62300a5 0xb14029409b85b6 0x1ae0358052813b 0x14a031c06300a5))) (q (q (w 0x994029405f80be 0x2861198052813f 0x14a054c23500a5 0x8f402940b1846e) (w 0x2e611d8052816f 0x14a05dc21d00a5 0x19c02940bf8446 0x30e12e805280cf)) (q (w 0x14a064c23900a5 0x9b402940cb84de 0x14e13a8052819b 0x8aa068c24d0489) (w 0x175426f40db849a 0xf41a787e881bf 0x17843188a5d012e 0x16cc1f983ed0cae))))) (q (q (q (q (w 0x204a01bc0370fde 0xcf440f87e9011e 0x25c1a48353069e 0x179a01ec63114ba) (w 0x2972047c59b05ea 0x23402940e58ee2 0xd4c1a5808e81d7 0x207c01e83ed07e6)) (q (w 0x3ee1278a5c81eb 0x23c199852d0305 0x3d401e83ed07e6 0x443f4403d81f6) (w 0x3d401e8349069e 0x444a7403d81f6 0x25c37285e681eb 0x4461d782fa81f7))) (q (q (w 0xf7c08bc35b073d 0x2343aa820707c2 0x3ec05d87710fd2 0xdc39d83f307da) (w 0x3d601b80f50692 0x2022047c097011d 0x3ee3ef85c1007a 0x4c450340f581ea)) (q (w 0x3d42a28a5c823b 0x3d43918a5c826b 0x3d452e8631026a 0x216402e8cba81eb) (w 0xfb42be82030f8a 0x1c6c19d8130826b 0x302c46586b91026 0x3d440f83ed0db6)))) (q (q (q (w 0x4fe1a58a5c8277 0x207c09a81030276 0x1ae463c413581ea 0x297436d8c0b0277) (w 0xfb401b81030ee2 0x51e09a87e901ea 0x51c36d813b07b9 0x4d43f480e507da)) (q (w 0x14dc09f4037806e 0xde07a881f006e 0x3d440f83310ea1 0x3ee01b80fa81cb) (w 0x39607d80e514b9 0x3d440f833b0ea1 0x3941f983ed011e 0xeb40a240fb94ba))) (q (q (w 0xd4c047413583f2 0x207c1f683f301ca 0xc2a07dc0fb01ea 0x154214413b8baa) (w 0x1844068809880ab 0x312433786bd0c0e 0x20c04e828681a3 0x1ac024845a827f)) (q (w 0x27c66280fa828b 0x8b204fc063008a 0x25c34b41478b3a 0x53625d8659011a) (w 0xbe060802f0179 0x124414d801b01b5 0x310c484401b8bd2 0x6a060c90d121e))))))) (q (q (q (q (q (q (w 0x35da00dc4bb0cb2 0x4bc07d40db80c6 0x361a0a7cd7102d6 0xafc43a4157824a) (w 0x53c02280fa82b3 0x15c42bc8cec82b7 0x5866128c3e82bf 0x27ba0b5ca830bb9)) (q (w 0x35e40a7416d808a 0x5862648160829f 0x1c8a0bac019031d 0x12b40a441778262) (w 0x4c438e41798602 0x1de0ea807682f7 0xc84193837f00a5 0xc84050828682fb))) (q (q (w 0x5fe499869d05e2 0x1aba0c1c0830601 0x264029418785ea 0x5f40a441898172) (w 0x62e064805f02fb 0x63619182930195 0x107a0c7c49505ed 0x66e1d782eb0952)) (q (w 0xe1c0f380a100e5 0x676043899880e7 0x17c02480c901d5 0xa1c043830081d7) (w 0x32a054c0a90066 0xf6c1258999010e 0x67e04681e70222 0x6761ed819d0605)))) (q (q (q (w 0x68629387571369 0x10520d4c6bd098d 0xf20d8c0990162 0x15cc003800b001a) (w 0x4dc62d803d8afe 0x232209bc2bf01ae 0x4fc2f084c71456 0x28cc2eb83610d7a)) (q (w 0x6ce04b86df0cae 0x4fc5a383450705 0x6cc01e84b30d2e 0x25c32b82bf01ae) (w 0x51409e820a837b 0x134c1c2844f052e 0x29cc04d809d06de 0x5c423c81130792))) (q (q (w 0x25c0de8529097e 0x1dbc1e582bf01ae 0x6ca04dc041026e 0x12ec0da41138082) (w 0x29cc1a48096826f 0xafc06b803d0966 0xccc48181330a0a 0xafc06b803d0a5a)) (q (w 0x190c263413d8136 0x1fe04b82f500fe 0xf425981718082 0xafc06b8113027a) (w 0x5c61a58170827b 0x12cc04d813d10c2 0xafc06b8113007a 0x4c0b8885e827b))))) (q (q (q (q (w 0x12cc09e800502aa 0xafc06b8113007a 0x6d431981f08227 0x35c37783c90136) (w 0x44c2238113057e 0x49c5b387e8827b 0x113c2ce8529085a 0x124062868e824f)) (q (w 0xf4093886106a6 0x26c15f80d70226 0x26e0898447027a 0x1f0c2bd864d0889) (w 0x26c062c5210792 0x1a4204dc2bf01ae 0x14b403a8cad13da 0x196c04186968227))) (q (q (w 0xd4443a4127812e 0x10a43b88113027b 0x27b409b41138136 0x4de2968075195a) (w 0x10434781270125 0x167c0b8c09b0852 0x6ce430809b0852 0x1943628d7f0611)) (q (w 0xa1c2cd8227042e 0x32dc33b868706d2 0x12ec0da84cf0b52 0x21841a581b30966) (w 0x1c2c2cf8113026e 0x65a089c09b0852 0x4de04d8771068a 0x65e04d8771027a)))) (q (q (q (w 0x33d4099865109e5 0x14b42cf83331206 0x13fa0d9c09b0852 0xbd42f241bd8966) (w 0x70602081bf812e 0x1c2c2cf86251271 0x121c24681c08387 0x1d40de81b50366)) (q (w 0x44c214859f0a5a 0x192089c1970136 0x25c35784bb1afe 0x1a3c049808702e2) (w 0x26c214859f0082 0x65c08988610696 0x2d9c10880fa80cb 0x10a40328113858e))) (q (q (w 0x1dc409e41978136 0x5c209ec1970136 0x26c214859f097e 0x1940cb813d10c2) (w 0xeec3b8861e80cb 0x19604d871500ca 0x13240d08153081d 0x2542f5813a827b)) (q (w 0xd2c34a818f0dc6 0x4f410588750596 0x6ec24a807d0c4a 0x15f4367841d18be) (w 0x1d7c39a86c113da 0x13240e1863d093a 0x1c2c032822f0a42 0x25604d84290b3e)))))) (q (q (q (q (q (w 0xb1c0a9840f01f5 0x1b3c20e84c90c4a 0x17ac06f413b8a42 0xd2c34a818f0dc6) (w 0x4ec10588610596 0x15f439a80950ee2 0x317c4f6875f0376 0x1f43678495093a)) (q (w 0x107431e86250386 0x1c2c2648521045e 0x19404d84290b3e 0x9f4049890280fb) (w 0x171c27481950666 0x6d4399805d0ac2 0x10a44f685c50976 0x6d439786e50136))) (q (q (w 0x171c2e281f30976 0x26c29c842913da 0x24c1a4812680bb 0xc0a04ac3331206) (w 0x10404b82f502ba 0x26c214809501f2 0x1dd42598c5f00ca 0x26c032842900ba)) (q (w 0x6c093405d826e 0x124407c86c30112 0x1114204865909ca 0x12ec14682050dca) (w 0x6d429c87c503fe 0x1742d185990eea 0x19404d8429026e 0x68c2d784448037)))) (q (q (q (w 0x10a402a83c111f6 0xd440ac40558136 0x1f406b801b0ee2 0x17400d8dfa80bb) (w 0x14427a86368113 0x130c0da88430e66 0x5c425384b30976 0x89c02a889d022a)) (q (w 0x185420b80650112 0x1a3c049865b0e1a 0x145c48f892510c2 0x17403e80d70036) (w 0x6fa02ac09b0852 0xd2c02084450cb2 0x1542d18599036a 0x10a400d805d10c2))) (q (q (w 0x19400f80650136 0x59446a83988037 0xac421340558c3a 0x35b402a8433092a) (w 0x164430e86471b56 0x10a4337830d1892 0x1563b8801b0136 0x1762cf85a30e01)) (q (w 0x26c214801b00aa 0x167c00f83ba80ab 0x1f5456a86090ebe 0x1dc402a84bf0c4e) (w 0x10a400d87090cde 0x187446a40558136 0x6c02080b480cb 0x1f602a809b0852))))) (q (q (q (q (w 0x19bc5868ad50c11 0x6c02e807c8113 0x187a02ec09b0852 0x1d7c2cf85a3062a) (w 0x17425f86270112 0x1644337870900aa 0x26c38a84290036 0x15600a806e8037)) (q (w 0x70a02ec20909b9 0x148431e830d093a 0x39203ec59f0992 0x256003800d0016) (w 0x17bc03ac27300ea 0x2d600d814d0036 0x1d206fc33304bd 0x2d406f406180c2))) (q (q (w 0x79c1ed40758082 0x17cc03740b5968a 0xc0c051824b019a 0x21c1c3805d13e2) (w 0x23400889990766 0x23405a80750036 0x1042cf801b00ea 0x97c2e082a280bb)) (q (w 0x1d4008805d01ae 0xf541f4405d8036 0x1f1c4cc87490cea 0x18f403e86250386) (w 0x167c38584c90a42 0x25203ac05d0036 0xd6c1cf802d009a 0x7f425583b10f8a)))) (q (q (q (w 0x23429c8011040e 0x6c02e85ef009b 0x2dac273407d8136 0x1a4c3fc848915b6) (w 0x16ec2dc80c10212 0x2d142c485990b6a 0x112c0f380510cee 0x317c42f89091082)) (q (w 0x14610481f9039e 0x139435c86bf00d1 0x16e467686930912 0x19dc5a285990b76) (w 0x317c2ea815f03ce 0xf6c1ef8051067e 0x1740268517011a 0x26c03a807d01ae))) (q (q (w 0x2a4065404d8036 0x40407d809700a3 0xe1c043819d0072 0x1f402689990752) (w 0xe602e801b011a 0x1362b885990b91 0x3ea01cc0410071 0x1e006800b000e)) (q (w 0x2345868b3d0966 0x2e33785910132 0x2c64247859f0e01 0xec286400d8072) (w 0x269c38480d10c22 0x167c62486bd0cde 0x12ec330869280bb 0x10ac03ac00700d3)))))))) (q (q (q (q (q (q (q (w 0xecc16a80df00ba 0x164400d800d1332 0xc1202ec0390cde 0x1a4c624829d0d82) (w 0x12cc2d18beb00fb 0x1d41c382d50cde 0x174006899905aa 0xe433785910036)) (q (w 0x12245ee84e4801b 0x1edc2bc84bb0d26 0x1ab435f8735000e 0x164458c8dc1091e) (w 0x14e465f405d8cde 0x25425983e880eb 0x266416a866f0b22 0x6c01c800d00ba))) (q (q (w 0x2fac1c3807c812b 0x1c04a84b30b46 0x1744cc82d500d2 0xe42c8866f001a) (w 0x534003400d8036 0x3428083af18be 0x1e6a01cc3490036 0xdec0f387b70cee)) (q (w 0x40c354405d8336 0xe402e406985e6 0x140462f80070976 0x3600d800d075e) (w 0x26c29683ab0d05 0x17604d83788073 0x1c2c68621073d 0x2efc36b802b06b6)))) (q (q (q (w 0x26c10380390956 0x6c046800d00ba 0x1f604d8bf28057 0x1f204ac7c5000d) (w 0x15c400340a98696 0x1d43e285c70966 0x1a05ac539040e 0x7e4316868d177e)) (q (w 0x26c4e040c18a42 0x40e006833301a3 0x40c008833f00f9 0x40e006801b01a2) (w 0x2f2421a87b10215 0x4cc2ac8bbf145a 0x17438982070072 0x40c00d84f7001a))) (q (q (w 0x56a054c00d0152 0x14e4103815701b6 0x21d4085c0410213 0x26c05481030036) (w 0x2efc16f8094826f 0xd2c09b40958a42 0x6c0858876826f 0x4dc3b580a90206)) (q (w 0x8c2054c34b001a 0x42e389835300e6 0x1f404d81030252 0x3400d80a90022) (w 0x1f4085805c8253 0x6c05481030022 0x10dc066410b801a 0x3b41a980fb0142))))) (q (q (q (q (w 0xf4c1eb81e70202 0x175412883050612 0x1dac129810b09aa 0x44175807d0252) (w 0x3400d81030152 0x133c059802a8153 0x57425d80070b2e 0x26404684ab0762)) (q (w 0x3402e80a90036 0x174015cbbf0692 0x1f400d82070d06 0xe7a059c00d0136) (w 0x1c372802d0242 0xec41ad815d0966 0x26404684ab0212 0x26c34187c50152))) (q (q (w 0x1a016c01b040e 0xb204dc68d0b4a 0x3403e80b30082 0x2f040538006805b) (w 0xaa053c207177e 0x1f4103805d0072 0xec2015c01b001a 0x12ac08480cb14fe)) (q (w 0x1f1404d8099011a 0xd241038539016a 0x1dac01584d504a2 0x3400d807d005a) (w 0x64180400d8152 0x32015c5e50822 0x174c0d8400d8696 0xb604683e103ce)))) (q (q (q (w 0x22fc086803500a5 0x57435b86730162 0xf7c1f0802d03ce 0x1ba016c08d0132) (w 0xc040658019016e 0x2642e982f5011e 0x2a4046802d0412 0x10400d800d0022)) (q (w 0x150c1e78144801b 0x12fc46c82890092 0x35c2e0801b10d2 0x1d200cc00d11b6) (w 0x35c401b88ef097e 0x14d400d806b01b6 0x17ea016c00d00ae 0x12fc024808d009a))) (q (q (w 0x6c00c8057005a 0x66020800d0ea6 0x1342e585a3000d 0xb629a8057097e) (w 0x6c0fb833104bd 0x3446d80190876 0x1a00cc00d005a 0x41c1e885cd091a)) (q (w 0x18cc2a5402d8a52 0x173400384870a26 0x14a4083802d07a2 0x6c00684bf00ba) (w 0x66006801f0032 0x117c16a86330bb5 0x37c00d800d0b3e 0x6c006843b03ee)))))) (q (q (q (q (q (w 0x1f201ac00d003e 0x34400c82070662 0x6c006843b03ee 0x28c0cf4019806a) (w 0x27c41ed819d0eba 0x2c34a867703ce 0x3425f8049011a 0x10400d80190022)) (q (w 0x7dc19f80d0806b 0xd403e800d0876 0x7c00d80190022 0x18c072400d801a) (w 0x6e1798019808a 0x7e06481410371 0x144180806301f5 0x3c43658381013a))) (q (q (w 0xbd42cd8261012e 0xde2a88006806b 0x60a01cc65b1ae5 0xfc0bc404d810e) (w 0x22c1be403f8292 0xc7a028c20307be 0x1ac2a18207054e 0x4cc27940538092)) (q (w 0x4fc0c440578a5a 0x336409283b90032 0x26405c89a30236 0x12ec003405d8cde) (w 0x312435e80890ace 0x1a03ac5910b3e 0x1f633785a903ea 0x1bc414382ed0611)))) (q (q (q (w 0x90c17a859b0362 0x1f2043c0990ba6 0x2343378099167a 0x15e2cf805680fb) (w 0xda045c2ed0e6d 0x167c38583570792 0x1d8c3998006806f 0x23e2cf870b18be)) (q (w 0x19bc2c88065000d 0x26e07b80f480cb 0x2ec135801d0bc9 0x1b640bd401d8cb6) (w 0x28e1a18872813b 0x12ec0a340a9849e 0x28f2058c1a70b8e 0x7fc05889890b3e))) (q (q (w 0x14b40ff85c70a5a 0x93c2b180a90163 0x2d65c9839a8167 0x15441e4864d000d) (w 0x3460b584e8816f 0x19745438a0107b1 0x37e09983d881af 0x51c52f80b501ae)) (q (w 0x14b41e580b70b42 0x2cc2b180b78ea6 0x93c2ca824f0152 0x1c2c880588167) (w 0x32b44f684bf0976 0x2a4059898b0a5a 0x2452003c563049e 0x156a009c0050026))))) (q (q (q (q (w 0x357202cc5970b3a 0x2a0c27480d10926 0xe941ed40a98992 0x33c0c081b70286) (w 0x1ab45938c930ac2 0x12ec41980a90d56 0x30404a85c50c9a 0x15b44b384c90a42)) (q (w 0x4c4c485631122 0x2a6003892b011a 0x21cc05484f70769 0x2a621d80071256) (w 0x30fc00180691681 0x51a001c71302c2 0x1c49580a9029a 0x17342b6876080d3))) (q (q (w 0x8bc29484bf12ce 0x2a600989890ac6 0x2a44ad82e100d1 0x1a612780071256) (w 0x14b42b180590b8d 0x26242b68967040e 0x1c495806902aa 0x29e29680a680b3)) (q (w 0x24ac03480591122 0x1e0348b79000e 0x16638985a10c7d 0x1b9405f81750601) (w 0x1a5a034c521012e 0x16ec00186610132 0x2afc5ae828b028e 0x1324290809500d2)))) (q (q (q (w 0x245427b8013011a 0x125a001c92b04ce 0xa8401780bd0576 0xf7c1d68079053e) (w 0xbe261820914de 0xbe426d82290e7d 0x1a9c3dc89f7133e 0x1b4c0a88ad90f1e)) (q (w 0x196c14c802a80d3 0x1a4087828b003a 0x13dc046814d012e 0x1ca400189670a3a) (w 0xddc06c895b000e 0x7742c280131312 0x2244046802f109e 0x24ac133891509ee))) (q (q (w 0x534047400390e6 0x2454001898b075e 0x21ca001c92b04ce 0x2cfc5c44007876a) (w 0x12407d80670602 0x4e4164828a803b 0x1c075801d072a 0x12441e802d0406)) (q (w 0x2340018529097e 0xd0c170892b0026 0x39c00c400390e6 0xc04022824a800f) (w 0x163408b401d8196 0x2341ef812d0956 0x14b41038bbf02aa 0xc0308041005b))))))) (q (q (q (q (q (q (w 0x9445640619256 0xc296830f00b2 0x10403e802c80b3 0x2544b3805900c2) (w 0x256c001892b040e 0x1fda02cc32d005b 0x1afc3638325016a 0x13845df8c7d03e6)) (q (w 0xf2c01b898b016e 0x14b40998713005a 0xde0018059122a 0xc099841d1479) (w 0x15c0de865080c3 0x1db44c5859f19ea 0xb401b898900c2 0xc2968059122a))) (q (q (w 0x16627080b680af 0xdc4c4876d0059 0x262c30e8074805b 0x20ca016c057005a) (w 0x81c2fc8bbf057a 0xde01680030a62 0xc06f844f00b1 0xdc4958595005a)) (q (w 0xb400181131316 0x2442128a5c806f 0x14c425f803707ce 0x29c016c003005a) (w 0x2efc10640378006 0x14b401b892b0162 0xe001802d03fe 0xc042f282710ca5)))) (q (q (q (w 0x9ec041865b0176 0xe1278002805b 0xde06581ab0601 0x213c2c281dd02a1) (w 0x1663d2896e80af 0x2452030c00307fd 0x19e4958267026a 0x1b0433485ff17d9)) (q (w 0x16241d78dc5061a 0x1e240b9898b0d46 0x1e343a6880b0ece 0xbc44880d900ae) (w 0x105c133891509ee 0x22b408a89771a16 0x21cc001896f00ce 0x15e495808d12b6))) (q (q (w 0x5c03780310dfd 0x2e40c4802f0196 0x26419889150e22 0x24ac439808d00ae) (w 0x1314052401785c2 0x4c4c487290052 0x1954001896f005f 0x23400b8049107a)) (q (w 0x99c48a84f71122 0x16e422940319256 0x20cc150848916d2 0x14bc02781110872) (w 0xc44c5870d0a02 0x12404680eb107a 0x5c25f892b0006 0xc61708267122a))))) (q (q (q (q (w 0x25bc144802f1315 0x23441e86550006 0x5c21d8031018e 0x27c4448402f9256) (w 0x23434a8673005e 0xc421d80c7097e 0x5e17080171256 0x5c28a802903d9)) (q (w 0x5e439800312de 0x5a017c7331065 0x6c0be40178146 0x1c4404c80b9064e) (w 0xc6073809a8037 0x694091816d02ce 0x24ac06d8539040e 0x4843588b7c809f))) (q (q (w 0x15e29c857d01e6 0x7f402880811331 0x25c015406780e2 0x14c2c6804f029a) (w 0xd6c1cf82990542 0x23425580130762 0x72015c92b002e 0xa64015800b012e)) (q (w 0xd6c0098649073e 0x5c04684ab0762 0x19c4b3400b9256 0x14c0058057004e) (w 0x5c001896f1256 0x53a005c915065a 0x14e40f98047000e 0x9f40c28b7c800f)))) (q (q (q (w 0x4e3b6898b02fe 0x259c0d6802507f5 0xc3c00b82070212 0x25c0be401d8016) (w 0x324412870d004b 0x2c29c81690062 0x1d8a013c01d002e 0x33418c8c5f005e)) (q (w 0xd540498083010a 0xa343b6898b0e1a 0x1844c4802710ca 0x2c4ad801d1256) (w 0x7fc0094027802e 0x95406981671312 0x39c266812505e6 0x14e400380270032))) (q (q (w 0x7449580170016 0x7418d400792b6 0x25bc00389670ed2 0x92009c95b0006) (w 0x7fc0b18d310192 0xd9445680771122 0x25dc009898b0e1a 0x24ac00b800b0036)) (q (w 0x256c0038967003a 0x24a012c00312de 0x3bc18083550106 0x1dc4488097017e) (w 0x1db44c5805d12ee 0x940958865115a 0x7449580170016 0x256c00389670ed2)))))) (q (q (q (q (q (w 0xe200ec00312de 0xc9c04180c30902 0x262c386817f013e 0x18c09282f30026) (w 0x2c003801d0032 0x3f40144007802e 0x24ac001896f1316 0x4e003801700a6)) (q (w 0x5fc0c580830bf9 0xc00d80130e1a 0x12fc0a280490016 0x4e00b80070a86) (w 0xc644c58c5f0871 0x259c0a480fd0172 0x219409784050046 0x514029892b0026))) (q (q (w 0x12fc03580491712 0x25bc00580070a86 0x1e02080170006 0x21aa005cb7910ed) (w 0x1c1c1fc40138672 0x661728970802f 0x27c200dcb7910cd 0x1444cc83b30102)) (q (w 0x14dc5b98006803b 0xa3c13d80368047 0xc20d40258e72 0x242a013c00716aa) (w 0x5dc29b8b550662 0x1442094029800e 0x112c2c9800f00f6 0x4c45ec80251136)))) (q (q (q (w 0xcc400181770ed2 0x2d54013808d000e 0x1f24487400f800e 0x1da436a856d0662) (w 0x7443f402b81ba 0x112c01583311232 0x3c5aa8bd9004a 0x1c09880e1011a)) (q (w 0x2d54014816f004e 0x6a42eb400f800e 0x3e1a3800e803b 0x2b2013cb5510bd) (w 0x8c00340298a9a 0x2b0a011c00f020a 0x164c1d1866d00b6 0x1ca442b811f05c6))) (q (q (w 0x2d54005828f10be 0x1da426a8c87005a 0x4c421d8023098a 0x2f6443684170df6) (w 0x474430808d0026 0x2e00780070006 0x961878025023d 0x474013832d0015)) (q (w 0x2e0208007001e 0x1c00580e101c5 0x3c00980230ed2 0x27545f040038006) (w 0x2c433800310ee 0xe003800f0db2 0x2c00781930035 0x2dca001c0070006))))) (q (q (q (q (w 0x3400380030a1e 0x1e07f89708007 0x3122005c08d0d29 0x19425985a30112) (w 0x4e001808a801f 0x262429287050ff9 0x6e0628003001a 0xc17a80970039)) (q (w 0x6c0068058803b 0xc1c18b468037 0x6e014801a8047 0xe72013c37510d5) (w 0xc04b8035042e 0xae00688728053 0xa2016c00d1255 0xc24181864505da))) (q (q (w 0x3e40088afb05ea 0xc3c00d873b0b36 0x1b200dc02b0006 0x32a014c00305de) (w 0x234260830109ae 0x166c17a8029012e 0xcdc19d892b0006 0x10da00dc01b067e)) (q (w 0x32406581490526 0x2974018c097005f 0xbd411880290e5a 0x6c48a82eb0b36) (w 0x30640208003001a 0x3ec03181788037 0x1c7c2f980fa8053 0x1bc201cc0030712)))) (q (q (q (w 0x190c180803900be 0x166c1c4808d0606 0xc04b82f50036 0x663b480188073) (w 0x259a023c01b0881 0x11e00d8047001a 0x7401e84b300fd 0xc182401d8006)) (q (w 0x13e0018308807b 0xbaa028c0030b35 0xc17640538006 0x16600181e680af) (w 0x11da02dc0030c09 0xc342405d8006 0x18600183e280bf 0x82031c00309f9))) (q (q (w 0xc15640218006 0x19e00181e480cb 0x3a2034c0030485 0xc2e8406b8006) (w 0x1c600183fc80db 0x4203ac00305e9 0xc00440118006 0x1de00182608013)) (q (w 0x8c201ac0030069 0xc0c340798006 0x136001804c80f7 0x1ca00fc003003d) (w 0xc04340738006 0x12410880288007 0x12603a805100ee 0x1da4033801d004d))))))))) (q (q (q (q (q (w 0xd8c57d407d808e 0x19c0238769000e 0xaa003c07d0022 0x6c0038241049e) (w 0x1b0c5d8400780ce 0x12431580630de2 0xec01f801b0a5a 0x1dc01480450292)) (q (w 0x16f201dc07500a2 0xfac3e44049897e 0x124031895b1702 0x17042b6876d1316) (w 0xec013835d0c3e 0xd6c1b080d5023a 0x4fc02b803d009e 0xa40228301007e))) (q (q (w 0x144008803500ee 0x1d436885ed0036 0x32540154029812e 0x1c014809700a2) (w 0x2d0c0314035808e 0x21ac2e08873013a 0x1d404b8029006a 0x10400380470036)) (q (w 0x1a42bb8064800f 0x344bb40298036 0x3fc011824f0052 0x1db403387690cae) (w 0x1874007898b008e 0x345bc800712ee 0x440068b791256 0x21b45ec802a801f)))) (q (q (q (w 0x2622003c007001e 0x3e127801d001a 0xa1c32c80130331 0x59438781b1076e) (w 0x1444bb85d300d2 0x18c04e401180ea 0x4e04b80750036 0x49c09f8e17050d)) (q (w 0xcdc003401d897e 0xdc15a80ca8047 0x172005c08d0016 0x1bc2e186f7002a) (w 0x96c25f84c30e92 0xdc0a3800b0066 0x5342f680cb0602 0x344958011011a))) (q (q (w 0x1c0a58075012e 0x1c19d824f0046 0x4e5a180128023 0x5600d861f0676) (w 0x10c2b681d115b1 0x7b42628029915a 0xd7405584bf0932 0x259c03880250602)) (q (w 0x23401c800b12de 0x52c03a80970026 0x2e00d80050776 0x342f680150676) (w 0x5600380230022 0x964928bd90c3d 0xc041ae80ab0051 0x1d4046803900e2))))) (q (q (q (q (w 0x1314368814b0036 0x46419d896f0a2a 0x10ec31980e112de 0x152401280050776) (w 0xa002c00d0036 0x1d404b800b00c6 0x94002833b0036 0x44006801b002a)) (q (w 0xfe2001c0070046 0x2452002c7050a56 0x1e001824f001a 0x97c48a80410025) (w 0xe001801b000e 0x1e1dd80190571 0x6c434803100d9 0xc03d807900ea))) (q (q (w 0x1adc050818c8017 0x25a404b84c700b6 0x1e403a80530036 0x3400340118006) (w 0x1e00d8011001e 0x144030807701f5 0xac007c00300ea 0x14001801f0023)) (q (w 0x184c0178010802b 0x1e403a87150002 0x3a000c0270006 0x1e403a88730062) (w 0x5400080130006 0x2b5c4b340018016 0xc00d8097001a 0x7426180548017)))) (q (q (q (w 0x103413e8127009a 0x1404b876d1316 0x1c001807b003e 0x3e00680010296) (w 0x143c28a801712dd 0x1ac07d40118006 0xc03d805300be 0xd5439a8762802b)) (q (w 0x12fc134801d02ba 0x1c3404b807900ea 0x23ec45640178006 0x1f2405786bd035e) (w 0x64400b895b0de2 0x1f944c5879f0e9a 0x15b4025876d0fda 0x25c017801506ba))) (q (q (w 0x1444b78977098a 0xdb403a80210036 0x2403d80d500f2 0x4400386d10006) (w 0x4005800d001e 0x28406540018026 0xb2003c08d00b2 0x1e43898073000a)) (q (w 0x187a002c0010006 0x6c04b8013000e 0x4001807900ea 0x41000a) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h64 h81 h92 h112 h114 h120
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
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
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2604342 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3749,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u112 Z818 112),Z1751,Z2627⟩,⟨⟨Z287,Z3946,Z287,Z287⟩,(R u85 Z1066 85),(R u101 Z1932 101),Z2858⟩,⟨⟨Z505,Z4049,Z505,Z505⟩,Z1334,Z2205,(R u121 Z3026 121)⟩,⟨⟨(R Z665 u69 69),Z4158,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1532,(R u112 Z2370 112),Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u114 Z924 114),Z1797,(R u114 Z2676 114)⟩,⟨⟨Z344,Z3969,Z344,Z344⟩,(R u85 Z1111 85),(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨⟨Z533,Z4068,Z533,Z533⟩,(R Z1388 u92 92),(R u112 Z2250 112),(R Z3102 u92 92)⟩,⟨Z721,Z1553,(R u112 Z2415 112),Z3463⟩⟩,⟨⟨⟨Z139,Z3902,Z139,Z139⟩,Z980,Z1840,(R u120 Z2692 120)⟩,⟨⟨Z405,Z3997,Z405,Z405⟩,Z1213,(R u112 Z2055 112),(R u121 Z2941 121)⟩,⟨⟨Z558,Z4092,Z558,Z558⟩,(R u28 Z1405 28),(R u112 Z2266 112),Z3192⟩,⟨Z767,Z1598,(R u112 Z2476 112),Z3579⟩⟩,⟨⟨⟨Z178,Z3925,Z178,Z178⟩,Z1021,(R u37 (R Z1888 u5 5) 37),(R u120 Z2795 120)⟩,⟨⟨Z479,Z4029,Z479,Z479⟩,Z1235,Z2142,(R u121 Z2978 121)⟩,⟨⟨Z606,Z4114,Z606,Z606⟩,(R u85 Z1482 85),Z2325,(R Z3259 u128 128)⟩,⟨Z791,(R (R Z1658 u92 92) u128 128),(R u114 Z2588 114),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u112 Z823 112),(R u114 Z1755 114),Z2642⟩,⟨⟨(R Z294 u69 69),Z3951,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1076,(R u101 Z1937 101),(R u120 Z2892 120)⟩,⟨⟨Z509,Z4053,Z509,Z509⟩,(R Z1338 u92 92),Z2220,(R u121 Z3036 121)⟩,⟨⟨(R Z670 u69 69),Z4165,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1538,Z2382,Z3410⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u114 Z929 114),Z1801,(R u120 Z2680 120)⟩,⟨⟨Z360,Z3975,Z360,Z360⟩,(R u85 Z1156 85),Z2018,(R u57 Z2929 57)⟩,⟨⟨Z543,Z4074,Z543,Z543⟩,(R Z1392 u92 92),(R u112 Z2254 112),(R u57 Z3106 57)⟩,⟨Z731,Z1583,Z2420,Z3508⟩⟩,⟨⟨⟨Z150,Z3906,Z150,Z150⟩,(R Z985 u81 81),Z1844,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z434 65),Z4013,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1217 120),(R u121 Z2093 121),(R u121 Z2945 121)⟩,⟨⟨Z564,Z4099,Z564,Z564⟩,(R u28 Z1409 28),Z2273,(R Z3206 u128 128)⟩,⟨Z773,Z1605,(R (R u112 Z2485 112) u128 128),Z3632⟩⟩,⟨⟨⟨Z184,Z3929,Z184,Z184⟩,Z1031,(R u101 Z1892 101),Z2806⟩,⟨⟨Z491,Z4034,Z491,Z491⟩,(R u57 Z1251 57),Z2166,(R u121 Z2982 121)⟩,⟨⟨(R Z615 u92 92),Z4122,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u85 Z1493 85),Z2346,Z3263⟩,⟨Z805,(R u37 (R u1 Z1677 1) 37),(R u114 Z2592 114),Z3710⟩⟩⟩,⟨⟨⟨⟨Z35,Z3791,Z35,Z35⟩,(R u21 (R u1 Z849 1) 21),Z1760,Z2646⟩,⟨⟨Z300,Z3958,Z300,Z300⟩,(R u85 Z1103 85),Z1957,(R u120 Z2908 120)⟩,⟨⟨Z516,Z4059,Z516,Z516⟩,(R u28 Z1346 28),Z2225,(R u121 Z3040 121)⟩,⟨Z694,Z1542,Z2400,Z3434⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,Z956,Z1812,(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨Z395,Z3980,Z395,Z395⟩,(R u85 Z1166 85),(R u120 Z2043 120),(R u121 Z2933 121)⟩,⟨⟨Z547,Z4079,Z547,Z547⟩,(R u28 Z1397 28),Z2258,(R u121 Z3138 121)⟩,⟨Z746,Z1587,Z2434,Z3514⟩⟩,⟨⟨⟨Z159,Z3916,Z159,Z159⟩,(R u28 Z1000 28),Z1857,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z447 65),Z4019,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1221 120),(R u121 Z2106 121),(R u57 Z2952 57)⟩,⟨⟨Z587,Z4103,Z587,Z587⟩,(R u28 Z1413 28),(R u37 Z2291 37),(R Z3210 u128 128)⟩,⟨Z778,Z1634,(R Z2511 u50 50),Z3656⟩⟩,⟨⟨⟨Z190,Z3935,Z190,Z190⟩,Z1038,(R u101 Z1898 101),(R u120 Z2838 120)⟩,⟨⟨Z497,Z4038,Z497,Z497⟩,(R u121 Z1274 121),Z2170,(R u57 Z3002 57)⟩,⟨⟨Z621,Z4131,Z621,Z621⟩,Z1512,(R u112 Z2356 112),(R u64 Z3277 64)⟩,⟨Z809,(R u101 (R u65 Z1703 65) 101),Z2598,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,Z920,Z1774,Z2657⟩,⟨⟨Z333,Z3964,Z333,Z333⟩,(R u85 Z1107 85),(R u101 Z1987 101),(R u57 Z2916 57)⟩,⟨⟨Z522,Z4064,Z522,Z522⟩,Z1384,Z2232,Z3086⟩,⟨Z710,Z1546,(R u112 Z2411 112),Z3441⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3896,(R u65 Z126 65),(R u65 Z126 65)⟩,Z970,Z1817,(R u114 Z2688 114)⟩,⟨⟨Z401,Z3987,Z401,Z401⟩,(R u85 Z1170 85),(R u120 Z2049 120),(R u121 Z2937 121)⟩,⟨⟨Z554,Z4083,Z554,Z554⟩,(R u28 Z1401 28),(R u112 Z2262 112),Z3155⟩,⟨Z754,Z1592,(R u112 Z2468 112),Z3564⟩⟩,⟨⟨⟨Z173,Z3920,Z173,Z173⟩,Z1012,Z1868,(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z471,Z4023,Z471,Z471⟩,(R u120 Z1226 120),Z2138,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z596,Z4109,Z596,Z596⟩,Z1470,(R u101 Z2310 101),(R u64 Z3221 64)⟩,⟨Z783,(R Z1653 u92 92),(R u114 Z2579 114),Z3665⟩⟩,⟨⟨⟨Z261,Z3940,Z261,Z261⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),(R u120 Z2842 120)⟩,⟨⟨Z501,Z4044,Z501,Z501⟩,Z1313,Z2194,(R u57 Z3012 57)⟩,⟨⟨Z647,Z4152,Z647,Z647⟩,Z1520,(R u112 Z2366 112),Z3321⟩,⟨(R u112 Z813 112),Z1727,Z2616,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u112 Z819 112),(R u114 Z1752 114),Z2630⟩,⟨⟨Z288,Z3948,Z288,Z288⟩,(R u85 Z1068 85),(R u101 Z1933 101),(R u120 Z2888 120)⟩,⟨⟨Z506,Z4050,Z506,Z506⟩,(R Z1335 u92 92),Z2217,(R u121 Z3027 121)⟩,⟨⟨(R Z666 u69 69),Z4159,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1533,(R u112 Z2371 112),Z3341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z925 114),Z1798,(R u114 Z2677 114)⟩,⟨⟨Z346,Z3970,Z346,Z346⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R u57 Z2926 57)⟩,⟨⟨Z539,Z4069,Z539,Z539⟩,(R Z1389 u92 92),Z2251,(R (R Z3103 u92 92) u128 128)⟩,⟨Z723,Z1572,(R u112 Z2416 112),Z3467⟩⟩,⟨⟨⟨Z141,Z3903,Z141,Z141⟩,Z982,Z1841,Z2693⟩,⟨⟨(R u1 Z408 1),Z4003,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,(R u120 (R u112 Z2057 112) 120),(R u121 Z2942 121)⟩,⟨⟨Z559,Z4094,Z559,Z559⟩,(R u28 Z1406 28),(R u112 Z2267 112),Z3193⟩,⟨Z769,Z1599,(R u112 Z2479 112),Z3593⟩⟩,⟨⟨⟨Z181,Z3926,Z181,Z181⟩,Z1022,(R u101 Z1889 101),(R u114 Z2796 114)⟩,⟨⟨Z486,Z4031,Z486,Z486⟩,(R u57 Z1239 57),Z2143,(R u121 Z2979 121)⟩,⟨⟨(R Z612 u92 92),Z4117,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u85 Z1484 85),Z2329,(R Z3260 u128 128)⟩,⟨Z794,Z1659,(R u114 Z2589 114),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,Z824,Z1756,Z2643⟩,⟨⟨(R Z296 u69 69),Z3954,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1079 21),(R u101 Z1938 101),(R u120 Z2897 120)⟩,⟨⟨Z510,Z4054,Z510,Z510⟩,Z1339,Z2221,(R u121 Z3037 121)⟩,⟨⟨Z671,Z4166,Z671,Z671⟩,Z1539,Z2394,Z3424⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z930 u81 81),Z1808,Z2681⟩,⟨⟨Z371,Z3976,Z371,Z371⟩,(R u85 Z1157 85),Z2024,(R u121 Z2930 121)⟩,⟨⟨Z544,Z4076,Z544,Z544⟩,Z1393,(R u112 Z2255 112),(R u57 Z3117 57)⟩,⟨Z735,Z1584,Z2424,Z3509⟩⟩,⟨⟨⟨Z152,Z3907,Z152,Z152⟩,(R Z988 u81 81),Z1845,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z437 65),Z4015,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1218 120),(R u121 Z2096 121),Z2946⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,(R u28 Z1410 28),Z2276,(R Z3207 u128 128)⟩,⟨Z774,Z1606,(R (R u112 Z2486 112) u128 128),Z3652⟩⟩,⟨⟨⟨Z187,Z3930,Z187,Z187⟩,Z1034,(R u101 Z1894 101),Z2823⟩,⟨⟨Z492,Z4035,Z492,Z492⟩,(R u121 Z1265 121),Z2167,Z2999⟩,⟨⟨(R Z616 u92 92),Z4123,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1496,Z2347,(R u64 Z3265 64)⟩,⟨Z806,(R u37 (R u1 Z1678 1) 37),(R u114 Z2593 114),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,Z1765,Z2647⟩,⟨⟨Z305,Z3959,Z305,Z305⟩,(R u85 Z1104 85),(R u37 Z1969 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z518,Z4060,Z518,Z518⟩,Z1358,Z2226,(R u121 Z3041 121)⟩,⟨Z697,Z1543,Z2401,Z3436⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,Z967,Z1813,(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨Z396,Z3981,Z396,Z396⟩,(R u85 Z1167 85),(R u120 (R u112 Z2045 112) 120),(R u121 Z2934 121)⟩,⟨⟨Z548,Z4080,Z548,Z548⟩,(R u28 Z1398 28),Z2259,(R u121 Z3143 121)⟩,⟨Z747,Z1588,(R u112 Z2462 112),Z3517⟩⟩,⟨⟨⟨Z161,Z3917,Z161,Z161⟩,(R u28 Z1006 28),Z1865,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z455,Z4020,Z455,Z455⟩,Z1222,Z2112,(R u57 Z2953 57)⟩,⟨⟨Z592,Z4104,Z592,Z592⟩,(R u28 Z1414 28),Z2299,Z3211⟩,⟨Z779,Z1635,(R u121 (R u114 Z2516 114) 121),Z3658⟩⟩,⟨⟨⟨Z191,Z3937,Z191,Z191⟩,(R Z1039 u92 92),(R u101 Z1901 101),(R u120 Z2839 120)⟩,⟨⟨Z498,Z4039,Z498,Z498⟩,(R u121 Z1277 121),Z2191,(R u57 Z3003 57)⟩,⟨⟨Z622,Z4132,Z622,Z622⟩,Z1513,(R u112 Z2358 112),Z3317⟩,⟨(R u112 Z810 112),(R u101 (R u65 Z1704 65) 101),Z2601,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3840,(R u65 Z67 65),(R u65 Z67 65)⟩,Z921,Z1782,Z2667⟩,⟨⟨Z334,Z3965,Z334,Z334⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R u57 Z2917 57)⟩,⟨⟨Z525,Z4065,Z525,Z525⟩,Z1385,Z2233,(R Z3099 u128 128)⟩,⟨Z718,Z1547,(R u112 Z2412 112),Z3451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3897,(R u65 Z128 65),(R u65 Z128 65)⟩,Z971,Z1818,(R u114 Z2689 114)⟩,⟨⟨Z402,Z3990,Z402,Z402⟩,(R u85 Z1171 85),(R u120 (R u112 Z2051 112) 120),(R u121 Z2938 121)⟩,⟨⟨Z555,Z4084,Z555,Z555⟩,(R u28 Z1402 28),Z2263,Z3158⟩,⟨Z756,Z1595,(R u112 Z2470 112),Z3569⟩⟩,⟨⟨⟨Z175,Z3922,Z175,Z175⟩,Z1016,Z1869,(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z472,Z4024,Z472,Z472⟩,(R u120 Z1227 120),Z2139,(R u121 Z2975 121)⟩,⟨⟨Z600,Z4111,Z600,Z600⟩,(R u85 Z1475 85),(R u101 Z2311 101),Z3237⟩,⟨Z785,(R (R Z1654 u92 92) u128 128),(R u114 Z2580 114),Z3666⟩⟩,⟨⟨⟨Z262,Z3943,Z262,Z262⟩,(R u85 Z1060 85),(R u37 Z1910 37),Z2849⟩,⟨⟨Z502,Z4045,Z502,Z502⟩,Z1320,Z2195,(R u57 Z3013 57)⟩,⟨⟨Z648,Z4153,Z648,Z648⟩,Z1527,(R u112 Z2367 112),Z3322⟩,⟨Z814,(R Z1735 u50 50),Z2618,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u112 Z821 112),Z1753,Z2639⟩,⟨⟨Z289,Z3949,Z289,Z289⟩,(R u85 Z1073 85),(R u101 Z1934 101),(R u120 Z2889 120)⟩,⟨⟨Z507,Z4051,Z507,Z507⟩,(R Z1336 u92 92),Z2218,(R u121 Z3028 121)⟩,⟨⟨(R Z668 u69 69),Z4160,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1536,Z2374,Z3352⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,Z926,Z1799,(R u120 Z2678 120)⟩,⟨⟨(R Z349 u69 69),Z3971,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1128,Z2009,(R u57 Z2927 57)⟩,⟨⟨Z541,Z4072,Z541,Z541⟩,(R Z1390 u92 92),Z2252,(R (R Z3104 u92 92) u128 128)⟩,⟨Z724,Z1580,(R u112 Z2417 112),Z3475⟩⟩,⟨⟨⟨Z146,Z3904,Z146,Z146⟩,(R Z983 u81 81),Z1842,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z417 1),Z4006,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1215 120),(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨⟨Z560,Z4097,Z560,Z560⟩,(R u28 Z1407 28),(R u112 Z2268 112),Z3204⟩,⟨Z771,Z1600,(R (R u112 Z2482 112) u128 128),Z3613⟩⟩,⟨⟨⟨Z182,Z3927,Z182,Z182⟩,Z1025,(R u101 Z1890 101),(R u114 Z2797 114)⟩,⟨⟨Z488,Z4032,Z488,Z488⟩,(R u57 Z1242 57),Z2164,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z613,Z4119,Z613,Z613⟩,(R u85 Z1487 85),Z2335,(R Z3261 u128 128)⟩,⟨(R Z803 u48 48),(R u37 (R u1 Z1666 1) 37),(R u114 Z2590 114),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z842 1) 21),(R u114 Z1757 114),Z2644⟩,⟨⟨(R Z297 u69 69),Z3955,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1080 21),(R u101 Z1939 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z511,Z4055,Z511,Z511⟩,(R Z1340 u92 92),Z2222,(R u121 Z3038 121)⟩,⟨⟨Z678,Z4167,Z678,Z678⟩,Z1540,Z2395,Z3432⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,Z936,Z1809,Z2682⟩,⟨⟨Z378,Z3978,Z378,Z378⟩,(R u85 Z1158 85),(R (R Z2035 u48 48) u56 56),(R u121 Z2931 121)⟩,⟨⟨Z545,Z4077,Z545,Z545⟩,(R u28 Z1395 28),(R u112 Z2256 112),(R u121 Z3132 121)⟩,⟨Z736,Z1585,Z2425,Z3510⟩⟩,⟨⟨⟨Z156,Z3908,Z156,Z156⟩,Z989,Z1851,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z441 65),Z4017,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1219,(R u121 Z2100 121),(R u57 Z2947 57)⟩,⟨⟨(R u28 Z573 28),Z4101,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u28 Z1411 28),(R u37 Z2278 37),(R Z3208 u128 128)⟩,⟨Z775,(R u64 (R u28 Z1619 28) 64),(R (R u112 Z2487 112) u128 128),Z3653⟩⟩,⟨⟨⟨Z188,Z3933,Z188,Z188⟩,(R Z1036 u92 92),(R u101 Z1895 101),Z2824⟩,⟨⟨Z495,Z4036,Z495,Z495⟩,(R u121 Z1268 121),Z2168,(R u57 Z3000 57)⟩,⟨⟨(R Z617 u92 92),Z4128,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1500,Z2348,(R u64 Z3268 64)⟩,⟨(R u112 Z807 112),(R u101 (R u65 Z1692 65) 101),Z2594,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,Z897,Z1770,Z2655⟩,⟨⟨Z308,Z3960,Z308,Z308⟩,(R u85 Z1105 85),(R u101 Z1985 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z519,Z4062,Z519,Z519⟩,Z1367,Z2227,Z3052⟩,⟨Z698,Z1544,(R Z2406 u48 48),Z3437⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,Z968,Z1814,(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨Z397,Z3983,Z397,Z397⟩,(R u85 Z1168 85),(R u112 Z2046 112),(R u121 Z2935 121)⟩,⟨⟨Z550,Z4081,Z550,Z550⟩,(R u28 Z1399 28),(R u112 Z2260 112),(R u121 Z3144 121)⟩,⟨Z749,Z1589,(R u112 Z2465 112),Z3521⟩⟩,⟨⟨⟨Z162,Z3918,Z162,Z162⟩,(R u28 Z1007 28),Z1866,Z2753⟩,⟨⟨Z459,Z4021,Z459,Z459⟩,(R u120 Z1223 120),Z2117,(R u57 Z2956 57)⟩,⟨⟨Z593,Z4107,Z593,Z593⟩,Z1447,(R u101 Z2304 101),(R u64 Z3219 64)⟩,⟨Z780,Z1640,(R u114 Z2571 114),Z3661⟩⟩,⟨⟨⟨Z247,Z3938,Z247,Z247⟩,(R Z1040 u92 92),(R u101 (R Z1904 u69 69) 101),(R u120 Z2840 120)⟩,⟨⟨Z499,Z4040,Z499,Z499⟩,Z1288,Z2192,(R u57 Z3010 57)⟩,⟨⟨(R Z643 u5 5),Z4148,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1516,(R u112 Z2359 112),Z3318⟩,⟨Z811,Z1712,Z2607,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u114 Z922 114),Z1785,(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨Z335,Z3966,Z335,Z335⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u57 Z2918 57)⟩,⟨⟨Z530,Z4066,Z530,Z530⟩,Z1386,Z2238,(R (R Z3100 u92 92) u128 128)⟩,⟨Z719,Z1550,(R u112 Z2413 112),Z3454⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3900,(R u65 Z129 65),(R u65 Z129 65)⟩,Z972,Z1834,(R u120 Z2690 120)⟩,⟨⟨Z403,Z3993,Z403,Z403⟩,Z1180,(R u112 Z2052 112),(R u121 Z2939 121)⟩,⟨⟨Z556,Z4089,Z556,Z556⟩,(R u28 Z1403 28),Z2264,(R u64 Z3174 64)⟩,⟨Z761,Z1596,(R u112 Z2472 112),Z3570⟩⟩,⟨⟨⟨Z176,Z3923,Z176,Z176⟩,Z1018,Z1870,(R u120 Z2793 120)⟩,⟨⟨Z475,Z4027,Z475,Z475⟩,(R u120 Z1228 120),Z2140,(R u121 Z2976 121)⟩,⟨⟨Z602,Z4112,Z602,Z602⟩,(R u85 Z1478 85),(R u101 Z2317 101),Z3255⟩,⟨Z788,(R (R Z1655 u92 92) u128 128),(R u114 Z2583 114),Z3668⟩⟩,⟨⟨⟨Z284,Z3944,Z284,Z284⟩,(R u85 Z1062 85),(R u37 Z1912 37),Z2850⟩,⟨⟨Z503,Z4047,Z503,Z503⟩,Z1331,Z2196,(R u57 Z3014 57)⟩,⟨⟨Z654,Z4156,Z654,Z654⟩,Z1529,(R u112 Z2368 112),Z3327⟩,⟨Z815,Z1749,Z2619,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u112 Z822 112),(R u114 Z1754 114),Z2641⟩,⟨⟨Z291,Z3950,Z291,Z291⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1936 101),(R u120 Z2891 120)⟩,⟨⟨Z508,Z4052,Z508,Z508⟩,(R Z1337 u92 92),Z2219,(R u121 Z3029 121)⟩,⟨⟨(R Z669 u69 69),Z4161,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1537,Z2380,Z3394⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,(R u114 Z927 114),Z1800,(R u120 Z2679 120)⟩,⟨⟨(R Z352 u69 69),Z3974,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1129,Z2011,(R u57 Z2928 57)⟩,⟨⟨Z542,Z4073,Z542,Z542⟩,(R Z1391 u92 92),Z2253,Z3105⟩,⟨Z730,Z1582,(R u112 Z2418 112),Z3488⟩⟩,⟨⟨⟨Z148,Z3905,Z148,Z148⟩,(R Z984 u81 81),Z1843,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z429,Z4011,Z429,Z429⟩,Z1216,(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨⟨Z561,Z4098,Z561,Z561⟩,(R u28 Z1408 28),Z2269,(R Z3205 u128 128)⟩,⟨Z772,Z1603,(R (R u112 Z2484 112) u128 128),Z3620⟩⟩,⟨⟨⟨Z183,Z3928,Z183,Z183⟩,Z1027,(R u101 Z1891 101),Z2799⟩,⟨⟨Z489,Z4033,Z489,Z489⟩,(R u57 Z1245 57),Z2165,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R Z614 u92 92),Z4121,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u85 Z1488 85),Z2336,(R Z3262 u128 128)⟩,⟨Z804,(R u37 (R u1 Z1672 1) 37),(R u114 Z2591 114),Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3789,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 (R u1 Z847 1) 21),(R u114 Z1758 114),Z2645⟩,⟨⟨(R Z298 u69 69),Z3956,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1082 21),(R u101 Z1941 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,Z1341,Z2223,(R u121 Z3039 121)⟩,⟨Z684,Z1541,Z2399,Z3433⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,Z945,Z1811,Z2683⟩,⟨⟨Z379,Z3979,Z379,Z379⟩,(R u85 Z1159 85),(R u112 Z2042 112),(R u121 Z2932 121)⟩,⟨⟨Z546,Z4078,Z546,Z546⟩,(R u28 Z1396 28),Z2257,(R u121 Z3137 121)⟩,⟨Z737,Z1586,Z2428,Z3512⟩⟩,⟨⟨⟨Z158,Z3915,Z158,Z158⟩,(R u28 Z994 28),Z1852,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z443 65),Z4018,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1220,(R u121 Z2102 121),(R u57 Z2949 57)⟩,⟨⟨(R u28 Z585 28),Z4102,(R u28 Z585 28),(R u28 Z585 28)⟩,(R u28 Z1412 28),(R u37 Z2285 37),Z3209⟩,⟨Z777,(R u64 (R u28 Z1625 28) 64),Z2488,Z3654⟩⟩,⟨⟨⟨Z189,Z3934,Z189,Z189⟩,(R Z1037 u92 92),(R u101 Z1896 101),(R u120 Z2837 120)⟩,⟨⟨Z496,Z4037,Z496,Z496⟩,(R u121 Z1271 121),Z2169,(R u57 Z3001 57)⟩,⟨⟨Z619,Z4130,Z619,Z619⟩,Z1510,(R Z2353 u48 48),(R u64 Z3271 64)⟩,⟨Z808,(R u101 (R u65 Z1698 65) 101),Z2595,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z908 u50 50),Z1773,Z2656⟩,⟨⟨Z331,Z3963,Z331,Z331⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z521,Z4063,Z521,Z521⟩,Z1379,Z2231,(R u64 (R u28 Z3070 28) 64)⟩,⟨Z700,Z1545,(R u112 Z2409 112),Z3439⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3895,(R u65 Z125 65),(R u65 Z125 65)⟩,Z969,Z1815,(R u114 Z2687 114)⟩,⟨⟨Z400,Z3985,Z400,Z400⟩,(R u85 Z1169 85),(R u112 Z2048 112),(R u121 Z2936 121)⟩,⟨⟨Z551,Z4082,Z551,Z551⟩,(R u28 Z1400 28),(R u112 Z2261 112),(R u121 Z3150 121)⟩,⟨Z751,Z1591,(R u112 Z2466 112),Z3524⟩⟩,⟨⟨⟨Z172,Z3919,Z172,Z172⟩,(R u28 Z1009 28),Z1867,(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z469,Z4022,Z469,Z469⟩,(R u120 Z1224 120),Z2135,(R u121 Z2973 121)⟩,⟨⟨Z595,Z4108,Z595,Z595⟩,(R u21 Z1461 21),(R u101 Z2307 101),(R u64 Z3220 64)⟩,⟨Z782,Z1646,(R u114 Z2574 114),Z3663⟩⟩,⟨⟨⟨Z258,Z3939,Z258,Z258⟩,(R Z1041 u92 92),Z1905,(R u120 Z2841 120)⟩,⟨⟨Z500,Z4043,Z500,Z500⟩,(R u28 Z1291 28),Z2193,(R u57 Z3011 57)⟩,⟨⟨Z645,Z4151,Z645,Z645⟩,Z1519,Z2361,Z3319⟩,⟨(R u112 Z812 112),Z1723,Z2615,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,Z923,Z1796,(R u114 Z2675 114)⟩,⟨⟨Z336,Z3968,Z336,Z336⟩,(R u85 Z1110 85),(R u101 Z1997 101),(R u57 Z2921 57)⟩,⟨⟨Z531,Z4067,Z531,Z531⟩,Z1387,Z2243,(R (R Z3101 u92 92) u128 128)⟩,⟨Z720,Z1551,(R u112 Z2414 112),Z3458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3901,(R u65 Z130 65),(R u65 Z130 65)⟩,Z979,Z1839,(R u120 Z2691 120)⟩,⟨⟨Z404,Z3995,Z404,Z404⟩,Z1182,(R u120 (R u112 Z2054 112) 120),(R u121 Z2940 121)⟩,⟨⟨Z557,Z4090,Z557,Z557⟩,(R u28 Z1404 28),Z2265,Z3183⟩,⟨Z762,Z1597,(R u112 Z2474 112),Z3578⟩⟩,⟨⟨⟨Z177,Z3924,Z177,Z177⟩,Z1019,(R u37 Z1879 37),(R u120 Z2794 120)⟩,⟨⟨Z478,Z4028,Z478,Z478⟩,Z1229,Z2141,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z604,Z4113,Z604,Z604⟩,(R u85 Z1481 85),(R u101 Z2322 101),(R Z3258 u128 128)⟩,⟨Z789,(R (R Z1657 u92 92) u128 128),(R u114 Z2586 114),Z3670⟩⟩,⟨⟨⟨Z285,Z3945,Z285,Z285⟩,(R u85 Z1064 85),(R u37 Z1915 37),Z2852⟩,⟨⟨Z504,Z4048,Z504,Z504⟩,Z1332,Z2201,(R u57 Z3015 57)⟩,⟨⟨Z656,Z4157,Z656,Z656⟩,Z1530,(R u112 Z2369 112),Z3328⟩,⟨(R u112 Z816 112),(R u114 Z1750 114),Z2620,Z3746⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
