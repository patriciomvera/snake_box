import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2569906 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 1728595) (lf 132507192058031)) (node (node (lf 113810124955783) (lf 109961766567966) (lf 113810124955783) (lf 113810124955783)) (lf 9224227824150620029082) (lf 6376087579) (lf 1908953)) (node (node (lf 120407194837147) (lf 16107044931) (lf 120407194837147) (lf 120407194837147)) (lf 918844288368394372) (lf 123710025195735) (lf 3514795)) (node (lf 10805813393) (lf 7315529805) (lf 9076870068535266394310) (lf 3424585))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 12544200348022960848916) (lf 62129722499121)) (node (node (lf 12013707411) (lf 13422362659) (lf 12013707411) (lf 12013707411)) (lf 16980091037) (lf 53332555767885) (lf 2072701)) (node (node (lf 121508719730843) (lf 117661971955796) (lf 121508719730843) (lf 121508719730843)) (lf 127008023060679) (lf 9371954918371161194702) (lf 3440925)) (node (lf 3557072901) (lf 5436465223) (lf 7584161865) (lf 3490133))) (node (node (node (lf 13356032135) (lf 9664225296) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 1540282755446358086) (lf 958547)) (node (node (lf 5704425477) (lf 16107462768) (lf 5704425477) (lf 5704425477)) (lf 1144019321196232862) (lf 139103053766813) (lf 139104060407996)) (node (node (lf 10551960982613777399822) (lf 139652339056726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12101532530700077023240) (lf 123710025212065) (lf 3260715)) (node (lf 2617548809) (lf 14966972559) (lf 68727060930661) (lf 3375457))) (node (node (node (lf 109960357789828) (lf 13087506460) (lf 109960357789828) (lf 109960357789828)) (lf 20804255794) (lf 9076798001593970114710) (lf 1859763)) (node (node (lf 2214764553) (lf 16912449588) (lf 2214764553) (lf 2214764553)) (lf 1859779) (lf 69825498701915) (lf 70927023841377)) (node (node (lf 2214846493) (lf 131956831289446) (lf 2214846493) (lf 2214846493)) (lf 745551) (lf 107598678076773038304280644) (lf 3522871)) (node (lf 1433763) (lf 132506252353743) (lf 1135039063399415980) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 6107619411) (lf 140203773452495)) (node (node (lf 82209907429036952849055752) (lf 10604019742) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 68723570860061) (lf 14832853147) (lf 8389615707)) (node (node (lf 981871590655615122) (lf 17046683715) (lf 981871590655615122) (lf 981871590655615122)) (lf 47834058006599) (lf 140202833862871) (lf 3457297)) (node (lf 1335331) (lf 100344827939109294114897932) (lf 9076870068535266164902) (lf 3162443))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (lf 7583703087) (lf 12544308438262509764628) (lf 111225898279995991730552880)) (node (node (lf 12013756563) (lf 14362001443) (lf 12013756563) (lf 12013756563)) (lf 8523341883) (lf 53332555702301) (lf 68726792364093)) (node (node (lf 6936696433977169445004) (lf 14227955796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 127008023044231) (lf 1843297) (lf 3490079)) (node (lf 11074289796) (lf 7449731143) (lf 16175145161) (lf 3424599))) (node (node (node (lf 4899020807) (lf 117657408552976) (lf 4899020807) (lf 4899020807)) (lf 483379) (lf 1540282755446358086) (lf 1007667)) (node (node (lf 46732801122309) (lf 17046986878) (lf 46732801122309) (lf 46732801122309)) (lf 1548465) (lf 139103322218701) (lf 14093889002893577404510)) (node (node (lf 122606352326799) (lf 15772418144) (lf 122606352326799) (lf 122606352326799)) (lf 119311039013063) (lf 8302034753247350751392) (lf 3309873)) (node (lf 3288637449) (lf 53331750412361) (lf 68727060930605) (lf 3490145))) (node (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (lf 1531963) (lf 123709622509769) (lf 8389566517)) (node (node (lf 18790744072) (lf 14227767363) (lf 18790744072) (lf 18790744072)) (lf 55531042054213) (lf 53332690001951) (lf 3162371)) (node (node (lf 6509830175) (lf 16108052592) (lf 6509830175) (lf 6509830175)) (lf 1679555) (lf 107598678076773038304034852) (lf 3277119)) (node (lf 1925307) (lf 132505178579145) (lf 69826572574823) (lf 3506535)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 14698586323) (lf 9372026984762365821102)) (node (node (lf 7674638256168252850316) (lf 131951999451166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570745373) (lf 16846119067) (lf 8255135803)) (node (node (lf 1286173) (lf 123158724870216) (lf 1286173) (lf 1286173)) (lf 56629748359175) (lf 140202833862815) (lf 3375385)) (node (lf 811043) (lf 14027432077) (lf 57731273498697) (lf 3293515))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (lf 11879702673) (lf 121510330671253) (lf 132507192074417)) (node (node (lf 1946329107) (lf 819235) (lf 1946329107) (lf 1946329107)) (lf 11732696719070832476190) (lf 68725718491165) (lf 114852675792889672121417788)) (node (node (lf 8117414155484147122316) (lf 139652204838996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1646665) (lf 70925010313297) (lf 3408169)) (node (lf 319495) (lf 14027448519) (lf 909419) (lf 3391835))) (node (node (node (lf 4899020805) (lf 131951059927056) (lf 4899020805) (lf 4899020805)) (lf 102266595197074) (lf 119311441649815) (lf 13651140117477859147826)) (node (node (lf 85771907383428) (lf 14227767348) (lf 85771907383428) (lf 85771907383428)) (lf 1597507) (lf 121510330736797) (lf 14093884496544365527102)) (node (node (lf 122606218043535) (lf 15435874404) (lf 122606218043535) (lf 122606218043535)) (lf 128107132035269) (lf 1013430876934635680) (lf 3473717)) (node (lf 1333122667527847944) (lf 62127843418185) (lf 110016382146554406048989228) (lf 3309923))) (node (node (node (lf 1171471) (lf 15771861020) (lf 1171471) (lf 1171471)) (lf 94905178124558541550665754) (lf 15101272277) (lf 2089207)) (node (node (lf 32437673631771) (lf 15033172035) (lf 32437673631771) (lf 32437673631771)) (lf 55531042021381) (lf 69825364451415) (lf 3252619)) (node (node (lf 53328528777233) (lf 17047576702) (lf 53328528777233) (lf 53328528777233)) (lf 1794255) (lf 13208337187768711561254) (lf 3293509)) (node (lf 4094042157) (lf 132505178579089) (lf 69826572574767) (lf 3211631)))) (node (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 14698569875) (lf 62129856946225)) (node (node (lf 1812111379) (lf 1335348) (lf 1812111379) (lf 1812111379)) (lf 16980091067) (lf 68725987057755) (lf 17114816731)) (node (node (lf 121506840682651) (lf 15772221512) (lf 121506840682651) (lf 121506840682651)) (lf 98531217785703672605851654) (lf 140202699579599) (lf 3490073)) (node (lf 1859747) (lf 15906611405) (lf 7047274569) (lf 3375445))) (node (node (node (lf 10134610055) (lf 85771570872336) (lf 10134610055) (lf 10134610055)) (lf 16174686381) (lf 990909030104334484) (lf 1085498367650955440)) (node (node (lf 1946329093) (lf 1925155) (lf 1946329093) (lf 1946329093)) (lf 17114325167) (lf 139103322218715) (lf 139105000063196)) (node (node (lf 52231030431771) (lf 14362173526) (lf 52231030431771) (lf 52231030431771)) (lf 12101532530700077023300) (lf 12986944728738600452128) (lf 3522857)) (node (lf 6912532487) (lf 14966972615) (lf 1958123) (lf 3244381))) (node (node (node (lf 598025) (lf 10469269532) (lf 598025) (lf 598025)) (lf 11363716799950764785684) (lf 8191327264458147414166) (lf 2023603)) (node (node (lf 86871553228934) (lf 15435874356) (lf 86871553228934) (lf 86871553228934)) (lf 811075) (lf 9298167940976811278492) (lf 1148555360443547838)) (node (node (lf 8191210140627843104910) (lf 16912449636) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8560262138234951729288) (lf 1053968771877191842) (lf 3408183)) (node (lf 1433773) (lf 62127843385361) (lf 139104396091565) (lf 3424613))) (node (node (node (lf 87420906365063) (lf 10940039198) (lf 87420906365063) (lf 87420906365063)) (lf 16845873339) (lf 1794139) (lf 17114783959)) (node (node (lf 10404369013426501156891) (lf 15435874371) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 117111747322053) (lf 69825364353055) (lf 3350935)) (node (lf 10805829789) (lf 1053962173398220994) (lf 131407277777095) (lf 3293511)) (node (lf 7315365933) (lf 132506252353681) (lf 110621361578709332567638062) (lf 3375473))))) (node (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 5839167571) (lf 140203907735759)) (node (node (lf 113811198828687) (lf 116558836432926) (lf 113811198828687) (lf 113811198828687)) (lf 1548349) (lf 104576584825608357357961242) (lf 16510681304)) (node (node (lf 120407060603027) (lf 16107724912) (lf 120407060603027) (lf 120407060603027)) (lf 954873085387358340) (lf 140202833862875) (lf 3547567)) (node (lf 123705863938193) (lf 6241755205) (lf 9076870068535266394278) (lf 3457353))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (lf 16040452239) (lf 12544308438262509879316) (lf 111225898279995991999184976)) (node (node (lf 14161191059) (lf 13423108168) (lf 14161191059) (lf 14161191059)) (lf 139100905906333) (lf 68725987057749) (lf 68727732019261)) (node (node (lf 103914386137229) (lf 123159530176596) (lf 103914386137229) (lf 103914386137229)) (lf 118210990497927) (lf 8265145767599913156766) (lf 3490077)) (node (lf 6778429477) (lf 6376005711) (lf 16175145191) (lf 3539285))) (node (node (node (lf 1122313) (lf 13087408144) (lf 1122313) (lf 1122313)) (lf 434227) (lf 188022797295698) (lf 958515)) (node (node (lf 5704687637) (lf 16912449571) (lf 5704687637) (lf 5704687637)) (lf 1564861) (lf 123709890928845) (lf 2089087)) (node (node (lf 88521357615255) (lf 15033204832) (lf 88521357615255) (lf 88521357615255)) (lf 12101532530700077006856) (lf 123710025179345) (lf 3309867)) (node (lf 7046750245) (lf 16040714383) (lf 62129722662989) (lf 3408225))) (node (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (lf 20804157478) (lf 123709622509781) (lf 1126035161941164210)) (node (node (lf 153933775536136) (lf 17046683700) (lf 153933775536136) (lf 153933775536136)) (lf 1613893) (lf 53332690034719) (lf 70927023743073)) (node (node (lf 18144022470673) (lf 138553901154406) (lf 18144022470673) (lf 18144022470673)) (lf 876635) (lf 107598678076773038304280612) (lf 3440955)) (node (lf 1532079) (lf 123709085573265) (lf 1080994218401956012) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 5839151123) (lf 140203773452463)) (node (node (lf 6493974569610265067656) (lf 126454441230366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 33538661785629) (lf 16846151899) (lf 8389615675)) (node (node (lf 981886983952629915) (lf 17047249022) (lf 981886983952629915) (lf 981886983952629915)) (lf 56630151028807) (lf 123710025162911) (lf 3358995)) (node (lf 303139) (lf 14027432133) (lf 9076870067985174806694) (lf 3195211))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (lf 7583703085) (lf 121510330785989) (lf 111225898279994892218925104)) (node (node (lf 14161240211) (lf 14362632278) (lf 14161240211) (lf 14161240211)) (lf 4228243487) (lf 68725987057693) (lf 114852675792889672658419804)) (node (node (lf 8117288054694580748428) (lf 15772319828) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 7896134315035445444742) (lf 53332690051153) (lf 3522847)) (node (lf 1368103) (lf 5302181903) (lf 131957033582792) (lf 3473751))) (node (node (node (lf 1140924421) (lf 123154966773776) (lf 1140924421) (lf 1140924421)) (lf 417811) (lf 119311441748167) (lf 811091)) (node (node (lf 83418980840616371454885892) (lf 548916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1548449) (lf 123709890863261) (lf 14093889002893577404478)) (node (node (lf 105014032031895) (lf 131956428636256) (lf 105014032031895) (lf 105014032031895)) (lf 128107132035271) (lf 1013431976714764448) (lf 3375413)) (node (lf 1333091880531165192) (lf 62127843434569) (lf 62129722466349) (lf 3514795))) (node (node (node (lf 112711552966797) (lf 10469802012) (lf 112711552966797) (lf 112711552966797)) (lf 4228358203) (lf 15101272279) (lf 7852564565)) (node (node (lf 153933775536136) (lf 14228676692) (lf 153933775536136) (lf 153933775536136)) (lf 46734143692805) (lf 69825498701903) (lf 3187075)) (node (node (lf 53328528793617) (lf 16912449643) (lf 53328528793617) (lf 53328528793617)) (lf 1794253) (lf 1892455) (lf 3547567)) (node (lf 1053944579064430754) (lf 114912724066449) (lf 62129856897103) (lf 3539303)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 7449468943) (lf 14295916691) (lf 9372022478413690945710)) (node (node (lf 7674638256168252850312) (lf 138549069316126) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11658617006051033448476) (lf 9224371956933029675162) (lf 17114833147)) (node (node (lf 15944730714125) (lf 13422592072) (lf 15944730714125) (lf 15944730714125)) (lf 56630687948871) (lf 140202699612375) (lf 3408153)) (node (lf 1351843) (lf 14832738501) (lf 7047274597) (lf 3342667))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (lf 16174686383) (lf 990910679573217476) (lf 1085498367919587536)) (node (node (lf 3556941843) (lf 1335396) (lf 3556941843) (lf 3556941843)) (lf 12819325087) (lf 105180088500219139439820828) (lf 114852565098911132447113276)) (node (node (lf 8117414157133615890572) (lf 123159664394326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 44535120453701) (lf 53332555735073) (lf 3424553)) (node (lf 843815) (lf 14966989007) (lf 876643) (lf 3440987))) (node (node (node (lf 139273) (lf 138548129792016) (lf 139273) (lf 139273)) (lf 33538661720085) (lf 118211661586583) (lf 2056439)) (node (node (lf 116558232961156) (lf 14362001460) (lf 116558232961156) (lf 116558232961156)) (lf 565315) (lf 139103053717661) (lf 140204578824415)) (node (node (lf 7010483411371519295630) (lf 876644) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 8560262142083443769540) (lf 1859683) (lf 3506485)) (node (lf 1333122667527831560) (lf 62128917192781) (lf 110016824881924623630434348) (lf 3342691))) (node (node (node (lf 25840603766799) (lf 131951865233436) (lf 25840603766799) (lf 25840603766799)) (lf 12819341499) (lf 14564368585) (lf 2023655)) (node (node (lf 50029859676187) (lf 15033983072) (lf 50029859676187) (lf 50029859676187)) (lf 97926090784102505085681668) (lf 52232909938719) (lf 3260675)) (node (node (lf 6509830161) (lf 138554572243056) (lf 6509830161) (lf 6509830161)) (lf 1925327) (lf 13208364209916567142438) (lf 3342661)) (node (lf 7315267629) (lf 132506252353737) (lf 69826438291535) (lf 3244399)))) (node (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (lf 12819226791) (lf 1744981) (lf 70926084202545)) (node (node (lf 10109185075051814354963) (lf 1597475) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 139100906021021) (lf 53332555816989) (lf 17114816699)) (node (node (lf 86322065875085) (lf 131954818023496) (lf 86322065875085) (lf 86322065875085)) (lf 98531217821735768159698950) (lf 122609976598687) (lf 3522841)) (node (lf 1351717) (lf 15906480269) (lf 62129454227529) (lf 3391829))) (node (node (node (lf 11208351879) (lf 86871082516496) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 990910679573102740) (lf 1085497268139327664)) (node (node (lf 3557007381) (lf 1335403) (lf 3557007381) (lf 3557007381)) (lf 17114325151) (lf 123709890977949) (lf 139105000063164)) (node (node (lf 10551960966121102983182) (lf 15772336214) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 12101424440460528091144) (lf 12987084341976450695200) (lf 3162411)) (node (lf 127005338427527) (lf 16040714439) (lf 1925347) (lf 3277149))) (node (node (node (lf 110510650499207) (lf 10940022812) (lf 110510650499207) (lf 110510650499207)) (lf 11363716796102272647188) (lf 9076798002144061571222) (lf 2056419)) (node (node (lf 117658348609682) (lf 876596) (lf 117658348609682) (lf 117658348609682)) (lf 1614019) (lf 9298154428528259072156) (lf 1148555359906676926)) (node (node (lf 8191210140627843072142) (lf 17046683748) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8560262142083443769480) (lf 55531981545509) (lf 3424567)) (node (lf 1417379) (lf 62128917192721) (lf 132507057627309) (lf 3457381))) (node (node (node (lf 96217938927759) (lf 10603626526) (lf 96217938927759) (lf 96217938927759)) (lf 12819325083) (lf 6376104027) (lf 16577781975)) (node (node (lf 10404369013426366930962) (lf 15436636262) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 112713432342661) (lf 105784551419033653416149022) (lf 3416479)) (node (lf 123705863954589) (lf 1679437) (lf 128108608413863) (lf 3342663)) (node (lf 12685025453) (lf 8855446076609906966728) (lf 110621361574202983892762670) (lf 3408241))))) (node (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 6107603027) (lf 140203907735727)) (node (node (lf 927837191354310790) (lf 117658348077086) (lf 927837191354310790) (lf 927837191354310790)) (lf 33539064504349) (lf 14967087323) (lf 2056315)) (node (node (lf 120407194820755) (lf 16912449603) (lf 120407194820755) (lf 120407194820755)) (lf 954875284410613892) (lf 123710025195679) (lf 3383707)) (node (lf 15100813469) (lf 7315497029) (lf 8781695141208057757862) (lf 3490121))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (lf 8781505959783715618958) (lf 12544308434414017740820) (lf 111225898279995991999184944)) (node (node (lf 10403111059) (lf 14227767331) (lf 10403111059) (lf 10403111059)) (lf 1564735) (lf 53332555767837) (lf 70926889492573)) (node (node (lf 121508719730837) (lf 14227898452) (lf 121508719730837) (lf 121508719730837)) (lf 127007083520135) (lf 9371954918371161129118) (lf 3408159)) (node (lf 6778298373) (lf 7449747535) (lf 132506789404873) (lf 3359063))) (node (node (node (lf 73735) (lf 109960827043856) (lf 73735) (lf 73735)) (lf 3959857203) (lf 188022327492678) (lf 1007715)) (node (node (lf 29139004465157) (lf 16912769148) (lf 29139004465157) (lf 29139004465157)) (lf 1564849) (lf 139103322218709) (lf 69827243532351)) (node (node (lf 105014166282395) (lf 126458870415456) (lf 105014166282395) (lf 105014166282395)) (lf 128106595147973) (lf 123709622460577) (lf 3326251)) (node (lf 3288653833) (lf 8781650092566125265038) (lf 62129722662957) (lf 3440993))) (node (node (node (lf 86321394720901) (lf 116558702215196) (lf 86321394720901) (lf 86321394720901)) (lf 20804255782) (lf 119311441764553) (lf 8389566565)) (node (node (lf 18790744084) (lf 13422362691) (lf 18790744084) (lf 18790744084)) (lf 46734412161093) (lf 53332690001999) (lf 70926889525345)) (node (node (lf 53328528793629) (lf 139653412798566) (lf 53328528793629) (lf 53328528793629)) (lf 12175328519692063703106) (lf 107598678058756990325784612) (lf 3178813)) (node (lf 1925295) (lf 132505178595473) (lf 1135037413930401964) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 6107586579) (lf 140203773255855)) (node (node (lf 7674566190327676371080) (lf 10604077086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 68723570810925) (lf 14967070875) (lf 8523833435)) (node (node (lf 981886983818403986) (lf 116561655005256) (lf 981886983818403986) (lf 981886983818403986)) (lf 56630687899719) (lf 140202833862863) (lf 3490067)) (node (lf 319523) (lf 14832771277) (lf 1908841) (lf 3244363))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (lf 7583703057) (lf 121510599237829) (lf 132507192107241)) (node (node (lf 7748434236364146507923) (lf 15033172003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8523341871) (lf 68725718556749) (lf 114852675792889672658419772)) (node (node (lf 8117414157133615939732) (lf 131955623329876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8486430125394151096454) (lf 53332690051105) (lf 3211553)) (node (lf 385063) (lf 7449731087) (lf 1925227) (lf 3490135))) (node (node (node (lf 73733) (lf 9664495632) (lf 73733) (lf 73733)) (lf 3959840787) (lf 122610110881991) (lf 811059)) (node (node (lf 117108525670547) (lf 1597492) (lf 117108525670547) (lf 117108525670547)) (lf 1450145) (lf 139103322218653) (lf 14093889002893577273406)) (node (node (lf 122606218076311) (lf 138553498501216) (lf 122606218076311) (lf 122606218076311)) (lf 119310502125705) (lf 1013431976714698912) (lf 3391797)) (node (lf 1333122667527847972) (lf 62128917192783) (lf 68726792429645) (lf 3539297))) (node (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094124083) (lf 14564384969) (lf 7852564533)) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (lf 55530236715013) (lf 53332689936415) (lf 3195139)) (node (node (lf 2214830097) (lf 16913358972) (lf 2214830097) (lf 2214830097)) (lf 1925325) (lf 13208364209916567371846) (lf 3178821)) (node (lf 1417261) (lf 132506252353741) (lf 62129856897071) (lf 3178861)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 14698602707) (lf 1974385)) (node (node (lf 7674638256168252833928) (lf 139648580960286) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11658900734477227884572) (lf 1810525) (lf 16980599003)) (node (node (lf 33537051025429) (lf 126457259802696) (lf 33537051025429) (lf 33537051025429)) (lf 56630687883271) (lf 122610245099679) (lf 3424537)) (node (lf 1368227) (lf 15906480325) (lf 62129454243913) (lf 3391821))) (node (node (node (lf 11208302727) (lf 3211649) (lf 11208302727) (lf 11208302727)) (lf 132503030849681) (lf 990910679573217428) (lf 1085498367919587504)) (node (node (lf 5704425491) (lf 15435874339) (lf 5704425491) (lf 5704425491)) (lf 17114325179) (lf 105181121517887267174711324) (lf 114852675792886373586534460)) (node (node (lf 1302559) (lf 14362116182) (lf 1302559) (lf 1302559)) (lf 40136939708425) (lf 70925010313249) (lf 3457321)) (node (lf 6912532487) (lf 16040730831) (lf 1007723) (lf 3490139))) (node (node (node (lf 4899086345) (lf 139647641436176) (lf 4899086345) (lf 4899086345)) (lf 11363464594523139899412) (lf 122609976533143) (lf 2023651)) (node (node (lf 118208171532435) (lf 15033172020) (lf 118208171532435) (lf 118208171532435)) (lf 581699) (lf 139103053652125) (lf 1148555360443678942)) (node (node (lf 8191075032088930599054) (lf 1925220) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7969930299079227113608) (lf 6913040483) (lf 3522869)) (node (lf 483375) (lf 62128917192777) (lf 110016824868412175078228012) (lf 3375461))) (node (node (node (lf 43432789811215) (lf 138548935098396) (lf 43432789811215) (lf 43432789811215)) (lf 12685107379) (lf 15101272265) (lf 2023639)) (node (node (lf 10404224882845128286226) (lf 819267) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 97926681079912863791333380) (lf 69825364418639) (lf 3293443)) (node (node (lf 10625756950164884652048) (lf 139654083887216) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1794243) (lf 13208364209366475784230) (lf 3211591)) (node (lf 4094009381) (lf 123709085524113) (lf 69826438291503) (lf 3285391)))) (node (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (lf 11745419407) (lf 51132995510293) (lf 62129856716849)) (node (node (lf 10134659219) (lf 1335363) (lf 10134659219) (lf 10134659219)) (lf 12684992669) (lf 68725718605909) (lf 16846119099)) (node (node (lf 103914386186389) (lf 138551887888456) (lf 103914386186389) (lf 103914386186389)) (lf 118211393167559) (lf 140202699579551) (lf 3244315)) (node (lf 3557138469) (lf 8707854109071898083468) (lf 7584161893) (lf 3424597))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (lf 16174686353) (lf 1761367) (lf 1007733)) (node (node (lf 5704491029) (lf 1925283) (lf 5704491029) (lf 5704491029)) (lf 140200551866527) (lf 139103053766869) (lf 139104999932092)) (node (node (lf 10551960982613844549658) (lf 131955757547606) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 99135754491495030974873608) (lf 12987084341976450596896) (lf 3195179)) (node (lf 95668720124038) (lf 13893165199) (lf 2056427) (lf 3211615))) (node (node (node (lf 110510650499205) (lf 10469408796) (lf 110510650499205) (lf 110510650499205)) (lf 11363716799950764670996) (lf 9076770979996205891734) (lf 2056403)) (node (node (lf 117657878806662) (lf 1925172) (lf 117657878806662) (lf 117657878806662)) (lf 1630403) (lf 1826911) (lf 1148553160883421374)) (node (node (lf 8191210140077751713934) (lf 15435915366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8560262142083443753096) (lf 57731139018789) (lf 3473719)) (node (lf 1532077) (lf 123709085573321) (lf 139104127393965) (lf 3506533))) (node (node (node (lf 113810124972175) (lf 10603749406) (lf 113810124972175) (lf 113810124972175)) (lf 12550824091) (lf 6241869907) (lf 2023657)) (node (node (lf 87421711769747) (lf 1925187) (lf 87421711769747) (lf 87421711769747)) (lf 117111478853765) (lf 105785658228184424664121374) (lf 3449251)) (node (lf 10805829777) (lf 5436448837) (lf 127008828350631) (lf 3375433)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 140203907735783) (lf 3441009))))) (node (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 5704933395) (lf 132507191861423)) (node (node (lf 44531361898505) (lf 123155906297886) (lf 44531361898505) (lf 44531361898505)) (lf 68723570860085) (lf 16846135515) (lf 8523849851)) (node (node (lf 837756402579759250) (lf 16913031292) (lf 837756402579759250) (lf 837756402579759250)) (lf 1630279) (lf 123710025162959) (lf 3211535)) (node (lf 15100813457) (lf 7315628109) (lf 9076843046387410583718) (lf 3539273))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 102762974726246480931749908) (lf 111225344864161882050265136)) (node (node (lf 12013723795) (lf 14228414548) (lf 12013723795) (lf 12013723795)) (lf 4228341791) (lf 68725987057741) (lf 70926889492541)) (node (node (lf 121508719730829) (lf 126458065109076) (lf 121508719730829) (lf 121508719730829)) (lf 127008023109831) (lf 9371950412022486253726) (lf 3440927)) (node (lf 55528894275589) (lf 6375989319) (lf 15638257865) (lf 3408215))) (node (node (node (lf 4899020807) (lf 116557896908816) (lf 4899020807) (lf 4899020807)) (lf 3557187603) (lf 188022797295686) (lf 1007699)) (node (node (lf 46732801187861) (lf 17046683683) (lf 46732801187861) (lf 46732801187861)) (lf 1564833) (lf 123709890928797) (lf 69826438225983)) (node (node (lf 105014166282391) (lf 15033262176) (lf 105014166282391) (lf 105014166282391)) (lf 110514274869385) (lf 1013431976714764496) (lf 3178801)) (node (lf 7046750217) (lf 1712209) (lf 68727060930637) (lf 3473761))) (node (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 170428463464486) (lf 14564384981) (lf 8389566549)) (node (node (lf 18790645768) (lf 13423370312) (lf 18790645768) (lf 18790645768)) (lf 55530505183301) (lf 69825498701911) (lf 1729453183866994800)) (node (node (lf 2214846481) (lf 16107044971) (lf 2214846481) (lf 2214846481)) (lf 1695949) (lf 107598678076771388835266596) (lf 3277117)) (node (lf 1532067) (lf 123709085556937) (lf 1957999) (lf 3457383)))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 14430150867) (lf 8855513644349823500462)) (node (node (lf 7674638247921714299016) (lf 15771877406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570810909) (lf 14698569883) (lf 8523833403)) (node (node (lf 981886983952621714) (lf 117661166649416) (lf 981886983952621714) (lf 981886983952621714)) (lf 47833655336967) (lf 123710025097375) (lf 3277077)) (node (lf 417827) (lf 15906513101) (lf 62129454243941) (lf 3260747))) (node (node (node (lf 4764852231) (lf 3473791) (lf 4764852231) (lf 4764852231)) (lf 11216124826914795126800) (lf 119311307415701) (lf 132507192107185)) (node (node (lf 1220629) (lf 15033720928) (lf 1220629) (lf 1220629)) (lf 8523341855) (lf 68725718556701) (lf 114852675792889672658288700)) (node (node (lf 8117414157133615939724) (lf 138552693194836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8486466157489704943750) (lf 53332689952801) (lf 3375401)) (node (lf 6912598055) (lf 100949364644900102929432590) (lf 893035) (lf 3539287))) (node (node (node (lf 4899020805) (lf 126453501706256) (lf 4899020805) (lf 4899020805)) (lf 12550824083) (lf 122610110881943) (lf 679987)) (node (node (lf 117108525670533) (lf 13422362676) (lf 117108525670533) (lf 117108525670533)) (lf 104466222547104) (lf 139103053717709) (lf 14093889002892771967038)) (node (node (lf 105014032031887) (lf 139653010145376) (lf 105014032031887) (lf 105014032031887)) (lf 128106595147913) (lf 1013431976446263456) (lf 3424565)) (node (lf 1333122666856742920) (lf 53331750395977) (lf 68726792429613) (lf 3228003))) (node (node (node (lf 918828892453707908) (lf 10469859356) (lf 918828892453707908) (lf 918828892453707908)) (lf 8254873627) (lf 123709622493385) (lf 7852433461)) (node (node (lf 17044376608787) (lf 14362894422) (lf 17044376608787) (lf 17044376608787)) (lf 55531042086981) (lf 69825498701855) (lf 3227907)) (node (node (lf 6509830173) (lf 17046683755) (lf 6509830173) (lf 6509830173)) (lf 1695939) (lf 13208364209916567371814) (lf 3227973)) (node (lf 3288703013) (lf 123709085556881) (lf 69826572574799) (lf 3309933)))) (node (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (lf 12819243183) (lf 14430134419) (lf 70926084202605)) (node (node (lf 1204243) (lf 426019) (lf 1204243) (lf 1204243)) (lf 12685107357) (lf 53332555817045) (lf 16980598971)) (node (node (lf 85837127663781805736280084) (lf 13422649416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 98530627489893313900199942) (lf 140202699612319) (lf 3473689)) (node (lf 1466531) (lf 13758931085) (lf 7584161895) (lf 3359055))) (node (node (node (lf 13355786375) (lf 3342721) (lf 13355786375) (lf 13355786375)) (lf 11879686289) (lf 972894631594852500) (lf 1085498367919390896)) (node (node (lf 46732801122323) (lf 15436374118) (lf 46732801122323) (lf 46732801122323)) (lf 12819226783) (lf 123709890978005) (lf 139104127525053)) (node (node (lf 52231030448159) (lf 126458199326806) (lf 52231030448159) (lf 52231030448159)) (lf 44535120453641) (lf 12987084341976450695248) (lf 3506473)) (node (lf 6912598055) (lf 14027448463) (lf 1941739) (lf 3178845))) (node (node (node (lf 4899086345) (lf 86871887822876) (lf 4899086345) (lf 4899086345)) (lf 11363716799950764785700) (lf 9076798002144061571270) (lf 2023635)) (node (node (lf 118208171532423) (lf 819252) (lf 118208171532423) (lf 118208171532423)) (lf 680003) (lf 9298167940976811344076) (lf 1148555360443678910)) (node (node (lf 8191210140627843104918) (lf 16107044964) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8560226109437932765320) (lf 106993846205060452603936802) (lf 3359031)) (node (lf 10994736881380318609442) (lf 53331750363153) (lf 139104396091597) (lf 3391845))) (node (node (node (lf 9961593105863934074886) (lf 139648446742556) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685107355) (lf 1008925627905638600) (lf 17114783975)) (node (node (lf 10404368998033204142098) (lf 1597540) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 97926681115943859833552900) (lf 69825364418591) (lf 3326211)) (node (node (lf 88521357631633) (lf 139654889193596) (lf 88521357631633) (lf 88521357631633)) (lf 1925339) (lf 128108608643271) (lf 3227975)) (node (lf 7315234853) (lf 132505178546321) (lf 110620845065368920025317422) (lf 3342703)))) (node (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 12544308438262509879364) (lf 70926084186161)) (node (node (lf 10403094675) (lf 1597603) (lf 10403094675) (lf 10403094675)) (lf 16980091053) (lf 68725718605853) (lf 9372081034554964132026)) (node (node (lf 103914386186381) (lf 139651399532616) (lf 103914386186381) (lf 103914386186381)) (lf 127007486189767) (lf 140202699514015) (lf 3293467)) (node (lf 6778363941) (lf 1695823) (lf 7047258185) (lf 3473749))) (node (node (node (lf 13355901063) (lf 9664102416) (lf 13355901063) (lf 13355901063)) (lf 1080961229026328720) (lf 52232641470535) (lf 958563)) (node (node (lf 3556941829) (lf 16107044899) (lf 3556941829) (lf 3556941829)) (lf 140200551768223) (lf 121510733455517) (lf 1139548160517701820)) (node (node (lf 10551960982613844549646) (lf 138552827412566) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 12101532526851584983048) (lf 12987084341976316379168) (lf 3244331)) (node (lf 3288653861) (lf 16040845519) (lf 1941613) (lf 3318163))) (node (node (node (lf 79174032212100) (lf 10469531676) (lf 79174032212100) (lf 79174032212100)) (lf 170428463464486) (lf 9076798002144061472918) (lf 1859795)) (node (node (lf 117658348609670) (lf 16107044916) (lf 117658348609670) (lf 117658348609670)) (lf 1728707) (lf 53332690034775) (lf 70927023841393)) (node (node (lf 1318945) (lf 15772467302) (lf 1318945) (lf 1318945)) (lf 876621) (lf 59930162274341) (lf 3506487)) (node (lf 1925293) (lf 132505178595529) (lf 1135039063399416012) (lf 3539301))) (node (node (node (lf 96217938911367) (lf 13087522846) (lf 96217938911367) (lf 96217938911367)) (lf 16845856923) (lf 6376087635) (lf 2023641)) (node (node (lf 102815008792731) (lf 1597547) (lf 102815008792731) (lf 102815008792731)) (lf 117111747289221) (lf 105785658223678075989245982) (lf 3482023)) (node (lf 15100813471) (lf 6241787981) (lf 131407143297191) (lf 3408201)) (node (lf 15906349229) (lf 8855378520966094717072) (lf 132507192058063) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f124bcc30d0881 0x14ec4bdc7151026 0x30c25180e512fb 0x260634386cc92ff) (w 0x100c2214983855e 0x1aac323841e930b 0x1bfc40f879f130f 0x15a43ec87db0dfa)) (q (w 0x26262e082e90b36 0x262e15a82b903d5 0x1f5a4c6c6470d99 0x26463fd898f903a) (w 0x1c4438287a5088d 0x1b24cac0e91327 0x13a42234997872e 0x266e06182589333))) (q (q (w 0x115a4cec2430cde 0x1e924cfc6790a32 0x268e3be89a19052 0x193413149a5888e) (w 0x1c043f3875f0ae2 0x111c3d587ad0dfe 0x269e18685990366 0x1c444d4c8290ead)) (q (w 0x90c07282611357 0x260a4d7c0c3135b 0x206a4d8c4ef0dc2 0x26d63e189b3903a) (w 0x26e629d89b78d56 0x97a4ddc5cd094e 0x1cfc0eb82ad035a 0x26f600086ef0de2)))) (q (q (q (w 0x1b524dfc5e90d95 0xc024e0c6570cba 0x104421984350056 0x27164d087109387) (w 0x1544e3c0e90886 0x1b3432482609393 0x1c04416875f1397 0x27363d487ad0dfa)) (q (w 0x273e287850506f1 0x10d24e8c64f0885 0x9824e9c6b90cba 0x1a4c35c49d58486) (w 0x2766201842293af 0x209a4edc67908b5 0x277e40c89dd9052 0x116622c865708bd))) (q (q (w 0x1fea4f0c507063a 0x188c35589e39366 0x279e05d825893cb 0x27a647089d711c5) (w 0x27ae15982b703d5 0x27b6467847311a1 0x1e624f7c6930d79 0x1c824f8c7a51052)) (q (w 0x1e2a390c74f1026 0x20a43e049f3902e 0x10924fbc82713eb 0x201c32849f993e2) (w 0x14442a548078e0a 0xafc0f549fb82fe 0x19cc2d3868293fb 0x28064a2891113ff))))) (q (q (q (q (w 0x1eaa501c8130e9d 0x1d2a502c7e71002 0x192c2b24a079352 0x282e40e879a9413) (w 0x27d43d24a0d8f86 0x1f263e587c893eb 0x1e72507c32108b9 0x142c22d4a119026)) (q (w 0x285632386c89427 0xbe42194a178882 0x286e34986ba9433 0x19e428e832308bd) (w 0x2876414881888bf 0x95250fc75704bd 0x250212ac25d0c86 0x1fe212ec6710cea))) (q (q (w 0x288e3f08a219052 0x1e42391c7010e45 0x75c1b287430f7e 0xeac1d68a16944b) (w 0x10843208428875b 0x75c37c87448843 0x285e15d815a8e8b 0x7aa513c64d0ac9)) (q (w 0x134c21a4a298d2e 0xd641c5835a9457 0x28b640e874c86b3 0x28be26a85d70d81) (w 0x1e84518c7cb0ea5 0x28d6212825b1467 0x28de3ed88010f3d 0x14fa51cc565084a)))) (q (q (q (w 0xc8c22e4a3b941a 0x28ee51d8428947b 0x28d251fc7cb0f41 0x16fc3604a418cde) (w 0x291641487e09487 0x1a343664a478faa 0x292e52385709493 0x1092526c4c106f1)) (q (w 0x1d0c0eb4a4f8c9e 0x294626289ee8e87 0x18ca413ca21104d 0xe4c1bc4a21872a) (w 0x153c2a883b9090a 0x1064081849294a7 0x5fc2888a168207 0x285e4c684428833))) (q (q (w 0x21fe43c887f0029 0x6540de81e304a1 0x295e501881e94ab 0x12ac14786af04b2) (w 0x207a52cc6690176 0x295c3574a5b9026 0x1aba52fc25514bb 0x20743984a618956)) (q (w 0x12342904a638e9a 0x29960ad81530772 0xa3c2558a5d04ad 0x11cc3414a678cd2) (w 0x29ae339868294d3 0x29b61b289f30fe1 0x204c3d44a6f8bee 0x1104538c82d0f53)))))) (q (q (q (q (q (w 0x29d6409878094e7 0x29e61a08a778f8a 0x1a4c36a4a7b8a7a 0x1d6e409875a94fb) (w 0x1b3412f8a7f905a 0x2a0e40886ee9503 0x1cca542c0010e7e 0x734399c7fd1026)) (q (w 0x4541878c950f 0x26dc29b4a8386ca 0x2a262e384a7136f 0x206e37d881b0d5d) (w 0x14fc545c9b50d5d 0x2a3e1218256951b 0x158a548c8110f19 0x139c2204a938c8a))) (q (q (w 0x1e6c40e877e952b 0x4042608492952f 0x2a6e121825e9533 0xa6e14d82a303d5) (w 0x1592151c4d51499 0x1be437b4a4d8346 0x1be632585608def 0x1bec3cd87d7083e)) (q (w 0x198c248869e953b 0x56c052845314aa 0x14da229c04102b2 0x14ea54fc8310f92) (w 0x1eb2550c6fb0f86 0x2a963af8aa38f96 0x198a553c1a30399 0x31c2114aa98d2a)))) (q (q (q (w 0x7aa555c66f094a 0x1a5434b83790bba 0xa8c14d86c10d7a 0x114e0bc8452955b) (w 0x1b8427782af1501 0x26d429f4aaf8d0e 0x68c2cf85649563 0x2ad610a81bc9567)) (q (w 0x86c0de4ab78c6a 0x1b7255dc6d71573 0x1a0c2268abd9572 0x2b060ca81bc957f) (w 0x2b1610d8ac38082 0x2a8255dc6931575 0x21243a686e502e6 0x193c201825b127a))) (q (q (w 0x2a8606184a30cce 0x392563c24304b5 0x6f410a82cf02be 0x96414180c3032a) (w 0x1c0438987530486 0x108c3cd87a10df6 0x24a564c0c30cce 0x68c31c8aa102fa)) (q (w 0x24d40de821d042a 0x128c0ca8ac90806 0x2b2614182ce9543 0x206429d86af02be) (w 0x11043d287050f82 0x234c46f84030dca 0x85431c84a30cce 0xd242918aa1037a))))) (q (q (q (q (w 0x1a0c2268477069a 0x2b1436b86850d32 0x19cc18384dd0772 0x15ec02081950a52) (w 0x14fa1a6c41b0afe 0xd3455e4aa187aa 0x15fc02081950ce6 0x2b16545853a869b)) (q (w 0x2b2e31c81fd0c65 0x5a44cc89f50a75 0xcac1dc8abc959b 0xb74490868308e6) (w 0x1b52567c041032a 0x11343414ad1889a 0x2afc5674ad38dba 0x1a0a567c041032a))) (q (q (w 0xaec36e4ad588ce 0xb7419583b915af 0x2b66567843d0082 0x1eb422384dd15ad) (w 0x6ac132875f0e02 0x98c12188d095af 0x111c3d687010ebe 0x2b5c15286dd09ba)) (q (w 0x1a0c56c84730356 0x15ec2bf8acf060e 0x2a942234ad78ce6 0xee434c852295b3) (w 0x2b5c55c86dd0dae 0x14a43398acf087a 0x15fc2bd8041032a 0x18cc56585e4959f)))) (q (q (q (w 0xd2431c892c9597 0xd345674ad788e6 0x2b3e34d81ea869b 0x73c49a81a311a5) (w 0xd043c287010e6e 0x24f402c85a107aa 0xec456082150c72 0x2484239832b121e)) (q (w 0x1040d5830705ba 0x15ec33986830afe 0x16844d2834095b7 0x2b7618383d500b2) (w 0x111c56fcaa504c5 0x2b8e2738ae18486 0x1c0c3c34ae5860e 0x1642d087610682))) (q (q (w 0x90c48f826307aa 0xc1c572893108e6 0x238c2738adc95cb 0x237a56ecae513da) (w 0xec431c897515c6 0x85456e8ad70656 0x65418382dd037a 0x1c4a572c0410356)) (q (w 0x1f2c3c24ae79366 0xd04575c73715d3 0x1a0c2bf8ae495db 0x2b6e56d857b0ce6) (w 0x3ac38dc7030e35 0x2192577c82515cb 0x2abc52c888308a6 0x78c10e821b0486))))))) (q (q (q (q (q (q (w 0x1b8434381bd11a2 0x2b54226892b1262 0x654339868315b6 0x15f42bd80410356) (w 0x16fc31a44538d42 0xd342294adb844e 0x2bc61ed853c88a7 0x2bb62cf8aed039d)) (q (w 0x16fc2e0863511bd 0x2bd6174841e95e7 0x207a57bc0bd10b9 0x191c2114af99422) (w 0x1c0440f87a10d5e 0x2bee3a787530dfa 0x1bbe37886ef0001 0x2bea378c705143d))) (q (q (w 0x68c4ad4a1f8cce 0x1bf43ce842295f7 0x1abc12c881f0c9e 0x256a57ec667143e) (w 0x2504190891f05d2 0x1e8421484230806 0x2bec12d87530e02 0x10a606186670486)) (q (w 0xcea3d0ca550cc5 0x10a252ac421152e 0x10a6229834d0946 0x2ade0208195156d) (w 0x1aac2e08a951269 0x1c1437e87a5103e 0x199c21187990f3a 0x1e7634386e10946)))) (q (q (q (w 0x24d257dc5c11269 0x1d3c12d8aff8346 0x2bec355881f0dfa 0x128c333879d0806) (w 0x2a523cec6870dc2 0x2bee201842313e2 0x16fc55b879d1279 0x1d3c37e881f0d56)) (q (w 0xc841218aff04b6 0x199c57d857f0af6 0x128c3708687060e 0x1aac0af8aee8e9f) (w 0x85431a85bf059e 0x2ae4167479d8436 0x2ae63278422956f 0x2c063a6879b04b6))) (q (q (w 0x72c0af8227156d 0x72e0d5819501d6 0x2ade10d8215059d 0x218c4228181037a) (w 0x1cc40e5805300b2 0x65458086fb0e26 0xa3c14186670082 0x128c370868715fa)) (q (w 0x114c06184290e9e 0x25f64be80ea8397 0x1f1429f83d512ad 0x1e7407587150dfa) (w 0x57c251866700b2 0x68c48981bd156e 0x2bf4141874f0396 0x15fc2bd8041032a))))) (q (q (q (q (w 0x1b8422980c30946 0x17920e5c4290d0e 0x10a631a8639071e 0x158238ac59f067d) (w 0x744325822715e6 0x1e6c3eb8737083e 0x1dfc3c286fb0e02 0xba402c859f067e)) (q (w 0x128c33381ab11ae 0x15fc22981cb060e 0xa0c357474f8af6 0x20640de8ab70f3b) (w 0x21ec42e870502f2 0x2a5456680bd0f4a 0x234c20184e715f6 0x65418388cf0642))) (q (q (w 0x1b8425186670082 0x170448d47d78d0e 0x1d3c3eb4acd9226 0x72c47184530396) (w 0x14c07441cb869a 0x114e02c8714869b 0x1c5646782e911ad 0x1ce23a7c3850d55)) (q (w 0x1c0c3b047398e06 0xf542d083408faf 0x2b1a57dc05915e7 0x3fc0f54ac78186) (w 0x56c0ab885d043a 0x2c0e0ca815f02de 0x244a381c7030ea9 0x75a582c2f105d6)))) (q (q (q (w 0x29dc29f4a85950a 0x2c2650f8258960f 0x1cfc0eb4b0b8cce 0x2c36326825e8e7f) (w 0x2c3e3558af90845 0x206421186470d55 0x2c3a588c6670f32 0x2c4e33386490c9e)) (q (w 0x255a58ac6450ac1 0x1e341b24b178b3e 0x1ffe40087fe8f1b 0x14fc3158b198f8e) (w 0xba42cd83389637 0x1a4c5688682963b 0x18e2568c91f123a 0x238a58fc195156a))) (q (q (w 0xa8455b4b218186 0x57c0b78877155a 0x3aa556c971032a 0x1e0c37f87171642) (w 0x2ab402c859f067e 0xb744bb895b05d2 0x4042494aad860e 0x2c8e34c85171643)) (q (w 0x19cc5688abf1559 0x15fc2bd8041032a 0x1c4a556c3270642 0x3ac3a6c74d103a) (w 0x2b464c7877e957f 0x96a592c98f0e61 0x26ba593c66f0186 0x20043c14b29855e)))))) (q (q (q (q (q (w 0x2bda596c7171657 0x2a41284af78186 0x2cbe59680ea8153 0x2ca2598ca970849) (w 0xf6c4224b3382d2 0x1e6c2104b3587aa 0x2c0c43d4b378df6 0x6040ad4b0382d2)) (q (w 0x3ac2778af710f6 0x8b441f8b030a7a 0x1f1438b873703a2 0x1e1437e86ff0e02) (w 0x16457987810f06 0xf5437181ab0b42 0x1645978af28dfb 0xa8442b46ff8186))) (q (q (w 0x5bc0b48ab702b6 0x86c37e86ff02be 0x6f40ec81e5043a 0xc1c341844d08a2) (w 0x15ec02081950ce6 0x220237ec1cb155a 0x1bfe0af816902b6 0x1294075897b0a7d)) (q (w 0x2114431805307b6 0x22040ad817d02f2 0x87410d86ff1652 0x114446781bd0186) (w 0x1040ca8683089a 0x15ec33986fd0dc6 0x1bf60e58aad0642 0x2a4594815d1101)))) (q (q (q (w 0xde434a8663119e 0x85437f86350bae 0x6f40f1821d0436 0x11442258919032a) (w 0xb7448d8683089a 0x15fc2bd80410ce6 0x1bfe19383210afa 0x1cde382875704c5)) (q (w 0x2c0e07587838e22 0x224259cc2430186 0x2ce40af816902b6 0x222259cc05911be) (w 0x295417487151652 0x2adc57b815f00b2 0x57424a86b70546 0xc1c16e80a90926))) (q (q (w 0x86c10e81e503c6 0x1a540208195037a 0xa8e05e8a5482bb 0xde434a815d0cc5) (w 0x2c7c31a83c70bae 0xb7422684511672 0xc842bf81ab0ce6 0x86c10e81e5064e)) (q (w 0x1040ca81bd042a 0x72c55686fd0dfe 0x19cc341857b0afa 0x112c341415d8af6) (w 0x5762bd867302ba 0x2225ca0b0e25 0x10a2226c6eb0dd2 0x6540de81d9042a))))) (q (q (q (q (w 0x25b42bf857b0082 0xabc132421592e6 0x90c39b877c88a3 0x23842bec05915e6) (w 0xc8448e81ab060e 0x5760e5815d042a 0x85637d879b0845 0x1d2a35bc4a50845)) (q (w 0x2b1c22286e99342 0x1cd2375c66f0806 0x1bfe38b86fd9002 0x111239ac3070dd5) (w 0x100c3cdc0e5138a 0x2ab60d1895894ab 0x23840ae893f0e6a 0x2ce656f84448e6b))) (q (q (w 0x1c0c5934b3b8486 0x2cfe2018b3a967b 0x392567c5bd159d 0x2d0e2118b418896) (w 0x2c9a5a2c44b0845 0x1cd25a3c18b031e 0x2bfc58047358396 0x1b5a580c0c30cde)) (q (w 0x65455a4b498d26 0x2d2e2018a94956b 0x238a5a6c2a504c9 0x1d7c13282a51692) (w 0x2cec22287ad0e02 0x2aec4a04b4f8806 0x2aee0d58195169e 0x2d3e1508179156d)))) (q (q (q (w 0x2d3c57b86b710b9 0x98c157864310f6 0x1b8c3cc875f139a 0x1eb446f87050e02) (w 0x2d2c2738ae10f4a 0x39235bc1ab0806 0x5bc58086fb0e26 0x2ca237dc0c3094a)) (q (w 0x2d3c55b888502be 0x234c37d88670542 0x18e40ca81bd0d6e 0x11dc1a48abb156a) (w 0x106c0ae87350d06 0x1042948673060e 0xcaa0aec57f0af6 0x1d3412d434988e6))) (q (q (w 0x2b5c1d8832a8d6f 0x1bee16e86150c72 0x2b8453e84e712e9 0x2b5c46f832b0772) (w 0x10f437d830705ba 0x11cc49047018d06 0x1bec49e47058642 0x243a37dc6830e02)) (q (w 0x98a380c8d30afa 0x2b7438047358486 0xc1c23384730df6 0x2bb237dcb490d06) (w 0x2c7c1e389250346 0x243402c857d125a 0x23444988ae30e0a 0x6f410d8b490df6)))))))) (q (q (q (q (q (q (q (w 0x19cc1838683156a 0x15ec02081ab032a 0x10d22bec15d0afe 0x3aa37dc0af092a) (w 0x72c4974701817e 0x73a0aec57d02ba 0x24fa382c1a30b3e 0x3f409647a595c6)) (q (w 0x2aee02180928f5b 0x1aba56bc0670121 0x2b8e12c8add8c92 0x28c638c8a3104b1) (w 0x2bb622389f50a79 0x1c12580cb2d01d1 0x2af44bb4b1f80b2 0x23840ca81ab0f4a))) (q (q (w 0x19cc1dc83270396 0x15f42bf8041060e 0x1a0c56a83488397 0x2b943e6434985ba) (w 0x5740e583488afb 0x57633980410af6 0x19a4411875315c5 0x1e96414877c8397)) (q (w 0x24c045839107f5 0x2b8e414872e957b 0x40409647578eae 0xa3c0638b089697) (w 0x17043554b098cd2 0x2d4e207845a96a3 0x2d5613f827d0cc5 0x2d5e2e4828d0d59)))) (q (q (q (w 0x1ef25acc9f50a6d 0x13fc4f9c36513e6 0x1b24413862489ff 0x2d762f8822916b7) (w 0x11d44998ae111a9 0x13741dc86830656 0x6f410d8ad30dba 0xb7418381950356)) (q (w 0x281c12c41bd8082 0x15ec33981bc95a7 0x24c20dec15d0afe 0x11ac2388941167e) (w 0x253c471830714d6 0x15ec0ae81bd0356 0x15ee171843a837b 0x7322bfc73303a1))) (q (q (w 0x103c21b4ae18e72 0x2c262578b08967f 0x2bf25afc5bf0405 0x158a5b0c28f095e) (w 0x2d9612d8b638c9a 0x1dac40987550fb2 0x96a3aac825103e 0x158c2b4864d083a)) (q (w 0x20643a587d50d56 0x17042ce81a30cd2 0x18e41c7863496cf 0xc9c18f847696d3) (w 0x168402c81d096d7 0x2dbe325856c96db 0x12bc4ec4b71888a 0x17a43644b73817a))))) (q (q (q (q (w 0x2dde257842296eb 0x2de607880f31449 0x1b7c36488270c51 0x2df6409882c96f7) (w 0x1f625bfca970685 0x141c22b4a5b94b6 0x105428084569703 0x2e1620b845c9707)) (q (w 0x27c64c289f10845 0x2e1e02c80531089 0x1fa25b9c66716e5 0xa740f54b898f96) (w 0x144436c4b8b852e 0x2e3e1ec883e971b 0x1f825c8c66b0849 0x17042b786ad143a))) (q (q (w 0x28142224a1d8aaa 0x2e243c24b938ae6 0x28763328a1c8f0b 0x1842597cb2f0681) (w 0x2b4419f4b898776 0x17cc2fa8a2495a3 0x2e5e4d1833e972b 0x18945ccc8130ff9)) (q (w 0x1fe43144b9b8fca 0x2e6e5cd856e973b 0x1a1c2f486df1439 0x170436f8b9a973f) (w 0x260a5d0c5550bd2 0x19241334ba389ee 0x20b43ae86d1174b 0x1f943f388131002)))) (q (q (q (w 0x19343b08266974f 0x2e9c419856f0ed6 0x99e15784f71746 0x13243b0c3e70aa1) (w 0x1f6640987d8974f 0x67c3598a5b0ac5 0x25a25d4c6650b9e 0x15825d5c9190b52)) (q (w 0x16fc35d4a37946e 0x2df65be87e4975b 0x11025bdc68716f5 0x273c43d4baf8f56) (w 0x1f9a4e7c8cd11ba 0x1c5421247e79002 0x153a5d8c3310806 0xa445d44bb38a16))) (q (q (w 0xf84283854e9753 0x140425d854a976b 0x2b8e57187e0976f 0x2ee648685a91259) (w 0x1b42039c07316f1 0x17043564b798c92 0x2ef6183858a9777 0x1f6a5dfca33084d)) (q (w 0x125421d47db9002 0x1e065cc87809783 0x15c1ec83430c56 0x2f0e07f82809733) (w 0x2d4a538ca711309 0xb8c2b24b5388c6 0x24b42f48926978b 0x24f4186891a978f)))))) (q (q (q (q (q (w 0x13dc5388ba29793 0x2e8e01b858694e3 0x2f2e35589e30c55 0x162c5e6c65b0dad) (w 0xb8c1a14bcf8cee 0x2f4e1ec834297a3 0x25eac38f0aa1 0x19dc2c146f78dee)) (q (w 0x1a1c36f8bca97af 0x2f6628484589797 0x99e2f486df04cd 0x1b5a5edc0790125) (w 0x15542b74bdd8bce 0x2f8628489da97bf 0x1b525f1c5e90c49 0x15542b84be58a86))) (q (q (w 0x2b3c36b4be7861a 0x2584116884e97d3 0x211c116892c97d7 0xd401d808a97db) (w 0x246c11688448077 0x255c116884c97df 0x37c00580da97e3 0x1f843d2833e81b7)) (q (w 0x1e9619a842481bf 0x10d23f0c8130fc9 0xa640f547e5898a 0x31c5bb4813853e) (w 0x100c4f84bf38cde 0x66c031820293e3 0x1dac39540638b7e 0x1b643028ace8e57)))) (q (q (q (w 0xa9436c476b8dba 0x2fd6324868504c2 0xbd41b28a910edd 0x2fde2e085c71523) (w 0x1b624fec9fd0ed5 0xaf656781eb057a 0x1b6e36d86530db9 0x1b7648e82e912b1)) (q (w 0x9424cbc029132d 0x16f434f4251832e 0x184e2dc86128d3f 0x183a197c2dd065d) (w 0xb74196460f8b72 0x15661708558865b 0xc12195c2dd0655 0xb6c180430585b6))) (q (q (w 0xc0e16d83028603 0x18424f0c46913c1 0x16dc2ef46118b72 0x178e2db85e28bbf) (w 0x17922f0c5b70bc1 0x64c0d445e58b6e 0x6a633a8ad48327 0x2e22054c27d0151)) (q (w 0x16bc2ea427d8b72 0x174e2d785d28bab 0xbda2e8c5af0ba1 0xb4c17a42f785a6) (w 0xc5e16a831685eb 0xc6218dc2d50635 0x16c42fc431985aa 0xbce16982f28bf3))))) (q (q (q (q (w 0x17da2fdc5b10bf5 0x16cc2ab45f78b62 0x117e06b845e8aaf 0x2f9a563c66f158d) (w 0x19b45594ad58b22 0x2dde3338b769567 0x2d82529c2db14a5 0x19b43aa4b61818e)) (q (w 0x2e262c78ba08eab 0x270a5cfc58f173d 0x19944dd49c386ea 0x262633289889377) (w 0x2c3a1d6c4f50759 0x8b45cc4b0f8cce 0x2e862d78bf69733 0x28725cac5b11729))) (q (q (w 0x62c4de4a1d8b1e 0x1bd637a8000937b 0x2376c6ed0001 0x1c2c04d40018de6) (w 0x26e386809a8de7 0x75a385c73b03ad 0x1d040eb470d8e7a 0x9c63b1827083af)) (q (w 0xd9239dc78906c9 0x1e3c1b2473d8f16 0x1d8e3c883648e83 0xe221b2c79306c9) (w 0x1e5c1d743898f2a 0x1e263d88482875f 0x120a3c5c7b50905 0x1f3c2ab44838f66)))) (q (q (q (w 0x1e463e985568f1f 0x19422abc7d10aad 0x203c32847939012 0x1e5e40686508f2b) (w 0x1bca328c80b0ca1 0x20a41d746f39052 0xe2640e8388875f 0x1e4a3c4c81d0f11)) (q (w 0x20043844793903a 0x1c663e587188e13 0x26a394c7cb0e51 0x1f2c3c5409b8f96) (w 0x1c2e40a870a8f17 0x1bb239dc8150e75 0x205c38646ed902e 0x1cf640b873c8e1b))) (q (q (w 0x1dda3b7c8110edd 0x20443c747779022 0x63fa80008f1f 0x1d020ebc7f503ad) (w 0x1efc38f47418fea 0x1dc63df87708e3f 0x1bd23bcc7bf0ef1 0x1efc3b146f58f7e)) (q (w 0xdbe1b780148ec7 0x5216fc2df0029 0x226c00a42db85b6 0x1ece47f80148f63) (w 0x52168c2d10029 0xb8400a42dd85ba 0xda61b4801485c3 0x521bac3750029))))))) (q (q (q (q (q (q (w 0x239c00a47b591ee 0x1f2e47580148f7f 0x523e7c9070029 0x240c00a47d19216) (w 0x1fd647780148fa7 0x52400c8fb0029 0x233400a480991e6 0x203642180149017)) (q (w 0xde200ac8610029 0x227c1bc40138026 0x260048378901f 0x203a007c00f06f1) (w 0x6642ac4379917a 0x2a60cb80a88ab3 0x1eca0c4c1890f61 0x227416847b19176))) (q (q (w 0xb860cc82e085a3 0x155a3c8c1910f21 0x6443c745578322 0x1ece45987b48f1f) (w 0x1f2a3dac8a30f7d 0x23143e747bf914e 0x1f3e46487d08f97 0x1fd23e8c8c10fa5)) (q (w 0x22dc40047d39156 0x200645788088feb 0x2032404c8991015 0x216c00a480b907a) (w 0x20361b589c2802b 0x2e82407c5a11731 0x68c5b2481185a6 0x205e0d18568902b)))) (q (q (q (w 0x20760d18a2704ad 0x20a612382451509 0x19b4516898f1039 0x20f64c78562903b) (w 0x1c0c3ec8b6304ad 0x17043568825103e 0x210e33481a30b3a 0x982430c6651775)) (q (w 0x227e419889b8fae 0x22f6281850d001d 0x178c466c1ff0d79 0x10ec1ca865d11cf) (w 0x1314475c9d3086a 0x7cc1c28a2491df 0x23ce2b185650b5e 0x111c205830f0ddd))) (q (q (w 0x17a446c48f78886 0x239c35c48fb91be 0x4f4039813e91cf 0x2612039c13f00ea) (w 0x1ccc3154075939a 0x14c1ed81d311ff 0x1f6c2b14903845a 0x1914485c751120f)) (q (w 0x167442182571387 0x274e2e081a30cda 0x274a513c4d30d81 0x252421c8430c92) (w 0x1db417949d38402 0x158c32286aa96cb 0x2e66332898f1366 0x2a0e20384051505))))) (q (q (q (q (w 0xd0a5d0c0bd0841 0x2f451d4bbb87aa 0x112c2104a3b894a 0x2f45fbc0eb17cf) (w 0x2c1c1a14bf9894a 0x282c5278258960f 0x7f45144a4f945a 0x2c2a514c6c10d7a)) (q (w 0x2a1257ecafd0c92 0x1b620dac1af036a 0x8c40f54a858d26 0x6cc2b74b0b846e) (w 0x29225fdc5550bd2 0xf4c1b24a4989c2 0x170c3114bfd879a 0x300632e845c97ff))) (q (q (w 0x2f7a601c0b901d5 0x138c29d4c058366 0x6340c581cc89c7 0x145420a8a98980f) (w 0x1c6c4024a998d2a 0x1d8c3f785d49813 0x302e29684228bab 0x107a606c24b04c1)) (q (w 0x138429d4c0f892e 0x19e428e8a849823 0x305633c8a849827 0x392271c49709c5) (w 0xe642f14c17816a 0x193c1304c198d76 0x282c4d484231837 0x307607287130e22)))) (q (q (q (w 0x307e28e82bb1829 0x3042000c0010e1d 0x694179470f8936 0x15c2608c5610ac6) (w 0x13bc3674c218366 0xe6435e4c23855e 0x309e18e899e984b 0x189a614c4cf1431)) (q (w 0xba41a14c2b9812 0x6c41314c2d80b2 0x2400787ce985f 0x17404a4c3192e2) (w 0x16c5ed4c3380ca 0x30d615d82ce97b7 0x30de2aa85e90ad9 0x3a261cc3d30a7d))) (q (q (w 0x158c4584c3b808a 0x3a261ec18b0322 0x5e441d4c3f80b2 0x1cac09e4c418302) (w 0x1f5c4ee89ca9887 0x15824e5c7cd0f82 0xb6447a89050b82 0x128c29f4c4585a6)) (q (w 0xa4e3b28292988f 0x9ac15881d70ed1 0x1d9605784348563 0x1aaa3b4c2a5059d) (w 0x35c51e4c498b6a 0x312e34586ae947b 0x313616b82d3083d 0x174a627c1791869)))))) (q (q (q (q (q (w 0xe04628c73b0fda 0x3142629c5af03e6 0x27ac1674c518b5e 0x8bc385874698ab) (w 0x316600f856898af 0x316e33d832108ad 0x1dca2e9c1f30ba5 0xb4c00f82f30dee)) (q (w 0x103c232845a98bb 0x1d1e3a3822e98bf 0x318616a82d308a5 0x97a631c5b30ac5) (w 0x16bc6244c658412 0x6340c581ce9893 0x600080ca98cf 0x32e105820717bd))) (q (q (w 0x31a602680c101d5 0x108c21082ef1505 0xdf41794c6b989a 0x22540be8c5498db) (w 0x3156464897110aa 0x1582637c5fd0c71 0x1640e74c718aaa 0x31660d28c5898e7)) (q (w 0x1eec05a80b10969 0x1d063c687410dde 0x1b223ddc5d913d5 0x317263ac5b50b62) (w 0xe1c2b0441d883a 0x31de2fe86da870f 0xd0263cc5530ac5 0xe943644c7b80b2)))) (q (q (q (w 0x318a63ec4eb0a7a 0x7c43564c638b5e 0x2c543564c7f8b9e 0x32061e48340962b) (w 0xd0a641c05901d5 0x2a4c63f4c8587ae 0x740e74a938b9e 0x4c00787b2803b)) (q (w 0x1340e94c7f8012 0x11945074c87834a 0x7041314a0f881e 0x322e37e81d09913) (w 0x1aaa646c179021d 0x1fcc2fb455f8abe 0x324627586cc991f 0x324e21b839309b1))) (q (q (w 0x325603e83e50121 0xf942ff83270789 0x214a1e2c51b00fa 0xb7264bc83909a6) (w 0x8e41674c998026 0x326e15d81790ed6 0x1fbe3b187ef0ba1 0x18ea64ec7f70bed)) (q (w 0x1f4a3ddc2cf0f76 0x24ec0098009001e 0x29de53b8342993f 0x1da53cca790a7d) (w 0x2c041a140778e0e 0x32864c5876a8e0f 0xd0a651cae303a1 0x3a41eb87171656))))) (q (q (q (q (w 0x158c32286b2994b 0x7cc0f781f1194f 0x32a64d9898f0cca 0x2fa2655c7c90a71) (w 0x2fa611c82331316 0x6cc2b28b25039d 0x6cc0e74cad8aaa 0x32c652d8560995f)) (q (w 0x32ce11e817d059d 0x8f41fb817d0f75 0x30141d485708f77 0x32d60d985550b26) (w 0x316a65bc4950a71 0x1d0a62dc465081e 0x179c3644cb9855a 0x3a44d584509977))) (q (q (w 0x160410f81ea997b 0x176432d86970b0e 0x26c265fc6c10d7a 0x330e2288cc194fe) (w 0x10d421b83930601 0x13640bb808c998b 0x13661b8807d07ca 0x331e22b803f01b1)) (q (w 0x30ec60b8c690ddd 0x31a60048300982f 0x332621a84370726 0x17f436a865b0b05) (w 0x196c2c04ccb8b46 0x332c2fe815d0daa 0x1f5c3f54ccb8b46 0x13ac2708762999b)))) (q (q (q (w 0x3a44d58264999f 0x13ac270878c99a3 0x303e2028c0e99a7 0x1592378c6f10e5d) (w 0x62c0c88c67164a 0x25c40098c3098cf 0x24c428e88829863 0x103c233843499ab)) (q (w 0x242428e887c99af 0x336e37e81ce99b3 0x15540d98ca30ae1 0x1c640714cdd8b26) (w 0x168458b4cdf8ebe 0x1bfe37f80e8962f 0x14ea670c4950a75 0x8cc0f54ce38946))) (q (q (w 0x1b544b84ce58472 0x1aba673c5b90b7a 0x25ec29e4aef95de 0x14da675c0eb19d3) (w 0x170454e4a7794ee 0x3262676c66b0946 0x1f4264cc31d0646 0x33be4b48013001e)) (q (w 0xd72678cbfd0a7d 0x116217dc3eb05f6 0x146c22b43eb8642 0x2aa41bc4cf3863a) (w 0x2aa617082dd032e 0x161c2c0821f1581 0xbee02e82fa99eb 0x337267bca0d0841))))))))) (q (q (q (q (q (q (q (q (w 0x16ec2ac4cf9845a 0xd6c013835299f7 0x33fe182835299fb 0x108a680c2830d69) (w 0x183a681c53b141a 0x305453e8d058442 0x30966128a1a982b 0x2eb2663ccc713b5)) (q (w 0x33341324bad8506 0x2f7c0df86249a0f 0xb7a684c7ff0ac6 0x27dc3644d0b882e) (w 0x1a1c3644d0d8a76 0x175c26789d69a1f 0x8d403d80909a23 0x181415f86d69a27))) (q (q (w 0x345e33886829a2b 0x184268cc757039d 0x128c4c44d1b876a 0x321602a8c849313) (w 0x115a68ecc4d11d1 0xe541804d1f860e 0xc5e01883169a43 0xb54169833911c9)) (q (w 0x24c01180909a47 0x349e28984569a4b 0x160a694c5e70add 0x19c43618581037a) (w 0x34ae1dd832c837b 0x2416e4d2d8af2 0x10dc26184b7013a 0xcaa697c03f0866)))) (q (q (q (w 0x115601f83b908aa 0xb3a698c0a5021d 0x262c0f586db0432 0x14f2699c69b0b7a) (w 0x1ba69ac17307ae 0x8e04880930046 0x143c037c3dd0a9d 0x17a434389e49a6f)) (q (w 0x1a1c5ad4d398dbe 0xcba5adc5e90dbe 0x17f45f4432f8772 0x34b436a4d3b8cee) (w 0x34fe2e686b29a7b 0x110a5d1c0351745 0x27d42214d418c8e 0x15e430749f58a76))) (q (q (w 0xf6c3154d438776 0x116c1dc832c9a8b 0x19d420b845d1a8f 0x17ac185856c9a93) (w 0x35362f486ce9a97 0x2c663148b190a7d 0x353e226876d05e9 0x160a558cab10d69)) (q (w 0x2bd26a8c58102ba 0x26842214af58cd6 0x3556207845c9aa7 0x27ba5d0c2e91741) (w 0x1b226abc2a109a6 0x23dc3c64d598bde 0xc241d683ae9ab7 0xeb64ee89a10bde))))) (q (q (q (q (w 0x15c21d7ca050ad9 0xc841a94d5d940a 0x209c3114d5f88da 0x35863388a84904f) (w 0x2dc25e9c05517a5 0xd025b8c9a1148a 0x13143604d638efa 0x2df65be86ca9acb)) (q (w 0x158a37cc6f90849 0x27d26b3c5550b1e 0x126426f8d698812 0x35b61f9854e9ad7) (w 0x11fc2114d6f88d2 0x1544204d7188f6 0x35ce0af818301d2 0x23c4474805917f1))) (q (q (w 0x11b4235846711ca 0x217c43e845b02c2 0xb4c0818105014a 0x1224246848f0922) (w 0x318447a41038cea 0x10943cf8d759656 0x2394474866f0186 0xb4c16b846d08ce)) (q (w 0x5bc2a588f09aef 0x10943d1871b01ca 0x19bc05d82d305ae 0x10cc01584349af3) (w 0x217c6bc88e91af7 0x116c06c81430202 0x123c08182d11aee 0x232c33a8489091a)))) (q (q (q (w 0x2fe60b78bf88207 0x12945f3cbe701c9 0x4f26bcc0bd02de 0x13bc419872b055e) (w 0x5bc29f4d7d9362 0x360638d80e49aff 0x360e25186671899 0x3616141899d1195)) (q (w 0x361e42f810110f9 0x5bc6c4c0bb01c9 0x1af415088cb10be 0x1ebc38d84890922) (w 0x362e16a82d7088a 0xa9434386d91211 0x90c33482610f26 0x1e9c246849105b2))) (q (q (w 0xb5c22287af0fae 0x5bc6c34d8d85aa 0x36344654d8782d2 0x362e4768d8b120a) (w 0x30c47484710869 0x19bc2124d8d815e 0x57c2a5847111d2 0x23c44658d8d01ca)) (q (w 0x1e9c38d8a0b1b16 0xb5c16a84450f5e 0x1224246848f05a6 0x12942104d8b91da) (w 0x308447c4d8d817a 0xce41ea89010b46 0xb6416982d50b1a 0x362a6c7c7e71656)))))) (q (q (q (q (q (w 0xb542224d8b8206 0x90c4654d9185ae 0x35ea6cac2611b27 0x21f408282d10cfe) (w 0x1ebc3eb8d95055e 0x123c16b82d5088a 0x41633889090912 0x1094247c66f1195)) (q (w 0x19fe16982d7017a 0x40443e82af1b29 0x1f5c505867f10be 0x19fe6c887af0f4e) (w 0x313633384af1899 0x2424082867f11d1 0x40c4768d8b0ce2 0x41651982588207))) (q (q (w 0x19fe1f984690a8d 0x10ea6c5c44511d9 0x16026cac0cf05fa 0x365e33b8609063e) (w 0x366633b85fd0da9 0xb542248c430f5d 0x143436d4c4385ae 0x4c00482d09b37)) (q (w 0x9626cfc3e11b3b 0x19ec22e4da1818e 0x369615086c09b47 0x369e16c82d51841) (w 0x367a6d4c2a10d79 0x147c36d4d9f87da 0x134c35f4dab8c06 0x33fe67e8cfe9b5b)))) (q (q (q (w 0xb426d7c2a504c1 0x1eba6d8c09f019e 0x13a4621489b9136 0x36ce2d388f89887) (w 0x293616c82d31499 0x107c3cf87db11ea 0x163433782d305ae 0x2b8657087de9b6b)) (q (w 0xb6416b8685100d 0x36dc3cc84249b6f 0xb4c16b866f0186 0xa421c4db98486) (w 0x23a26ddcdb10266 0x5e46dd8dbd9b72 0x1af432e8697021e 0x23d26ddc2a105a2))) (q (q (w 0x1e8c3818b270346 0x23a433780c3084a 0x232c1218dbb09a6 0x36ee08182d305ae) (w 0x1f7a6dfc3e30a9d 0x370e12d8dc18e06 0xb6416981a30ace 0x1aec2df88f50cda)) (q (w 0x371e4e280e49b8b 0x232c12180bb1b89 0x217c086827704fe 0x11726ddc1031b76) (w 0x116a6e2c45b0772 0x1e6a6e4c67508ce 0x1e6e16b82d502de 0x23a46c88b370f4d))))) (q (q (q (q (w 0x2ec3cd88f1098a 0x29526e5c49505a6 0x23c447481690186 0x3f426684d310fa) (w 0x372e16a8dcb10be 0x23b433a8d771b89 0xe6400988cb1b96 0x2ac47e86bd0d76)) (q (w 0x16a468b4d77814a 0x96439081169b97 0x2ec6e384488e43 0xb5c16a88cb02de) (w 0x11c46de4dc789ce 0x37343f28dbc9b9b 0x1a4c4848dc711e2 0x11ac5094dc79196))) (q (q (w 0x37362678cd69427 0x146c0098db911d2 0x36e632988fd08b6 0x23b46dc84671b79) (w 0x2ac42f810b1b8e 0x27c34b88cb014a 0x36f62698cd69b73 0x1d643c9866f11d2)) (q (w 0x90c16c82d713aa 0x1ebc3eb89d49b8f 0x23b427b8dcf8892 0x3f443e82af1b8e) (w 0x1a4c48488cb1b72 0xb5c16a8d770d0a 0x2efc12c4d77813e 0xb4c16b866f018e)))) (q (q (q (w 0x36e639881d2977f 0x1e9a3f2c4710fc9 0x23a46c8866f149e 0xb4c3cd88f10fca) (w 0x12945df479b8176 0x373428d80128fcb 0x23c43f288e91b92 0x1e6c47686751426)) (q (w 0x217c08588cb0486 0x35dc14182770542 0x36ec04f80ab014a 0x1c823cdc10311fa) (w 0x90c334828f0176 0x10d41c984368e43 0x324e64984348fcb 0x3b4390c7211195))) (q (q (w 0x23c40b789050956 0x363c3284d7790be 0x36ee1df86d68ca3 0x98448482a50db2) (w 0x1e9c3c987d70d0e 0x111412186690f5e 0x134447680091196 0x10ec32b865d081e)) (q (w 0xb5c47e82d5086e 0x2cac6304dc785b2 0xb5c16a84450f56 0x1dfc4c78a4c98c3) (w 0x167c6e6c4531196 0x23d433282d305aa 0x374e193899e9ba3 0x371c17e8dd111c9))))))) (q (q (q (q (q (q (w 0x35dc1688db1120a 0x23b26e3c1030f36 0x11cc47a88e518c2 0x371e6e38c6188ce) (w 0x2fd26e8c5191b91 0x1f5c3c986851b76 0x310c3d787a7054a 0x19c46e888ed088a)) (q (w 0xb540b48d7d1212 0x19a412182d905ae 0x232c05580a501da 0x21f463087e50026) (w 0x36c46e380ab01fa 0x241408188fd1aee 0x369a5fac8f10f36 0x1e645228c618b32))) (q (q (w 0xc9c6c188e511f2 0x14644ed846108da 0x364c4034d778cea 0x36c66c187991afb) (w 0x1a1c33382d905ae 0x3626bbcd771212 0x29433a846d19e6 0x5344d8887c9b77)) (q (w 0x371e4cf84571212 0xb6416b86871af9 0x23e42ca856c9afb 0x179c30186091202) (w 0x52c6be89090db6 0xb6416a844f01b2 0x1e6452280a50cce 0x35dc6dd88e51b06)))) (q (q (q (w 0x23a43cd890511e2 0x52c36d444f97ea 0x37460528675198e 0xeec6e88d7d1211) (w 0x27742278dc708aa 0x35dc6dd8d830f32 0x2fd4474866711e2 0x113e33a879b120a)) (q (w 0x43a6bbc6871b61 0x1b6413d8db18576 0x105c32e86750a32 0x371e6c987929b77) (w 0x113c6dd8d771211 0x23c408182d905ae 0x24145fa88e90cce 0x2412227c8ed0f36))) (q (q (w 0x2a826bbc7991afa 0x36ee4808d7d8dca 0xcb44728ccb02de 0x276c230885f08da) (w 0x374633a80ab01fa 0x375613f827b0db1 0x16346224dd7821a 0x2394420846d05f6)) (q (w 0xfaa17dc3d507b6 0x163c47288f908da 0xb5447a8c45163a 0x1a0a1f5c9050cce) (w 0xbec1f54dd98cea 0x1e7c3ed8b2b0cce 0x27f21f5c9051b06 0x369a4fec8fd113a))))) (q (q (q (q (w 0x332c47c88f50b26 0x19d41f589011bb7 0x23c46c18799148a 0xb4400488e9120a) (w 0x1f0c25188fd1ba2 0x24144788d831416 0x2c2c16743eb91d2 0x14fc0b98841053a)) (q (w 0x376c48086e505f6 0x19d448288fd113a 0x1a143ce8d3285f7 0x241444e86e50db2) (w 0x27f4480479d8cea 0x19d408682fb0f3a 0xbec07f8dd685f7 0x50c0a582d10012))) (q (q (w 0x35dc48483eb014a 0x19d433384a311fa 0x1f6c3cc8a4511da 0x208c50587c30f3e) (w 0x24144788d83147e 0x19d46ea42d191d2 0x5a46658dba85f7 0x118423688e5065a)) (q (w 0x43c69880ab13b6 0x21f44d8890905f6 0x23b433a84a305a2 0x282c3e1879913ba) (w 0x23a448288f11b06 0xb466c282ce8157 0x604420808701d1 0x4f409d82a505a2)))) (q (q (q (w 0x1b944808ce501da 0x42c0b4853b0a72 0x1c6c25188fd113a 0x1f0c3d187030e56) (w 0x21e43e8d831416 0x15d2085cc451201 0x17f447c813b8366 0x5a429d86e51202)) (q (w 0x9fc13d86d70bce 0xb5443e8525010e 0x291433a84a305b2 0x360c50587c30f32) (w 0x21e26e890511e2 0x21c09a8d7719b1 0x199c4788d830156 0x113c476890511d2))) (q (q (w 0x21e3cd8bf50206 0x1e64055c9a11b21 0x2fd447480871b06 0x21e3cd890511e2) (w 0x3112168c8fd1b3d 0x1e4a17dc8f50cca 0x1f8c46582430cd2 0x369c34382d905ae)) (q (w 0x113e551879687d7 0x11043338dc70f4d 0x11ac23888ed11d2 0x1a1c16c82d705aa) (w 0x23e433985a30d06 0x15321f5c4dd07d6 0x347442f84951ae6 0x1e9c38d8a0b16e6)))))) (q (q (q (q (q (w 0x23a422286670f5e 0xb54235847111da 0x168c341457585ae 0x217a4fec6730f3b) (w 0x57c08c84950e42 0x466076854f0a8e 0x46423a857511c9 0x31122bac2d107d6)) (q (w 0x1c8633488070faa 0xb6416b88cb0486 0x24045fac9050d0e 0x40c043857519b3) (w 0x362a2bac79b120a 0x34c616b82d508d6 0x112616b82d50891 0x21f4699c2af13a9))) (q (q (w 0x1f5c22488ed0a16 0x19a43cb87951546 0x1a1c16c82d70486 0x35de4658d7389ba) (w 0x1e5a6c2c1850a99 0xb6416b82430cd2 0xb4408c4d8b8d0e 0x362e6c588ca9b3f)) (q (w 0x29ac47c4dbb9546 0x34c46cf89010b2e 0x15d42c68d771b76 0x21c3cd89050206) (w 0x40c68b89088207 0x364406189f88aeb 0x11ac23888ed11d2 0x42a4fcc2d305ae)))) (q (q (q (w 0x179c2b688f90bfa 0x98434282a50dae 0x1f5c4c787930fce 0xb543d787a70f56) (w 0x163433882d905ae 0x31145238da68217 0xb540858444988b 0x131c66b410b85ae)) (q (w 0x30c05d88e910be 0x68c6e14d31815e 0x34c447a8a4d949a 0x15d42c6810b11da) (w 0x232c121866913f2 0x40c484879b120a 0x36c436c4087810e 0x40e6ea865d082a))) (q (q (w 0x40c5f080d7198d 0x19d4043800b0a12 0xfc22d410388d6 0xf84007457588ae) (w 0x336447e811907da 0x163433a8575082a 0x336208cc90508d6 0x24142c6811907d6)) (q (w 0x40e04381031212 0x23946c18d8f0f3d 0x466233846d11d2 0xfae2518db51195) (w 0x28f42ac8b55021d 0x15d4246800b0b4e 0xbec480479b8cea 0x29146d388f90b46))))) (q (q (q (q (w 0xcfc3bf877d131e 0x103c3cd88e500b2 0x23c408c83eb11d2 0xb4c47e82d50206) (w 0x40e482858d010e 0x194208cc6df1305 0x90c33686630d0a 0x142c46580a911e2)) (q (w 0x23d42ac8b55021e 0x123400582d905ae 0x1e6c47286750aea 0x23f40438467081e) (w 0x15661ca85e287d7 0x9fc2698dad0866 0x43c08481dd04ee 0xca42d1845d029a))) (q (q (w 0x119c2ba848d07d6 0x19d4043800b081e 0xb546e641038206 0x23942c6866b05a6) (w 0x40c47488f50b4e 0x90c0618a4c8207 0x53647a866b1196 0x1f5c0d98d9304c5)) (q (w 0x16341f5cda70fd6 0x40e08188f90ca3 0x19d420784670ae9 0x2d56394875e8f37) (w 0x16040dd83bf0c21 0x167c47a41bb8b0e 0x19d4341846d11ca 0x33662368682998f)))) (q (q (q (w 0x11641d98415001d 0x11b41ad835908ba 0xd6601a803d0cea 0x34c633a846b0d05) (w 0x1a0c233814d11d1 0x40e33a8103198e 0x3a0a6c51101b5 0x1b6c244838d076a)) (q (w 0x50c0a5854b0a9e 0x21c47e814d01b6 0x20420c40db8206 0x5ec2a584cb001e) (w 0x375400588fd021a 0x5142a540818ce6 0x20424884890db2 0x6142a540818ce6))) (q (q (w 0x43c08384890287 0x21c0058dd50102 0x8fc16740818ce6 0x17f40c2855107de) (w 0x9dc13f827b0dae 0x42426581dd03c6 0x123428888bd021e 0x41e339800b11fa)) (q (w 0x21c08380db0101 0x15844c886228103 0x23942e0866507aa 0x1a0c2c685a711ea) (w 0x1b6c48285e70dca 0x240416c82d31ac2 0xaec06dc6731996 0x43c6c38c42820f)))))))) (q (q (q (q (q (q (q (w 0x36c08382a510fa 0x21c00580ed1baa 0x23c4339810311da 0x363c5d740db8102) (w 0xb5c16a85a711ca 0x23c406d84dd0d06 0x19cc08188ed0102 0x241434387208103)) (q (w 0x36e12182d905ae 0x77408684d31a39 0x125424483990bc6 0x95c14186bd0d76) (w 0x1f743818db7147e 0x68c55987df0faa 0xb6416988f50cda 0x168406d41078486))) (q (q (w 0x36e30a88cb020e 0x2402083c17b0a95 0x27fc47280db0f3a 0x21c00580811212) (w 0x14a423b40818ce6 0x23c44fc88ca810f 0x21e4748087091e 0x36e4658ab311e9)) (q (w 0x23c454a87a7131e 0xb54472808708e2 0x23b416c82d305ae 0x19bc0618424810f) (w 0x232c084c2d305ae 0x1e9c0a5ca0b021b 0x11cc4748d91029b 0x2402043c8ed010e)))) (q (q (q (w 0x1eac59585fd15f6 0x9de16a82d7088a 0x9ee36b865b0379 0x23944788d8f04ee) (w 0xa94474847308e2 0x1f5c50582610212 0x11143d787a70f56 0x21c48488cb0486)) (q (w 0x19cc47682d705aa 0x3a2040c1030102 0x341436c408780aa 0x106633882778daa) (w 0x311209dc5e90275 0x16a447a89010cca 0x2cea244c9050b1a 0xb5c16a88cb0366))) (q (q (w 0x23e408188ed091f 0x53422240818102 0x103c2328c288207 0x18be31782ce829b) (w 0x1c86329865d0ae9 0x1e7609e8b5504c1 0x1e4a4c8cbd50d81 0xf9c2a449f98486)) (q (w 0x12542638d1c9677 0x43608688e896ab 0x10d2168c00f05a1 0x3c6ce4baf8826) (w 0xf8447e82d097ab 0x2f5647e8bd485a3 0x2f52621c7d708a1 0x124a622c5010a0e))))) (q (q (q (q (w 0x1b6a663c5030d32 0x2efa682c3b3076a 0x132c482885f051e 0x1ae25dfc4950992) (w 0xe2c1c784330cba 0x27540298cde9a3b 0x242416589ee99bf 0x217c05d8cdf055e)) (q (w 0x5fc0c2884110fa 0x13242a8815f030e 0x23b4085868299bf 0x35cc48486710a12) (w 0x42e48286690486 0x2efe2618bbf11d1 0x337c5df810b0a8d 0x318447c410b8486))) (q (q (w 0x2efe2d485a311ca 0x1542085c10b1195 0x217a5aac18516aa 0x293451f8b550176) (w 0x90c559866d0fba 0x169c47288f51196 0xb641698da711f2 0x23e2526c58d148a)) (q (w 0x19c433989090276 0x1a0c09dc2d905aa 0x29365228a4d16ab 0x1f5c66fc1b304c5) (w 0x90c5aa8d738fd6 0x2d564658a6b11f2 0x35de3f587d704c5 0x337a328c65116a9)))) (q (q (q (w 0x361e3eb8d838486 0x23e42d380db11c9 0x29343ea8b550ca2 0x373a328c2d905a6) (w 0x2936484887d055e 0xb5c16a85030a0a 0x14345264b5589ba 0xb545aa8bd50a1e)) (q (w 0x311447684dd05ae 0x14c5814a4d9196 0x61c42f88410176 0x90c0af81850366) (w 0x23e4526854f1196 0x42c328890113fa 0x23a4151885e8217 0xb5424a84b70976))) (q (q (w 0x52c3bf42a385a6 0x42c1e3833b0297 0x194602c82d505a6 0x10446638d8b1211) (w 0xcec574865111d2 0xa8c04082d305aa 0xa8e08583c700b2 0x239219dc4150ae9)) (q (w 0x12246d942a38546 0xa8e35082a30d06 0xcf43bf898f05f5 0x239442085a100ae) (w 0xb441ee83e31202 0xf1c16982d517aa 0x42c15182fb8d42 0x24042cb8bf48547)))))) (q (q (q (q (q (w 0x282c626448987e6 0x12244728c610fc6 0x12dc25d88e910be 0x19cc249890911f2) (w 0x20432986570ce2 0xbec15186a10216 0x2bd447a42a38216 0x15c19e877f1416)) (q (w 0xf741f188e51082 0x131425c88e917aa 0xb4c16b82d5092a 0xbee341858d078e) (w 0x23e42c5865b11cd 0x29140e88c610356 0xcf43c3877d0e72 0x2394420822d00ae))) (q (q (w 0xf8c1da83b11202 0xb545ea82d107ba 0x1af2244c3c705a6 0x122434a86518596) (w 0x1a0c2c682fb0a96 0xbee15189050216 0x17a46308a230c4d 0x239442085a1045a)) (q (w 0xb441ee83e31202 0x1ae424985bf17aa 0x328a040c3c70102 0x16841168c6100ae) (w 0xf8c48088e51082 0x12e45ea82d107ba 0x242447c81b30102 0x194c32b86710ce6)))) (q (q (q (w 0x42c151890505f6 0x2f545aa88ca8103 0x20462283b311da 0xb4c06d40818216) (w 0xcf43bf898f05b2 0xb4c16a85a100ae 0x24041f388e5078e 0x2041f7884107da)) (q (w 0xb2c36040818216 0x23b408188e881b7 0xb54040846b08e2 0xfac47c408185ae) (w 0x2bea081c58d0b4e 0x23d455987dd15d2 0xb6416982d51196 0x204478810311ca))) (q (q (w 0x42e239810c8207 0x1f9c081813b0d06 0x36443d387ab1416 0x348c055877c821b) (w 0x43447283d50b42 0x2bea055c08111e2 0x11b447282d50296 0x1a0c474808111e2)) (q (w 0x2ac47686750352 0x268c69140818206 0x23941ea89790b2a 0xd642c340ab85ae) (w 0x169c190867519ea 0x348c3c2856c8207 0xb6416a85e90b2a 0x16a4341410d91ca))))) (q (q (q (q (w 0x19d404089010277 0x19cc47c414b88da 0x23b42d48683091e 0x42c04089010296) (w 0x23b46c887a71416 0x1a404a410b8296 0x36446ba87aa8297 0x39a151c10b11ca)) (q (w 0x30c08482d18896 0x23b40d488e91196 0x42c47280590546 0x163406f8bbe8213) (w 0xb4c16a80590212 0x42c47280811202 0x37e1ef86388103 0x14ea084c4dd0a79))) (q (q (w 0x105422d410b89d2 0xbee1f9835c8547 0x149219ec4c50865 0x142436a435986d6) (w 0x122602e835487d7 0xd4c67e83950609 0x149606180e4891f 0x1efa420c9d104c5)) (q (w 0x24ac00780090026 0x116c1948d0a90bf 0xc12476c67b08b2 0xcfa4d1c02b0862) (w 0x293656a830d0382 0x1622507c67b141d 0x2892559c5fd0cee 0x1a0a581c2a9055a)))) (q (q (q (w 0x1a1c4dc4b5588e2 0x2efe33386e10946 0x338a578c6e315e1 0x1b8c5504bf58dc2) (w 0x128c3438d0c988b 0x31862ca8d4a989b 0x328e05b80c90ded 0x331e1ee83e7001d)) (q (w 0x26844d489d104c1 0x7fc13981ea99fb 0x24b2685c6bd0d72 0x2ec061887309a6) (w 0x25a40048cee9a1b 0x348e050825099df 0x33ba6a5c1611b11 0x9626bac4d1097e))) (q (q (w 0x105469348299052 0xa3c5304d278cf2 0xa343574a618d0e 0x196c15086ba9b17) (w 0x28662618a189b1f 0x36463a18c2f0de9 0x183a6c9c1f70d69 0x95a6cec2230786)) (q (w 0x26cc516828d1b26 0x2bae57583429b27 0x1aaa53cc3d514f1 0x22c42e08c3d14b6) (w 0x367e174856494b7 0x231a6d3c1910316 0x28542214dad8d0e 0x36c62b288b0942b))))))) (q (q (q (q (q (q (w 0x15ba6d9c05301d5 0x36de3ae8db58fce 0x2400780130311 0x336633a8cd88313) (w 0x36ee0c7818d04c5 0x2d226e1c6410885 0x37362fe8dc78cee 0x373e2f384dd0db5)) (q (w 0x296a6e8ca7f0d95 0x2dd252dc8b10cca 0x20f43984dd589ba 0x262637289889baf) (w 0x376e34384e70d91 0x1b626eec4a313b1 0x34a436d4ddf8cee 0x37862fe84289a53))) (q (q (w 0xcaa6f1c16d01d5 0x6226f2c5830776 0x62645c84d1097e 0x11cc21b82e31b61) (w 0x31ca45cc1910316 0x2284639c18b031a 0x1d7437e86691172 0x63c0c6889704c6)) (q (w 0x22e62cf88b0831b 0x22c42c98a6b1169 0x22e4450858d08e6 0x100412d80af031a) (w 0x6440c5818f0f26 0x28b445288970cd2 0x5a4085418d931e 0x37e30180de8217)))) (q (q (q (w 0x231c6d8c4731a2d 0x22826f3c58d0d0e 0x31ca6f3cde71172 0x1a8c61e4de98dfa) (w 0x19a40c5818f04ae 0x1cba351cde7112e 0x263c3514c3d8e6e 0x636452818d145a)) (q (w 0x6360c687591b75 0x36ea351c5fd0379 0x62c5638de7940e 0x6360c68deb912e) (w 0x290a6f6c4750d05 0x8042f14a438506 0x128461c4def8736 0x2d1e5a388969be3))) (q (q (w 0x9526f9c4cd0d79 0x10d414180af1bce 0x2d5432986570d7a 0x225c0c58471098a) (w 0x6344618deb114a 0x37de26988589beb 0x96c14180bb0d7a 0x139c221864104ae)) (q (w 0x63c3298671118e 0x37ac45288970316 0x31ca463c18d1186 0x1a0c23988a11172) (w 0x28b437e8aa3118e 0x36ec3ac875d0ebe 0x37d44568deb114a 0x231e32e84389173))))) (q (q (q (q (w 0x1faa6fac0af0af5 0x37dc3604df98e06 0x95c2df80bb0506 0x28b44c7856304b6) (w 0x63c3368dbb0eb2 0x229444b81910316 0x16340c688c31bd6 0x204a0c6c8b11172)) (q (w 0xecc2a841918c0a 0xfcc23785509173 0xe843238a949b77 0x168c3514deb98fa) (w 0x369e2cf8da68d47 0x22c26f4cde90ea1 0x22a423688a11b4e 0x1d443ed866f031a))) (q (q (w 0x1a0c44b818b158e 0x37de0c688a90cea 0x1f7c39c858d18e5 0x22c42d488a11b4e) (w 0x369e44b866f1bee 0x96c17180af086d 0x1643368de918ce 0x16342d488b11142)) (q (w 0x229420784670352 0x225c0c5818f1b4e 0x31ca633c18d1152 0x2bae1ea805915d6) (w 0x22846138dad14b5 0x230c45686e515d6 0x12542698189098e 0x10dc21a885905c6)))) (q (q (q (w 0x22fc44b80af0176 0x22a4233840f18ce 0x22c20c4c58d031a 0x6a40c4825b0cda) (w 0x634454818b031e 0x18646024189912e 0x22c445a866d1ace 0x225c0c581a90b4e)) (q (w 0x319c45f818d1152 0x29146038c731142 0x1d443ed86fd0e96 0x167445841898312) (w 0x62663388bf0312 0x22920c5c4a315f9 0x6266f38189168e 0x26420c6c3f91765))) (q (q (w 0xa0c12b418f8992 0xa8451743f98e06 0x1cde39b874a90b3 0x1e3a2abc2d90aad) (w 0xb643c8478f85b2 0x1e461c989a285b3 0x332a44bc40f1b91 0x19cc6a848a18cee)) (q (w 0x22a61c68d1c914b 0x1b62456c6751425 0x12f440648b18ce2 0x22d62cb8bfa901b) (w 0x205a45fc58f186d 0x188462948178cda 0x26460058d489187 0x29824d1c6931849)))))) (q (q (q (q (q (w 0x1b846ed4a138cd2 0x293e3378a4e945f 0x175252dc59f1859 0x19ac54e45d58b5e) (w 0x2a7633c8c1494c3 0x28ea40ac66d1029 0x199458a4a3b82de 0x2c562c98cac95d7)) (q (w 0x1362549c1ef1525 0x13d41d644d986ce 0x161432a8588875b 0x16262c98c048b0b) (w 0x2a4a32ac6e11425 0xf2c1d64a138cca 0x2a4e04e8b84875b 0x2d1e24b84a106c9))) (q (q (w 0x15540d1866d0ac9 0xa1c1468c56970b 0x37bc0994bfb8312 0x732603c6c1180b) (w 0x164c06582110de2 0x30f2378c5890366 0x1e5260ac1b30486 0x1bd41798689080e)) (q (w 0xcd41c286190ba6 0x15942b188f30036 0x7340168d870fbe 0x1dc43f68c15039e) (w 0x20433687430e16 0x6cc2c98571196a 0x68c12186f10aaa 0x174e0c485890b62)))) (q (q (q (w 0x1036348840d0f29 0x1a2c1798a830f29 0xe143c68c510ede 0x10145b246f18312) (w 0x1a442068795089a 0x18640f985d30de2 0x15942b18335070a 0x2043368d870fbe)) (q (w 0x7342c485b1196a 0x164c2b881cf005a 0x10360c485550366 0x9ac39f8b950f1d) (w 0x260436481f90422 0x1e244188c490d56 0x1e9c55189b30f26 0x2041258099130a))) (q (q (w 0x2660c484030cce 0x26040fc826b1971 0x26cc4188c490d56 0x18660c487a71546) (w 0x1d8c241811501e9 0x1c2c3f685d10bde 0x1b240fc826b055a 0x1c7c62486ab1302)) (q (w 0x1ea430c89b31062 0x2644c287a71546 0x29c420186670102 0x2660c482e505d2) (w 0x108a08ac2d9100d 0x20643cc86af0132 0x26620186671aa6 0x26420f8d530f31))))) (q (q (q (q (w 0x96a04cc4030cce 0x2dfc20f42d9834e 0x186620182e90907 0x18ea348c1891a9d) (w 0x2292378c5d90476 0x29342b247718bfe 0x23ce1ca86c08f13 0x29364d489a11081)) (q (w 0x1592538c3f50aa1 0x2d96336825b1b82 0x271607289c51309 0x193c3578af916ed) (w 0x97a5bbc6670c92 0x15ba12fc26b04da 0x82c1048b0d961a 0x3096186856c8413))) (q (q (w 0x1a4c6ef4c2d8aaa 0x314e4aa8c7e986f 0x13f639e87bd09f9 0x15823dec30d0889) (w 0x192c32082e70b86 0x31ce6bb8ad498cf 0x1a441b2849d083d 0x98a63fc1890dee)) (q (w 0x13a44a04cad8496 0x139c44a4cb989de 0x110a65cccb9110a 0x285a665c5630c96) (w 0x215a68ec4f7055e 0x20e20b8c83b02e2 0x5ae0b8816502d6 0x5c61ed83d71235)))) (q (q (q (w 0x153245cc8b90a95 0x14da6a4c3ed0996 0x356223fc47d08fe 0x118c19e4d4f8c8e) (w 0x2e3615d8b8c9aa3 0x17526acc98f1029 0x35de311862903e6 0x369e019803708b1)) (q (w 0x158c1c285c51449 0x2e0a6d6c1890aca 0x12226e4c67b0642 0x13cc221448985fa) (w 0x377e3bd83189bb7 0x224cdc2451335 0x14ea6f3c3ef07c6 0x2e521bfc53d06fe))) (q (q (w 0x6240da4b958312 0x11360c4844c836b 0x2a0a376c1890dd9 0x62437b4a838312) (w 0x1bbe0c486ee8def 0x1d0a37ac1890de9 0x62403947438312 0x1d160c4874480e7)) (q (w 0x1c2a39fc1890e7d 0x624386470b8312 0x75e0c481d68e1b 0x31aa47bc18911ed) (w 0x6245124c6b8312 0x315e0c48c56944b 0x107260bc189182d 0x6243a0441d8312)))))))))) (q (w 0x60c480008e83 0xac262ec18918b9 0x6246ad42b18312 0x2c0e0c48b029ab7) (w 0x328a414c1891051 0x6246c84ca38312 0x364624285228313 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(14,10920940886889431367685),(17,515044718053547161499015979150),(29,6494006103054195196039),(49,6936768500364279586829),(55,8302034751047723458720),(57,389300641935232441916208542080817074249745),(58,4722938491705206939710),(59,14462598659849064669190),(64,67),(67,153936527097873),(76,2596462903820825592755167729197129),(77,15827675737901775355923),(84,1466523),(85,60450460408816211336028227),(101,13208337187768912715823),(109,139104060407969),(111,9408924972659309617328),(129,1053969321566068937),(130,12581201908815595192340),(131,8302034753247350349981),(132,12987512200983682351136),(133,12987084341976316436511),(134,7379269648765816537155),(138,1022661787384852826866206785586),(140,14093884498193834295327),(157,135256105222345),(161,1013431976714764445),(165,62871706577752443885592712),(166,1139528917520589001),(174,127006949040225),(181,711654512695975969),(184,1080973868241920017),(196,6287809440369762403201131292540932),(197,38690238350582458104586260),(198,72846082639510304825008273),(199,9335065929974206136480),(200,77078356138432824461467810),(201,1351812),(212,15571017941),(218,262474420603587145679784525828),(221,5152341178370962201361577613508743),(222,1148548762434330850),(229,129359785628248726321930260),(235,1806001728584532012),(260,108210298305266000442286118),(266,15385107025613780828180),(296,12483715218),(298,1387141674136010772),(302,16576921686),(303,170428396429350),(307,314474553079782138636379930655),(312,126941712344346214680379418),(315,77078245480486929828659406),(317,9408947493957659320510),(318,1144046262788087982),(329,14314948152665208881180),(333,9335106447525364908189),(337,9076798003793396162710),(344,38085074311364760144543774),(350,631423777607526361175199858847),(360,22884286472),(364,93091568209844249846513669),(365,887298196832829572),(366,896305396087570564),(367,950348591616016516),(368,124804368744580),(377,11953868503918762827780),(378,11953940561512800755716),(379,11953940565911115702276),(381,72846340934460285912645768),(384,112163609419908),(385,116561655931012),(386,116561924366468),(395,12027664488512367419431),(396,12027736546106405347334),(397,12027736550504854511622),(405,963883583378350214),(406,1035941177416278150),(407,1035950524204638342),(413,9076798003793396162695),(414,9335065929974743187652),(420,9076843036490463764614),(422,18790744081),(428,9371954918370355814558),(434,15053020595190753755202),(436,923326993851793540),(439,932334193106534532),(442,986377388634980484),(444,119860593524899),(447,12987084341976450572320),(451,881448370657337264750505599044),(452,126034501605920164077404172),(470,124826313813712612855767113),(471,12654961887705280823366),(482,8892371093253319286929),(501,9408965512754617917655),(508,15975731611937276313636),(518,886454532439467931273647128580),(524,9408965509455546138830),(526,28110329535436439895031814),(528,1531274456545656852),(532,76171219038350535755694252),(548,188022797295683),(549,2793753),(550,1751936540138848260),(551,12655015937497543360562),(552,170432825442335),(553,1477236208014245956),(554,122608969900183),(556,999917878962077846),(559,9408812373322373521543),(575,12987084341976249294928),(577,2353017033360195295243216618029064),(580,65289853509024612403519621),(583,71637415074311061538152646),(620,5111763974927156791759565879345288),(625,106390194929469434357874719),(638,2555846082366163931527589801771038),(639,2555846082063747991168796903096350),(658,153937332576288),(683,222108194734179),(684,131957301747884),(687,7707632599821125209434564791410725),(698,9076798002144061571207),(701,990910679572709445),(702,194065949949960),(703,1661885440325894152),(706,1071984270166769830),(708,196819964190821),(744,13429734148748914294828),(745,13208332683066888069164),(746,307042076661112988414421516332),(751,138554573168844),(752,138554573168812),(753,131957301805228),(754,138554371571884),(763,13503521126143398363182),(764,13503584177088541343790),(765,13503584176538181550126),(775,1080995317645164718),(776,1144046262788145326),(777,1144045712428351662),(780,2353017036080536666313911580565512),(791,8892407134143825543328),(808,139104999932065),(810,14020097521897922011165),(831,8892344075504718635209),(840,247610980104290664207699984388),(847,1144052860663316666),(849,140203907670242),(859,10367592616121956859924),(877,140203706269886),(878,1135017065582338117),(884,2810165),(885,391859901523468324),(886,1769950938648330244),(887,1787965337157812228),(888,9335137996364538290321),(889,15237379927543069704211),(890,1823994134176776196),(891,1842008532686258180),(892,7221379653189542463486212480466964),(893,972894631594008597),(894,3481897),(895,19931594760),(896,1261037034869424133),(897,3547445),(898,10920927395334150471688),(899,3837283095438514454536),(900,3481873),(901,1751958533056086060),(902,1769972931565568044),(903,106390195064580722116526109),(906,109956867596340),(908,3514649),(909,3547417),(911,3318043),(912,1130525566757953671),(913,3514653),(916,3514655),(917,3547423),(921,3023145),(922,20804182054),(923,20737048614),(924,3547433),(925,14352044320389790793794),(926,14499618272979467206722),(927,1783483730447679532),(928,20605184100368234123130393486312914948),(929,1819512527466643500),(930,1842030525603495980),(931,14315177831297999798288),(934,2531609),(935,940873120095352198416701169733),(938,115154169283443240294711316),(939,2548009),(941,3449143),(944,8302025743848334500000),(945,14942340130748496445506),(946,990910679573217301),(948,103365905481791),(949,77078097884006443725979810),(951,3252549),(952,8892375605650315141217),(955,3252551),(956,3318087),(960,3023177),(961,18858000422),(962,2941257),(964,487343506729513891958630558711936556015684),(965,129661795582611912733114394),(966,14610298737421724516418),(967,218259904036963),(968,14832672917),(969,15385134060406556999730),(970,15938536382617843548210),(971,15790962430028167135282),(973,122060220833927),(974,3468267136524231106586),(976,75566940541927564233556102),(978,841834288699143239014478413833),(980,3449175),(982,66497856775239681491239059),(984,80273342496875),(985,80273342496868),(986,900800198816596040),(989,5132046387553528812584053972918417),(990,1540287703248683081),(991,954843394345042004),(996,3514721),(997,1134987379439861884),(999,1143994578694602878),(1000,1080944183911415920),(1001,963850593599782998),(1003,3547447),(1004,3449189),(1005,3481957),(1008,3449191),(1010,972894631594926228),(1011,3481959),(1015,2271899778577775274351287710793772),(1018,1035908187637710950),(1023,3481969),(1024,1008886589873487968),(1027,15237560107816880586802),(1028,80273342496820),(1029,657604719426961424),(1030,1139531116745236680),(1031,4722875449006065483793),(1032,309519165997544756919897989124),(1033,1139539361270186146),(1034,107605761626497342771732500),(1035,13134568226422339960885),(1037,126035239624324992524320828),(1038,15385052987364913676341),(1043,115759370103550851404333136),(1044,419247152002633912475140212974032112369668),(1054,126034796825896133218549796),(1056,1540401503171960870),(1057,4722929494952251981877),(1068,139104395829405),(1071,981901280825409620),(1072,114852675792889672457035836),(1087,711649014467035166),(1099,122060220833942),(1101,23018848306),(1103,25703202866),(1104,1148550411634589793),(1106,1071984270166999137),(1108,1139529467276435661),(1110,1013428127752511638),(1112,140204511576254),(1114,1612358493171146853),(1116,1013430876934627488),(1118,9408893443614701092999),(1119,13208440776058035019846),(1121,37480722203630075017445425),(1123,1130524467044843668),(1126,1139548160584810669),(1139,1139548160786137292),(1141,9335133486168378351764),(1142,69823657410009289765077124),(1143,9335133488917157421204),(1145,1139531665762721980),(1147,119998505593084561551015940),(1149,1080990362929848372),(1151,89767464981835224367890480),(1153,38689795678274732819775505),(1155,128452648465125391567962148),(1157,93393799696301145501483044),(1212,12618036868861838114889),(1213,2892057),(1214,38689205319407377898962952),(1215,38690238350587407584632864),(1216,14093889002893778599998),(1217,14093889002893778599967),(1218,188022797295701),(1219,7708157487304587255850384449249348),(1220,37783101282034714451451940),(1221,1148546560659128482),(1222,14093889002891698135102),(1223,3416421),(1224,8486475169636828758163),(1225,154487692648518),(1226,423386198426517512),(1227,108313439240333),(1228,1540284404713701407),(1229,11363716813695129968693),(1230,169330495422517),(1231,9408812373322977894598),(1232,3383639),(1233,140204712763580),(1234,180875971715142),(1235,56631157776457),(1236,3383607),(1237,2547993),(1238,34088417493012),(1239,46733405364256),(1240,1720444885033295903),(1241,3416445),(1242,3121505),(1243,2596457951153752788647355769126992),(1244,2596457951153752788647355769126944),(1245,316950433490380778416003194912),(1246,421971238626495623837598853285389619216388),(1247,115457138711704186299146302),(1248,140203706269907),(1249,93394057986749173678776356),(1250,423386199433150484),(1251,423386199231823880),(1252,3468379744109852885009),(1253,1589841045729558590),(1254,1544805049455853630),(1255,1013432525395492894),(1256,188022797295667),(1257,71636529450430094686429320),(1258,20804255797),(1259,140204713017564),(1260,12544308438262644121620),(1261,9408839395470833500310),(1262,3383679),(1263,3137917),(1264,1013428127551529110),(1265,3121521),(1266,21270183535851543029125133690326450256),(1267,11363716799950764785693),(1268,1062970466795225140),(1269,1053947327709200543),(1270,119302649348148),(1271,140204712886460),(1272,4280068014048962846740),(1273,12950091770787864870978),(1274,38689205319407381590458400),(1275,3137889),(1276,15385134060406556999733),(1277,1148541614803320991),(1278,16175128792),(1279,15503917257),(1280,1008925070632681544),(1281,3449141),(1282,2941271),(1283,2548021),(1284,107598678058756989319151652),(1285,3416405),(1286,2892117),(1287,1040449725718405270),(1288,3449173),(1289,940942028977764200924332826669),(1290,115465033922674082192277591),(1291,115465033922674081118478398),(1292,8302007727800893153481),(1293,140204713017532),(1294,2596457951153642117193411770941478),(1295,93394242494713510052200468),(1296,8892402627796627202245),(1297,3023207),(1298,262470492037476332793191841836),(1299,1139540462392541341),(1300,76473192157747075364536482),(1301,9335025395928627650708),(1302,3416373),(1303,14093884498193632993367),(1304,10367592619970448998420),(1305,2793781),(1306,287227781813447336650000859156),(1307,103065206253218178899132484),(1308,2353017036080758018233946767392788),(1309,38689906309189132674957341),(1310,74356907868128918866485383),(1311,3514709),(1312,25692699239112873404039188),(1313,139102985756733),(1314,3383655),(1315,2941285),(1316,14093889002891899527230),(1317,13171443699621292458022),(1318,227055460081702),(1319,15384967400829514850324),(1320,1148557008301629628),(1321,70730462455180858096132256),(1322,391859901523296276),(1323,3121461),(1324,38690238463179045388828701),(1325,1477236208819634249),(1326,93394242494730004807254076),(1327,2596457951153752716569418014162964),(1328,126034501659974905484714052),(1329,2531625),(1330,5152286701149998147341654684778638),(1331,316950433490362739825284775965),(1332,135255501217993),(1333,15571149016),(1334,13540387581146570522690),(1335,2271904730338006202848682145497134),(1336,8302025743848065728657),(1337,1724930340168548422),(1338,3449161),(1339,2596405950115504701278193147478024),(1340,2596428235151942702909336152440840),(1341,2596405950115504647231149126713352),(1342,1148557009711120606),(1343,3137847),(1344,38690312250153691563573286),(1345,262468981064678267941168398340),(1346,1148557009710989502),(1347,1661885440325894180),(1348,2596457951153752811165353905881165),(1349,106692426510490925729022012),(1350,2596457951153752739105010149195808),(1351,1387172460931489828),(1352,2150183033198643116711202311913476),(1353,9076770979995400183955),(1354,12618144956902162448454),(1355,2793801),(1356,1139531116677685405),(1357,170428463489062),(1358,77078356133924276226678990),(1359,14130782474546442895440),(1360,106390195001530327400783904),(1361,3514711),(1362,2810167),(1363,10920940921526195453990),(1364,5132058759699407531524040141357188),(1365,12544222866021097578525),(1366,138546787033125),(1367,4686035998005317124127),(1368,2596457949340068861777887034310688),(1369,9408924972660920205478),(1370,11879637126),(1371,103365838430368),(1372,12544308438262509625364),(1373,7674638256168252850185),(1374,4868332964281059952614886513688712),(1375,169876694138888),(1376,11678310534),(1377,13356089511),(1378,2596457951153752739106110466129952),(1379,169330495365156),(1380,104465417109565),(1381,76171219038350535755956428),(1382,1080973870121197640),(1383,1148555905367113890),(1384,13171443683126738976776),(1385,11474397264393022095380),(1386,13208332683068834390054),(1387,62870636653085369849487502),(1388,170980367065158),(1389,1085498367650144305),(1390,114852675792886372512530483),(1391,23018749990),(1392,1607842244797448228),(1393,2941225),(1394,238046415061000),(1395,3121433),(1396,3514697),(1397,7708197101385844351988185782845500),(1398,38689205319404632341528608),(1399,2596457951153752716569416604745736),(1400,106390158108042180115562513),(1401,12101573072442572193800),(1402,12544240884268099321929),(1403,10469679125),(1404,3121493),(1405,1477242806694649926),(1406,38690238328064459967733780),(1407,117653515968549),(1408,22079078408),(1409,314468809833471633322033012780),(1410,109956867596293),(1411,2596405950115430860254854154289160),(1412,4722929479555867885597),(1413,1053944579265675409),(1414,108210298332288151586324518),(1415,316950433490412300864011780116),(1416,124524082349799007863873556),(1417,38690238400125903974064148),(1418,4280108551392136036360),(1419,16106987593),(1420,2596428236965589709276756016758816),(1421,2596428236361126799469441429405728),(1422,99136086627470547662479430),(1423,1333121019938250790),(1424,75566055071195379098968221),(1425,9408830389920510238877),(1426,2924841),(1427,1387155418031472676),(1428,572003885477265439),(1429,3481929),(1430,2695449),(1431,31435023117833409923285000),(1432,12138480064792407605268),(1433,572010484694687775),(1434,900799097895395409),(1435,1878051627853185044),(1436,391858252256002086),(1437,68010268698602297154412704),(1438,1950105371452784676),(1439,972895731307806868),(1440,22884384788),(1441,4280059003001081430036),(1442,10367592637564782788628),(1443,123314344747336099095494722),(1444,1148557009711120574),(1445,66499000599473590939918484),(1446,20805312550),(1447,1139506924200648861),(1448,940873120095352198418110652508),(1449,9076811516241478590614),(1450,135255501316309),(1451,940873120095352198418110259245),(1452,12655042948649678766160),(1453,314474553079800153585719427120),(1454,316951037953344634974104174639),(1455,6936768500367971418221),(1456,4722929499898980507677),(1457,107598678076773038303895588),(1458,257522057164172478927826354196),(1459,1020101282609616534361581723701),(1460,1085498367650930864),(1461,8523404687681584226503),(1462,1333127617007976486),(1463,13208364209916567248966),(1464,15237506058024617959494),(1465,1531292598621872157),(1466,115457138711704186299146334),(1467,316950432383504056055540981780),(1468,14093884489946221756467),(1469,314474553079809160784370073648),(1470,13245338775502938030142),(1471,12581147876616525348872),(1472,74357239914028594649227462),(1473,9076811514592278274246),(1474,13134550211474074665013),(1475,13422952457),(1476,38388006967746293204910118),(1477,1053946228331790493),(1478,1148555360443572383),(1479,648580474184736820),(1480,12544240880419607183380),(1481,33249297426088229769625638),(1482,314470321470415540720478142508),(1483,12654934849062871531528),(1484,1032480683002407281767987511332),(1485,2596428236965737314760591606677542),(1486,124524082295756912652320816),(1487,38388006967746293205008422),(1488,12544240884268099248157),(1489,9076843046387410083975),(1490,170432557203494),(1491,9335065929974206242976),(1492,309521885896220999690804895773),(1493,129208253546568),(1494,139104999022653),(1495,990910679572709523),(1496,102762974703728482190786580),(1497,8302007728900270194847),(1498,8892344072205848141984),(1499,8302021240249377882269),(1500,1049455268926750792),(1501,99136086640987943144554504),(1502,9076870067985174544455),(1503,38388006945224996063715360),(1504,972894630654935133),(1505,75564874335441879278280861),(1506,107601666485341776270606372),(1507,8855473099851636269140),(1508,8855401035659521876039),(1509,2576175539736601708340870654853168),(1510,1148553160883462334),(1511,9408911461310067622054),(1512,12101951378660031799304),(1513,12101573076290862874641),(1514,119860593524803),(1515,9408911461862038323366),(1516,9408852906269715513494),(1517,62871559003799854343397511),(1518,1148555360443285615),(1519,13208364209916567396390),(1520,9408852906269715611798),(1521,911162559226249511320073068592),(1522,77078245480485829981446353),(1523,414377899525931028),(1524,77078097884015242771832994),(1525,1080990364070625329),(1526,1080980468465827889),(1527,1080973871395962929),(1528,131951059828785),(1529,12544348966810663952413),(1530,106390158162085375644442656),(1531,3394583752916426981384),(1532,436895897662758920),(1533,309518863655278770685714219024),(1534,123314603042287727034376258),(1535,911162558709727164258098741325),(1536,9261373529272213880982),(1537,1261025489796005893),(1538,72544293924463971663061140),(1539,76473413518675958738165908),(1540,3023129),(1541,841834289141923650176471539732),(1542,20804255763),(1543,12544308441011691626564),(1544,59157217600375073434152276631864574024),(1545,1148557007630352543),(1546,19932176437),(1547,1788082989398769696),(1548,9335178533160103674028),(1549,20804427838),(1550,4280059002999739252756),(1551,140204712845471),(1552,1612345848116297798),(1553,14093889002892771991583),(1554,108202919607636519910301769),(1555,9408812373322977894601),(1556,9335025395928628043977),(1557,84931208287543697500405808),(1558,108202919607636520111628361),(1559,20804157447),(1560,1144034165945630846),(1561,62871559003799854209179781),(1562,1148521270884958367),(1563,1148557008704356542),(1564,106390195001530327400816672),(1565,18790744071),(1566,19931742246),(1567,18791079968),(1568,88521222373392),(1569,238052790550559),(1570,106390158108042179981680672),(1571,106390195055573522459525152),(1572,14020102025498824892508),(1573,114852675792886372512530491),(1574,316951038064011582569494257696),(1575,1148521270884950173),(1576,307042983687519092713074475052),(1577,119860593524836),(1578,76773726314028768258408464),(1579,33853833920188962826453008),(1580,107598678076773038303649797),(1581,1040453574143418569),(1582,25390246441303524251942918),(1583,9076798001594171465878),(1584,13208377720165357969481),(1585,13134604256868827963428),(1586,1396143375564267558),(1587,107598567378292547061915721),(1588,8634058124478226432197),(1589,56494542842846765292210624021519187972),(1590,11953868506667541897220),(1591,9408924972660920287408),(1592,107598678076773038438522948),(1593,3800484190580187217958),(1594,1720445434923409502),(1595,1148550411634589886),(1596,107602773289988398068310052),(1597,1477237857751474246),(1598,945892580209095124489345818656),(1599,254429624301692745535370697258088378467820620463783940),(1600,99135754568059523376398344),(1601,153936527097876),(1602,12101532540045925842961),(1603,1333122671084699653),(1604,170427658051593),(1605,1914087019458641928),(1606,8043618174189278814354),(1607,14610325770565971460142),(1608,115457138711704185225207870),(1609,623989487689483388551901184148),(1610,72845418376549429549342860),(1611,8154420226473410658320),(1612,579421832775745762476176982148),(1613,631423777865780785903043862685),(1614,15053047628335000698926),(1615,981902380337037398),(1616,77078097884013042943230114),(1617,15089819494550180372486),(1618,31435650307130816536387592),(1619,63145550647122476612680803369643114532),(1620,126035128849273411609174061),(1621,15827743316089871400992),(1622,20804059155),(1623,1333122671218819080),(1624,115154464449364470646194244),(1625,1085471976418697361),(1626,196819494412367),(1627,12987503176741796053024),(1628,1144031963700273247),(1629,14094388903002306986078),(1630,571978045544718344),(1631,42041825436218292447837640288003129506),(1632,1400689311489990687),(1633,572025878662660127),(1634,7969952822025300115588),(1635,8634089656273023344775),(1636,579421832812679787968514818196),(1637,7221384604949699605007312681099300),(1638,2941239),(1639,122408425186410819356295234),(1640,34087410860040),(1641,119688342092277903713206338),(1642,8228216247351033626654),(1643,120960709206164),(1644,15571017929),(1645,1914087018787536904),(1646,463926291654377480),(1647,20804591666),(1648,12987503193784427724832),(1649,106390195055573523063545888),(1650,1085496165540438178),(1651,135255702618238),(1652,10367646683509694267424),(1653,38689205319400780829196296),(1654,1032479775865302696979031826500),(1655,1080983771162443888),(1656,67797767510158001028691496528966598688),(1657,74356907868128919269482655),(1658,9076843046387410583686),(1659,1589821251701473300),(1660,4169428086950012788744),(1661,1884387),(1662,227055460081726),(1663,70125667485965818562945222),(1664,114854926309179113373270108),(1665,2596435660676447550407540109213716),(1666,140201759989950),(1667,24092590118),(1668,4739395698190430449550288770791777750896910434),(1669,76473782516625421978943650),(1670,9335133486711153532949),(1671,14093889002893778731102),(1672,1148557009375371469),(1673,72845455265533977341075596),(1674,9408965512754818834591),(1675,17114661080),(1676,1400676661267300360),(1677,1144046262788169902),(1678,14094852773763925860383),(1679,9076798002144061571143),(1680,130305551278212),(1681,12483715221),(1682,7674638256168252850309),(1683,1148538315999994054),(1684,886442145340542819275419435046),(1685,1076486768202145926),(1686,1076488417469587590),(1687,38884482953724090928020864300525830295),(1688,15571099863),(1689,170432825565215),(1690,12987084341976450539537),(1691,8302007724501753921695),(1692,2576175539736601708340871393149008),(1693,9408924973760431661218),(1694,631424986976117399559463297158),(1695,940872213290279993158461399100),(1696,188024743510103),(1697,1080995317846433966),(1698,911162558709718157058575302673),(1699,4990042280206309504225034221305990),(1700,8892344075503711551645),(1701,153935184912413),(1702,115457138711699237825658942),(1703,115457138711699237221589071),(1704,9335065929424987373764),(1705,227055460081746),(1706,9076770979996407218326),(1707,140204712829085),(1708,126041880375620437686001684),(1709,56826646987983072070380302455825514500),(1710,12654934865557425012774),(1711,8560329699926614810820),(1712,140204712902846),(1713,15200585535083281694728),(1714,1139540463198052540),(1715,107598678099293235598630948),(1716,38689205319407381858934816),(1717,4722929486155488092192),(1718,8892344075504450085024),(1719,8892344075504382976160),(1720,12544308439912179998740),(1721,24092926002),(1722,8855432568010047725680),(1723,4103511361706824297865518482581042586588905538),(1724,53332018757661),(1725,990910679573217413),(1726,106390084321065885143474208),(1727,12987084341976316379165),(1728,29058400276),(1729,20804591669),(1730,1013431976714698909),(1731,29058981941),(1732,153935184920605),(1733,940873120095352198416700973101),(1734,1531277205324726301),(1735,139104060465309),(1736,8265145769249180598430),(1737,1032480683002443303964715139117),(1738,8117540287063193264261),(1739,9408884439714182586569),(1740,1148555360108077278),(1741,1148548761964372158),(1742,131957436235919),(1743,881448370657337264749968695332),(1744,93091568137790504300855325),(1745,8523368657784919343254),(1746,139104060407965),(1747,999917878961578119),(1748,139104999932061),(1749,1148550410023714975),(1750,32519705027659348935003224510071125509804759826468),(1751,20805312562),(1752,140203303542985),(1753,153933775536145),(1754,15680227915793647288358),(1755,11474370266987869519910),(1756,1873554622812291080),(1757,8892344074404737130656),(1758,1139528917520195732),(1759,8302034751047723122833),(1760,2924853),(1761,188024340856919),(1762,9076770979996205965462),(1763,1148557009174192318),(1764,8523409192380991725769),(1765,140203907547337),(1766,1148557009375518910),(1767,140200484135007),(1768,11474451344426821075006),(1769,9408879927867479834831),(1770,115460643597584540124455015),(1771,89767022237457257977364516),(1772,15571026135),(1773,1540281106178916383),(1774,102763306875732796166021140),(1775,15053002574194771812358),(1776,631425591254564275236220829868),(1777,1261023839924658184),(1778,4990047236500344315685013342699654),(1779,8634089656273022886021),(1781,63477777053699895502483684445704020000),(1782,135255501316297),(1783,16108069005),(1784,106390195001530326931054624),(1785,1139548159779242141),(1786,990910679572062229),(1788,2941237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569906,get4 s2569906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0a6f4c3c70c75 0xc442b84df78dea 0x37f63388a7c9bf7 0x25926ffc3d50c51) (w 0x2712700c6710ce6 0x3c4004e03817a 0x38164a480130012 0xce2703c6f706c9)) (q (w 0x15ba704c3c90612 0x1f5c52282630c9a 0xab46e88a9a9c17 0x23ca6e8c1b70bea) (w 0x68c12d48f38726 0x6460c88b489c1b 0x383e0b3816d10ad 0x384606180bb10c9))) (q (q (w 0x384e10081ff0265 0x12ca568cad10ac1 0xb3a70ac73b0f6e 0x1e320ffc1ff03fa) (w 0x17da70bc4e509be 0xb94703420b8416 0x10ec01283549c33 0x68c4c44e1b85fa)) (q (w 0x196c33082809313 0x2ef60d58bbc8503 0x38762db85bd0d75 0x2db270fc1ab0b15) (w 0x16ec2dc8c7b177a 0x2ef60d181d296db 0x16e42c180410b01 0x1ddc18c4e218b76)))) (q (q (q (w 0x139c04c4e238f1a 0xaec2914e258d0e 0xddc1b9897119ce 0x38a60d98a9a9c4f) (w 0x992715cb950d95 0x1a1c4df4e2d8366 0x38be0b380e8937f 0x39a718c0c301cd)) (q (w 0x17245124e338e36 0x38de3268c249c6b 0x25c471cc6710dad 0x68c60a81cc9c77) (w 0x164c11388dd0366 0x7e42e94c1592aa 0x90c71482570552 0x1cbc52289a9145a))) (q (q (w 0x68c398898f0ac6 0x158a71ec5930aaa 0x1c646a54ae195c2 0x390671e81cc9c7f) (w 0x257a721c6e31c09 0x24aa722cc1513fe 0x15a424a80af0af6 0x263c5cc8815158e)) (q (w 0x17040e98731145a 0x25b433481a30dbe 0x89c1648e1d11ba 0x16e41628e3912e2) (w 0x29d45b6457b8b7a 0x18ac40287fd0e72 0x25a42c6857a96db 0xdb41bb8c530b46))))) (q (q (q (q (w 0x30544af805906e6 0x298c12b457b9232 0x19b40d1824303a6 0x15ee340857a9c8f) (w 0x15ec2c18e211569 0x257c33985bb0b72 0x11d4722457b982a 0x15ec2d388a51292)) (q (w 0x30544af85bb0b72 0x305633b86d68af7 0x2f42722c05303a1 0x1bdc6ef4bd180b2) (w 0x1e3e3c787929bbf 0xb72724c03d1581 0x1112725c02b013e 0x103c6a84c1b9836))) (q (q (w 0x2f165e284389aa3 0x39360fa81f90ac5 0x16e42de867907d5 0x68c3368e4087d7) (w 0xfea720c5930366 0x393e1b9836d06a2 0x1fda728c05903a5 0x17b45124e538e8a)) (q (w 0x2a9c5718bde9cab 0x19c416186d695c7 0x395e2de8e1d0b72 0x19cc2c18e211581) (w 0x291445a895f1c43 0x2ec0d182550e96 0xa8446e887112aa 0x18d44b485bb03ca)))) (q (q (q (w 0xa0c2db85b90af6 0x25b472b89711c3a 0x359c52385d29caf 0x16e47104a478346) (w 0x291a710c5bb03ca 0x1704421828d050e 0x29142c44a478cd2 0x2b8430d87d51cb3)) (q (w 0x17042aa8a471ace 0x6cc2cb89550346 0x23743348e2112be 0x15ec31a89691cae) (w 0x2e5230dc5b70b72 0xbb41a14e218932 0x26841d68a751ab6 0x23f42d68819103e))) (q (q (w 0xc243be8afa9caf 0xa341438a25075a 0x129c72b886111ba 0x139c5ae89b70932) (w 0x186c2c688fd0b5a 0xf5437285c10cca 0x2bea47ec0590d0e 0xc042194e57860e)) (q (w 0x29143ec8d089cb7 0x155440c881f1042 0x397627385369a13 0x17045b64e5f87aa) (w 0x246430a858d0b56 0x17142e18a2496db 0x2dc65b887109cc3 0x273444fc9d1113d)))))) (q (q (q (q (q (w 0x1aac57c8af49cc7 0x29ce5398b7495f3 0x20b432587e11849 0xc342f48b7514e6) (w 0x1640d98d18984b 0x163446e8e290346 0x168c4af8bab054a 0x346630d896912aa)) (q (w 0x1b5a732ca0704ad 0x186c33e89711a32 0x182733c5b90b7a 0x1b47278093068a) (w 0x4a421b808508ba 0x1400580a71926 0x198c05482511a46 0x5a44bf892b081e))) (q (q (w 0x7940ef89491c4e 0xddc1b9836d03d2 0x1374340857b0b76 0xb1c733861519ce) (w 0x25b415d888f11ba 0x25c436b82c31c3a 0x16e42de861b0cfa 0x2bc1718bc080db)) (q (w 0x170412d88171732 0x263c51686690346 0x26144958955014f 0x27543ac875f1546) (w 0x25b403683eb1276 0xb0c46e8e1d0486 0x339c26e86810b1a 0x19f44b886d7054a)))) (q (q (q (w 0x399c2dc85bd0c36 0x68c336825680db 0x6cc71e87048153 0x1640efc8dd0cda) (w 0x2eac2d1895f12aa 0x796036861b12d2 0x5bc3a987c91541 0xa0c24a887104ae)) (q (w 0x16f470e86b90542 0x68c12181e50b6e 0xc6a0f4c8dd0cda 0xd0431181b10752) (w 0x1cc43bf87fb0e0a 0x8a43a180a70ef2 0x23f4143828d1256 0x210c4c485c116da))) (q (q (w 0x1641ea81e912da 0x16b44af85a71232 0x186c33e86810b1a 0x237412181e500da) (w 0x1fac1fc8e1c83d3 0x1b452388b512da 0x237433681a30486 0x1d4c51f8ba086db)) (q (w 0x131443882571256 0x1ae41508283092a 0x90c2db85bd1c3a 0xdce46e866d0346) (w 0x26a40538b671255 0x186c340858d0eb2 0x1b434388dd0486 0x61416782a504c2))))) (q (q (q (q (w 0x210c141828f10e2 0x252448c837312da 0xdb44af81e90b4e 0x90c0f2861b0af6) (w 0x26a466f406d91ba 0x24ac4ce874b014f 0x387435c8283098a 0x237412185b70b7a)) (q (w 0x1b6036895483cb 0x7a60d1866d1cc9 0x16f468c81df1c75 0x168c4af8bab0b72) (w 0x16430d896912aa 0x332a0efc61b1756 0x16344aa81a30b82 0x263c3348ce709ba))) (q (q (w 0x27543af8aa30eb2 0x1b944a483eb1276 0x77c1618e1d12da 0x25c436b82a500da) (w 0x16e42de861b0cfa 0xdcc48c436d91ba 0x252430d85a712aa 0xdb436f896d0dc6)) (q (w 0x257a1b9c06d03be 0x25244b6837303ca 0x1b41b686e30dbe 0x139c223406d83be) (w 0x796122825683bf 0x1b221b6cbfb18ae 0x15221b9c4eb0be6 0xdde263850b08c6)))) (q (q (q (w 0x15921f5c70b0fd9 0xd0a1fcc1a505e2 0x6c4377454980b2 0x12645fe457b8e7e) (w 0x1ab22d6c53b0a7a 0x28922dbc68b050e 0xa9436d45b9879a 0x16f60bf82ce8b77)) (q (w 0x2dd230dc5f10e7d 0x7cc311467d8d0e 0xc3c37747798c52 0x21c62668da48fdb) (w 0x2dd4447c6450add 0x8442b748dd8bd2 0x128c35748fd841a 0x24ae1ea85369233))) (q (q (w 0x39a49dc2e91411 0xe1c20f4949808a 0xbbc20f438785de 0x381a4aacb4706ca) (w 0x6cc2c48cad0b62 0x25a602981d292bf 0x30da4b6c031039d 0x1a1436449718576)) (q (w 0x282631189669313 0x2a860bc8185110d 0xe9c00d83351521 0x26146b8844501ce) (w 0x100c21184250706 0xa540eb87669523 0x326c14e876a83af 0x1d9e0df8bde852b))))))) (q (q (q (q (q (q (w 0x725b3c3e719dd 0x16cc403401d802e 0xea43114b6d8b6a 0x6744de4bab8742) (w 0x83c31349bd8486 0x155a5e0c22903a2 0x8a439f4bfb8ec6 0x12743c64c378456)) (q (w 0xa1c0f24c9b895a 0x332e32486aa83cb 0x237c43d82bb1b99 0xb44b64ce791b2) (w 0xa2c12a496d888a 0x1b1408a4d19833a 0x45613182610366 0x1261878049067d))) (q (q (w 0x73a2b9c1b30ae5 0x32b437b80210036 0x262e036898a8d8b 0x294a0f5c06d03d5) (w 0x1b44f54a5380da 0x10a6036842893d7 0x2e2a14dc06d0535 0x1b45654b8b80da)) (q (w 0x204e03688129597 0x2215ec06d0579 0x1b4514400980da 0x2c2e0368b0a9453) (w 0x4a007c06d001d 0x1b445e401380da 0x1eee03687ba917b 0x2fa265fc06d197d)))) (q (q (q (w 0x1b46644be980da 0x32860368ca09993 0x3392634c06d18d1 0x1b46974ce580da) (w 0x34ee0368d3a9a5f 0x342a64cc06d1931 0x1b40814d0b80da 0x331e0368cc68207)) (q (w 0x37826f3c06d1bcd 0x1b40c84de180da 0x646124880680db 0x21ec471897111b1) (w 0x17ec114862a92e3 0x1a2c0c84e1d8c46 0x389e00488088323 0x13f2149c70b0525))) (q (q (w 0x13f65818a25054e 0x1f2a71dc2a1180d 0x3c3fa4e4f8026 0x21ca732c0090026) (w 0x196c36a4e6782f2 0x5f40bc88389cd3 0x39b62f386389cd7 0x215a737ca0b15e9)) (q (w 0x2a86550886902fe 0x4c738c00f1c4d 0x39d62aa85629ce7 0x393e004800f1c9d) (w 0x111273bc0c311a9 0x30c46b4e79861e 0x39f63fb85fa9cf7 0x7aa73fc5c10ad1))))) (q (q (q (q (w 0x4b40338e8181fe 0x148a741c29b0266 0x3a165428b49077e 0x52743c6050c71) (w 0x3a260048013001e 0x158a745c5ed0c51 0xbac70c4e8d8b7e 0x2d406086f69c33)) (q (w 0x3a462f886ca9d1f 0x263c5058555070d 0x14142878e72870f 0x3a560fb82569d27) (w 0x2b5274bcce5059d 0x161a502c7bd140a 0x9f42c14de59bca 0x3a6e55189849d33))) (q (q (w 0x2a8c3f3883111b9 0x18042c14e9d8f56 0x100c5a084249d3f 0x35766ae84449683) (w 0x282c38c8aa31521 0x358a750c7590ebe 0x38926b1c3ad0612 0x178c50d4e258946)) (q (w 0x283472f4ea39346 0x2c0c7154a0d95ea 0xf341898aec9c57 0x128c5a14ea589ca) (w 0x5a44fa4ea78cce 0x38d62e38e349d53 0x3aae25d84cb0025 0x22c251bca37083d)))) (q (q (q (w 0x3abe43d8ead8576 0x3822754c4e91d51 0x2172704c3ad0efa 0x83c3654eb18542) (w 0x39e41878b969d67 0x2e5e5cb84449cf3 0x29f275ac83d0e25 0x158275bc6090cee)) (q (w 0x1b7c4a546a58d4a 0xba451b4eb9929a 0xa743028428946f 0x13a47574ebb9716) (w 0x22f47134eaf89ba 0x22f626584bb1d56 0x389e25d8eab1ce1 0x38dc1304e718996))) (q (q (w 0x1ebc3d587d70fce 0x29f415285e70f7a 0x39ca3dec6711ac2 0x388a71bc4b90992) (w 0x261422284f5005a 0x100c38987a701ce 0x3afe2f385849d7b 0x2a42760c30f1c0d)) (q (w 0x1d4c4d08719147e 0x1dfc58e4a918e96 0x3b0e3a680e4963b 0x3b16256849d1449) (w 0x98c763c20d0561 0x1742765c9d51d93 0x2d644bc43eb87d6 0x179c51745d187aa)))))) (q (q (q (q (q (w 0xebe32283ae96b3 0x3b360b983db0a7d 0x2672767c3ed0aa1 0xfa431d4ed18506) (w 0x35b623a8d6c9da7 0x41a76acae50f45 0x1b8471241078a22 0x37a62df8de89c4b)) (q (w 0x3b5e18a83131c0d 0x2eea75fc3071d7d 0x226c4c24b319662 0x2cf659e87a29137) (w 0x3b660dc83151671 0x2d1a76dc32b0b15 0xafc5a44edd9946 0x4ca15fc6770c16))) (q (q (w 0xa945644edf8506 0x3b8e0fa81d69dc3 0x5bc5a14ee584d6 0x3ec0a04ee7894a) (w 0x50610a875881f7 0xc3453983af0881 0x1c4407242158bd2 0x29ce14d86bc875f)) (q (w 0x7d435e8b951311 0x20c44ce8ac70506 0x12843d78aa30e06 0x14d41548495092e) (w 0x271444d89f10886 0x30c337840309ce 0x1c0c76849898486 0x110c24a87af0d7a)))) (q (q (q (w 0x30c337840313e2 0x275429681409dd3 0x137436c82a5135e 0x100c34986711dd2) (w 0x22920a0c0c30cde 0x103265dc8311976 0x1d2c1788eeb948a 0x155471e825b16ca)) (q (w 0x3bb6121866f0346 0x110a4dec1a11379 0xba451a4adf95be 0x37ca51ac66f0346) (w 0xc3c59c4eef8542 0x89c5cd4ef18362 0x1ce47754b9b859e 0x68c2b187df0faa))) (q (q (w 0x27ba775c2430aaa 0x18c45f44ef38542 0x3bd626a85e28c63 0x204c4c5860b0dad) (w 0xa7c150886d10b6 0xefc5424ef78d26 0x283277cc6930dae 0x1e22506c6e30806)) (q (w 0x1eac4c78b2b0fce 0x2a5433585550f4e 0x100c46a88d70e2a 0x237a3c4c30d0662) (w 0x1e2450688d90b46 0x30da3c4c8d511ae 0x14d44f84a0d8dde 0x30c33784e7138a))))) (q (q (q (q (w 0xd360b9834c8a6b 0xb3c1528b7904c1 0x18e42f386011026 0xd3441f823d07ee) (w 0x2a8c3eb871b1062 0x139c44c89850f5e 0x2a8c65d4b798b4e 0x3ba44c2865b0d0a)) (q (w 0x3bee29a8cbb89ce 0x237a77ec5a716f2 0x3bee2d38efd1df6 0x28a265dc6e31975) (w 0x8c411b86971832 0x217260cc2cf1616 0x30641508af71dce 0x20fc44c88d70cd6))) (q (q (w 0x1ebc152871b069a 0x1b8c65d898500ea 0x139c2018efb0c2a 0xd3441f4cbb8b4e) (w 0x1ebc0c0871b1df7 0x57c701898510ba 0x3bf606189c49c07 0x139c65d815f1c06)) (q (w 0x1b8c29a88de9977 0x39c0e08ac69dff 0x2b7c3d7871b0e06 0x30c2018243130a) (w 0x2cc47478b469e03 0x1e24704866b1cf2 0x233c38a88d700b2 0x20477f8f0111be)))) (q (q (q (w 0x32ec23b86830b46 0x14a4201843d0836 0x2c2c167478989ce 0x213c45b82a11663) (w 0x262434b82a510da 0x1d4773815f02e6 0x14d44e280811dd2 0x30c33784e70806)) (q (w 0x26260b98db28a6b 0x1a0c23b83f70c75 0x32ee3c48534968f 0x15bc11e83f71cd9) (w 0x233c1a685a9107e 0x2b7c4d387110c9a 0x1eac3f381b3149a 0x36ce20188d9130a))) (q (q (w 0x26143268db50f55 0x236447d81b315be 0x139c6d98db58806 0x1e263c48cbb1c13) (w 0x32ee51a864d1471 0x28fc75e82ef0849 0x39b65638753145a 0x3a8451681a3158d)) (q (w 0x19bc4ea8e798eb2 0x28d47364ebd8186 0x30c33784030346 0x7040734a358486) (w 0x2b7c3d78ac70e36 0x100c12189851522 0x1c42736c0c30cde 0x7043a280e7022a)))))))) (q (q (q (q (q (q (q (w 0xab41318ac7033a 0x3af47508a910552 0x30c33784030486 0x37b62d38dec822b) (w 0x19bc0d182e91975 0x39b608a8e6c9977 0x13c408a8eed1469 0x45604080c31e02)) (q (w 0x235270cc2d31c31 0xfe476b4ee79bda 0x1f5c4c78387195a 0x19ac2aa87eb0fc6) (w 0x6cc2c48b9309e2 0x236447d8db511ae 0x235423a86830b52 0x20408a84031dce))) (q (q (w 0x2e4e55b8e9e870f 0x1a5c6038e1303d6 0x13340c288710cb6 0x226457b82a11be6) (w 0x301a438c0af0d02 0xa842668db5830a 0x21c434185a315ee 0xb445d84871815e)) (q (w 0x2ec633588cf00b2 0x2812438c87111ae 0x281646c88cf0366 0x235443888d70806) (w 0xe1e3c48115070e 0x14d61c386730a69 0x6cc4f8864315bd 0x19cc70447898806)))) (q (q (q (w 0x271229ac535070e 0x153a704c4f702c2 0x2d0c1ee84dd02be 0x125471b8af70f12) (w 0x11d420186bd1be6 0x34dc71b854a8f13 0x5fc23a8ba71d26 0x3824774c87b1be7)) (q (w 0x1e241508af710ba 0x236446b866b140a 0x19cc329840311aa 0x13dc157889a8f13) (w 0x14d43c483869137 0x302c2924115822a 0x2b1c3a98719147e 0x3c040a0895b0346))) (q (q (w 0x506061866f0806 0x1e7c38187db1029 0x4540a043878f46 0x1e2634988e28a6b) (w 0x21ec30a82bb1831 0x274a502c89919ce 0xb144c58043078e 0x5a474280e90a72)) (q (w 0xd3441f8a05026a 0x1ebc4d0871b0f82 0x2bdc70184430982 0x10f44718eaf1132) (w 0x125435d85290806 0x15ac4e9c7890d7a 0x7fc3eb8b4c940b 0x36cc2218ea30f5e))))) (q (q (q (q (w 0x238c75781b31c06 0x1e2435d840313a6 0x1e2608a8535140a 0x1e263c482a115ed) (w 0x3abc46b866b13e1 0x1a4c4f7849513a7 0x217425289d29817 0x238c3498c0b0542)) (q (w 0x14d629a81150f12 0x14d4338814111c5 0x337c4b24535822a 0x247c3a58ded1352) (w 0x256c0d18cbb158e 0x3c0426e8a85129e 0xa9412180c30806 0x14d408a80811d7a))) (q (q (w 0x291418a895e8f13 0xbbc17888d91352 0x3b9c38883a709e6 0x39452a89c51682) (w 0x217457b81611762 0x2e34335887b1dde 0x1a4c04088d511ae 0x14d408a84f391c6)) (q (w 0x39e413147898f12 0x238c4afc66f0486 0x6cc7778877017a 0x19c47008909129e) (w 0x14d408a87890ca6 0x14d61c38422822b 0x20523c4c5e71149 0x257a40ac2551486)))) (q (q (q (w 0x3224563495f8186 0x1c443a5875901ce 0x16d41218b6d0f26 0x100c061866f0b66) (w 0x45608a89d391b6 0x27e646d866f13f1 0x161252ac17f0a95 0x26f412d4b418bfe)) (q (w 0x32262738f009763 0x167446c8b7911bd 0x235c2738e030b26 0x10f420d868308ee) (w 0x454644858d0a52 0x32262ec898a96f3 0x28120a0cb790281 0x236447180bd1dee))) (q (q (w 0x5bc77b8c0a940b 0x1a4c7578a05138a 0x164c46b49c591c6 0x4545bc8141138a) (w 0x2b1c2ae84248283 0x1ebc3d387031416 0x30c3378403130a 0x15742788a348abb)) (q (w 0x21c24e2c0810abb 0x21c646a88d908ea 0x21c44e280811cd9 0x4542c681410d06) (w 0x235423a88ce90e3 0x164c04085991cda 0x16340a0868310e2 0x1d340734871822a)))))) (q (q (q (q (q (w 0x68c0e38ac7138b 0x20427980c312be 0x50643881150282 0x257c54881c3158d) (w 0x2040e1c0c30cde 0x50446b81150282 0x38042ae88d88283 0x5040408673022a)) (q (w 0x235a0a0c1150b26 0x4540a080810386 0x322450d411593a6 0x70e2ff86388283) (w 0x226a279c1b115bd 0x64c101455d8486 0x3734644863490e3 0x18d24afcd3b0bfa))) (q (q (w 0x182c6e349d38bce 0x28d63e18536940b 0x1bf43f383f90819 0x19ac3ac875d131e) (w 0x2a4612181a30aaa 0x2de652289dd11b9 0x2812605ce990b0d 0x2816409829f1316)) (q (w 0x190c31f8db704c5 0x32264f58e968c7f 0x4c004800f0f69 0x339e30088129977) (w 0x70a5a0c31f1681 0x175c31d41c387be 0x1dc632d87709b67 0x7aa6dbc4c10d79)))) (q (q (q (w 0x229430085ff06f2 0x176432d86950d2e 0x17fc6184dc78bae 0x17640f54e038bfa) (w 0x39d62c98e749cdb 0x1afe34a84c10d7d 0xe1a73cc1ab1d7d 0x164c7764e978b3a)) (q (w 0x3af63fd86249d33 0x151a75fc6731bd9 0x25b2776c3dd0a1e 0x35324b6c7310f4e) (w 0x110a77fce2914fe 0x145c7324f03954a 0x1ae41c788e69e0b 0x7ac2ee86c0871f))) (q (q (w 0x120407c4f078536 0xeb42f78b9c8903 0x17ac72a4b9d8796 0x3c260ce82569cab) (w 0x3b6a785c6091381 0x1fe041807f0446 0x2d026e4c4691b91 0xe0c20e4b418b4a)) (q (w 0x2e162c98b84883b 0x19f2633c59b18cd 0x5ec1bb467d8dbe 0x2a0e16b8a8286ef) (w 0x376a6c5c6691b15 0x19b416c4ddb8812 0xb4e169869085b3 0x397a348c66f1335))))) (q (q (q (q (w 0xb546ef499b8dc6 0xfe633583f89bbf 0x39fa5abc66916ad 0x19945a84e5f8cca) (w 0x39fe2d08bd296a3 0x364a6e3c5a31b8d 0x19ac30c4d938cd2 0x2dde2578b768c33)) (q (w 0x3b9a711c2d51c45 0x16bc71a4edb8ce6 0x39862d78e609c6b 0x395216ac2d51dad) (w 0x87403f4e558b62 0x8763708c4c80ff 0x82204cc6870131 0x19ac51c4209836e))) (q (q (w 0x2b8e2c98ae29473 0x309214ac2bb0529 0x164c7754c258b2a 0x8562ca8214989b) (w 0x31aa6b1c3cb1ac5 0x68c2064c6b8cd6 0x34262cb8d08881b 0x36b2039c16300e5)) (q (w 0x2a0c63f416398c6 0x16462c88c2c98ff 0x38f24dfc6df137d 0x2f47044c2d8cda) (w 0x2a462c98a909b5b 0x3aea626c66d1899 0x199c63f4e098542 0x38f602c80e698ff)))) (q (q (q (w 0x377a5c8c2e91721 0x16644b04ebb8742 0x1a5c7364ed78b42 0xa6c736c6bd0d82) (w 0x291437e840c9dcf 0x17bc2f48dde9dd7 0x3c3e0d88dde9e1b 0x17ea788cccd0ae1)) (q (w 0x68412d4f139ca6 0x2d0455a81c29e2b 0x14340374f178b4a 0xc78b80089e33) (w 0x3c5c01a83569e37 0x3c6c1828b6b1682 0x193459c403587be 0x341c45a43579aba))) (q (q (w 0x179c2c44b418366 0x13dc78184509a0f 0x3bbe3498eee9abb 0x3c0e25c85050a95) (w 0x66446485fd17ad 0x241704bd7832a 0x1af278bc00f0026 0x140c6774f1b8cb6)) (q (w 0x3c7e2cf88d69e3b 0x3c864868b551221 0x68c516898f1029 0x91c761825a902b) (w 0x264e4c980e49e47 0x3c326acca2d1ab1 0x111c2218a150816 0x16746ac8ebc9e1b))))))) (q (q (q (q (q (q (w 0x3c9675f89229d7b 0x28aa793c69511cd 0x2e4a794c0cd0826 0x13a44b84b939e36) (w 0x3c924b8c4dd09ce 0x3cae33985a714d2 0x3692796c97b01c9 0x28144f74f2f89a6)) (q (w 0x1641ea8cea9e63 0xb3c1188a2899d7 0x3cce02c857c9453 0x233634988cd13ad) (w 0xa847738233059d 0x3cde1d48dde9e6b 0x4ca538c46f14e1 0x377a79cc065019e))) (q (q (w 0x132442f4f3b874e 0x85c0f54f3d8972 0x3d066e386bc9e7f 0x3d0e25e84cf1d11) (w 0x13344324f4589a6 0xa2c3a14f47898a 0x319c3c64f49850a 0x319e22188f70812)) (q (w 0x3d2e4d084e7075a 0x9627a6c38b0601 0x39e450a4f4f848a 0x1eb273cc1df149a) (w 0x277473c47ad819a 0x1b3273cc4e71342 0x5627a8c7d71066 0xed41d982251d02)))) (q (q (q (w 0x38363368e0c9d03 0x110c320840b1761 0x6c404084e70552 0x314a5d8c24304c6) (w 0x3c0c2a888b91152 0x163440a888902fe 0x19cc23884c516aa 0x3d5670689249ea7)) (q (w 0x28b408a8d1d1ea6 0x1c444ee89a10e26 0x22cc7984f538486 0x3cf27abc4c512b6) (w 0x229c4988f311df2 0xa947a98e0d1eae 0x1c4451689a913aa 0x19cc12181150e26))) (q (q (w 0x1e9c4158f0c9ea7 0x152c40a891f09ba 0x1314489891b1e62 0x1342c685a308e2) (w 0x228c790890d1292 0x39c0728e3d02be 0x14a433981151ea6 0x31d45d84f0d9d7e)) (q (w 0x23dc39f4f2189ce 0x9ac0ce81a112a6 0x110c320825904b6 0x3c844ad8d6109ba) (w 0x98c152820d1286 0x26844ee8e0d13aa 0x1c4c3888a2d1352 0x3c3412180811c7a))))) (q (q (q (q (w 0x3d5e2d38a689ea7 0x3d5a7accf2b1221 0x8040454f5b8ce6 0xb143da89eb00f2) (w 0x3cbc3d68a291e72 0x218c44082a109a6 0x10c7ad88a3170e 0x39e43a58f548f5b)) (q (w 0x5a43d6890d0b4e 0x39c072815f02de 0x33f279cc243022a 0x26a44d089dd1e42) (w 0x3ce43898711145a 0x3be442f4f2189ce 0x3cc415d84d50982 0x229c498888310ca))) (q (q (w 0x57c0b781690f5a 0x1eb633980e701ca 0x3be425e84cf1975 0x3d6c451891f1e62) (w 0x121442f4f398ce6 0xa9479c89249eab 0x28b44d48e0d13aa 0x3c843d687130e22)) (q (w 0x90c08a8f531eb2 0x22a473947ad9e1a 0x5fc78185511172 0x3cc44718d1d10f6) (w 0x4544688471098a 0xbb47a54f039132 0x39e42d188df1776 0x33aa786c8db0102)))) (q (q (q (w 0x373442e88df02de 0x3c7c78688e31aae 0x25c467e82a511ae 0x27745958f0311aa) (w 0x1c4438b898f1342 0x233c71e80590e26 0x4543d688d11eb6 0x8f431c47ad8ad6)) (q (w 0x29ce2698a7292e3 0x3c0e1ff8de70601 0x197434a8c690871 0x4c16f84389e1b) (w 0xde4007800918d2 0xd041738ec09e43 0xea46474ec18686 0x323e2238a1511ee))) (q (q (w 0x3d4e023830f1329 0x2f427aec02d1bbd 0x10243c6843907a2 0x2f4622188f70802) (w 0x3cda7afc76d05ed 0x111c50a8059008a 0x8444c64f3781d2 0x323e6478a150886)) (q (w 0x21bc0c4c19d0311 0x20414182a104ae 0x5b441f4f618486 0x3d9623888ee9ec7) (w 0x2c5c48d859d1225 0x10441bc82dc962f 0xc9417e82f90826 0xd6c1ae8435063e)))))) (q (q (q (q (q (w 0xb7a17ec5a708e6 0x104c2c38ba3032a 0x10ec01383470cbe 0x169c23982fd086a) (w 0x8d431c42fd8ce6 0x218c5c38ee70c02 0x12541e380591146 0x2ec29d853d01d2)) (q (w 0x28a44cb423589ce 0x2a840998e1313d6 0x21a415088af110e 0x27343be8bd0864b) (w 0xc9427b82af19fa 0x3cbc35e865d0872 0x1642d08d630542 0x251c04080bf015e))) (q (q (w 0x1eb405d886909a6 0x3d9408a894b1eb2 0x74a192c7ad015e 0x1f5c15489bd186e) (w 0x2f4437787af139a 0x1c0c7b04347861e 0xaa432087871832 0x110c5e882a5055a)) (q (w 0x2044d489a119fa 0x358c437885b09ce 0x20e40af80590b42 0xd1c57d435d82e6) (w 0x139c040872f0efa 0xd1e02c85a11ac6 0xd745e88b2d1e6d 0x15ac1a389a113ba)))) (q (q (q (w 0x358c43784e70102 0x21aa1a3c0590b42 0x1f0c3e0898f1e96 0x21bc1a384951336) (w 0x310460343478102 0x26844ee8d1d101e 0x16845dd435d8542 0x1df43e0853d01c2)) (q (w 0x197421c82e306ba 0xa8479786bd0b7e 0x2bc1ea834709a6 0x139c05980bf0176) (w 0x26844ee8c8e868f 0x384c4f5889086bb 0x21440af81691452 0xd74388834d01d2))) (q (q (w 0x34341508f2f00b2 0x15ac1a388c110e6 0x20405f80bb015e 0x3c3c0ef434789ce) (w 0x104e27389a1149a 0x21144cbc181180d 0xe7c2098711069a 0x1a5421c88f31976)) (q (w 0x134c15086bd0cba 0xc941a38f5b10c6 0x2fc05d80af0ad6 0x3c32192c7ad0166) (w 0x1af465f86390762 0x180442c82a10466 0x21a445784d31dce 0x11cc23885a30ce6))))) (q (q (q (q (w 0x11343a3434793fa 0x74c0d681b103e2 0x68c2cf870504ae 0x204121886b0cda) (w 0xa847a08f2e83e3 0x7c4431441389a6 0x8d407081730826 0x1c44397874b0f82)) (q (w 0x168c23983471cf2 0x2bc192861513fa 0x1eb405980bf0176 0x3d1c1508db483e3) (w 0x2ec43280af1246 0x8d60f881150f5a 0x16fc0c08903108d 0x24b4192c6c1180e))) (q (q (w 0x263c7a547478542 0x12544cd87c30f82 0x168449281a30e8e 0x1d1e08a892d1252) (w 0x27aa5d1c1811c75 0x2f460c082c515ae 0xf1c441807d1832 0x130429b810b10be)) (q (w 0x6045d1849509aa 0x1c443e0834d108e 0x1d1c48685a71cf2 0x2bc11a84e70542) (w 0x21944538081017e 0x1eb405d811503e2 0xa840c28b92846b 0x229c4918f471dce)))) (q (q (q (w 0x36dc42f474790ca 0x2d1c0e18dc71727 0xa841a68847047a 0x39e423b871110b2) (w 0x27f42d187470a52 0x10f40f88865046a 0x1eb405d8673022a 0x11c44fe8f648387)) (q (w 0x235c2cd8bba83e3 0x102c000801f002e 0x232c5768443061e 0x1f1453a87c11342) (w 0x627383d50a7a 0x39ca00fc5a10a91 0x104417c88a5076a 0x10ec2d382fd0cbe))) (q (q (w 0x23544f688cf1456 0x8d646884d303e2 0x232c46d8f4b11ad 0x3a0c15b8a2885fb) (w 0x5cc43d883f0542 0x8d4000815f02d2 0x235444c885d09a6 0x2bc08a88d103e2)) (q (w 0x1f044c782fc8003 0x139c1ea853d0f86 0x8d47ab88ce846b 0x19cc00080b902de) (w 0x45446881f111aa 0x104c46a4001815e 0x446f80af03e2 0x4540e188d10f5a))))))))) (q (q (q (q (q (q (q (q (w 0xbf638880e8846b 0xdfc38783c90e81 0x3d4c3e0853d0a76 0x217405c816f1cf2) (w 0x27f42d189ed046a 0x236c350800111be 0x7c446a84e71196 0x1eb4057811511a2)) (q (w 0x90c0c440018386 0xafc53941898102 0x13947ae41c38d26 0x1d0211ac443088a) (w 0x14f41bf802d0742 0x26646ed810b01d2 0x242465c889502d2 0x301a1bfc43d12de))) (q (q (w 0xe8626982a102f2 0x1eb405d8877015e 0x1f241bf470f8002 0x18aa1bfc7191546) (w 0x16fc3778c370b42 0x3ce479783d51ea6 0x200c4ea82a5054e 0x22540b4837f0ebe)) (q (w 0x104c4ba870f1972 0x253c4b7890910ee 0x2ec00086a1087a 0x2bc0f880b3017e) (w 0x33a4074437f8f5a 0x5a4274805907aa 0x1c3e439885710c6 0x1d06304851f1bf9)))) (q (q (q (w 0x2ec42d8f431e61 0x257a484c7411aae 0x21a4387895f8b46 0xdac291470f90b6) (w 0x355c3874a7386ce 0x7c41bf8f5b1212 0xdfe3d680bb015e 0x1d0414d89a31725)) (q (w 0xa6e34988a7057e 0xa9474284c11e61 0x454453843d13aa 0xb419b8eba8e1f) (w 0x1f2407489990a7a 0x1c3c3af87191546 0x3bbc491816909d2 0x24c4432829b1106))) (q (q (w 0x42b5811506fe 0x1eb405980bf0176 0x133c739402d8ce6 0x342c28b851f066f) (w 0x22646e68d991a2a 0x188a1bfc6770d26 0x1f1c3ff88d70b36 0x2d2426e85e70a7a)) (q (w 0x233468585bf057a 0x1a4c44c86a113d2 0xcda484c3d511c6 0x5bc4848337897a) (w 0xafc0e188df10ba 0x19dc44c874106fe 0x70e4718f5b119e 0xe2215fc8991e61))))) (q (q (q (q (w 0x3b043c683350b86 0x235c08980f30b36 0x2e415286ef027a 0x12f442e8e850162) (w 0x29d415f849509a6 0x1f343e187c50e56 0x2bb429e830f0612 0x232c46d843d07aa)) (q (w 0x238c7ad88cf0cee 0x70c43d84e902d2 0x23440f888d50002 0xb43d680af022a) (w 0x2c44af88de8163 0x4016889911c6 0xa4013808c8003 0x2e620484428163))) (q (q (w 0x172c30d411389e2 0x30dc1e8862b0c52 0x102c221413d8f1a 0xab40d68a9a8387) (w 0xafe2548a2483e3 0x95219acaa30885 0x32721bfc81d1bea 0x176464443898e8a)) (q (w 0xf4635e86c10d2e 0x2a22e5c3010679 0x28b4706461b8486 0x7a60f489d48e57) (w 0x238a3a0c5bf1899 0x2b823d6c8df0dc6 0x68c3368ae30c2e 0x104421946178aaa)))) (q (q (q (w 0x20760d98a4c8f8b 0x90c0d9878301c9 0x3834062840c9213 0x1d7451686fd0fce) (w 0x1b124ccc2430eb2 0xb645b287510dfa 0x30bc65686ed018a 0x68c2c985551332)) (q (w 0x962362c1b30486 0xa9c32087450516 0x268467e84430556 0x352c3898711145a) (w 0x2b8e27480bb0486 0x34444f784bd18a5 0x16941dc832a95db 0x6540cc8bd70b16))) (q (q (w 0x370c12c4b47801a 0x1c4c3888a2d1342 0x90c0b780bb01ca 0x274432082589727) (w 0x1c4451689a10886 0x26225d1c0e50e26 0x126c7604bd78e32 0xd0429c82ed0612)) (q (w 0x167c02b83d7190a 0x1c340628d1880af 0x84c2fb87f10dda 0xeac01786470da2) (w 0x20cc09f84470886 0x3c451687291546 0x1d643af87d701de 0x90c15789d50f3a)))))) (q (q (q (q (q (w 0x134c0bc83d0805f 0x275471f875e818b 0x1c3605d89088757 0x242605d816f1211) (w 0x306642783d71229 0x257c2fe8b471b31 0x2d1e33b86930d86 0x2b661578ad913a9)) (q (w 0xbe2738165005d 0x596200864b1789 0x377a5e2c8150e25 0x1c6c1a64c8980b2) (w 0x17d42f98076991f 0x20cc36886ed027e 0x13402280530e52 0x1d7c3eb86470816))) (q (q (w 0x6cc7168d5d197a 0x7741604077855e 0x30ac1a642c183b2 0x1b22f9c3db045a) (w 0x198a036c29f1316 0x65c0cc83790822 0x262c291876a8beb 0x286c4f785d9097a)) (q (w 0x19c434985f500da 0x2b8c42d45f59a22 0x5023b5c8bb10f2 0x22620a0c67100da) (w 0x17d477c81410ed6 0x1a846ab86e7106e 0x19c43618529087a 0x1d2c05445f58c2a)))) (q (q (q (w 0x2b8e0028d208ed7 0x269c388834d1089 0x2e4c42b4c2b903a 0x34365c9886c993b) (w 0x3a1453984bd11cd 0x1a4c294843d1ac2 0xeac42d4a738ce2 0x30ac60c4d1590f2)) (q (w 0x27543af87c90a72 0x7f4163809102d6 0xae44098a1b0402 0x30ae1528d151316) (w 0x15844ab83db1099 0x198c691843705c6 0x14e432084010c96 0x263c55187c90886))) (q (q (w 0x5ac4ea87590ebe 0x36c42c682c70122 0x1a4c67d8c2b08e6 0x8040fe85bf056a) (w 0x262c15c88131436 0x355c33882a51a2a 0x5c41d588389857 0x2420b5c16b0a72)) (q (w 0x1d7c3e4816b058e 0x38320b5c2a513aa 0x222405d8cfd0e96 0x30ac7ad816b10ae) (w 0x8040fe84950486 0xecc4c588131436 0x12f421e85230782 0x355c1528d151a16))))) (q (q (q (q (w 0x14a453982b90d26 0x34761d58e8882d7 0x18241e183b51855 0x3c68e887e9857) (w 0x37f268ec0130012 0x347424a816b1856 0x268c3498d0b097a 0xa9415c8d151026)) (q (w 0x222a0b5cd5714e6 0x37f442b86091212 0x34740b584dd09d2 0x1a4c68584bd1346) (w 0x355c1528d151026 0xbf20b5ca730572 0xb1c04a42fd99fa 0x14e441f8043078e))) (q (q (w 0x1c443e0834d01d2 0xa943498eaf19fa 0x204c50d820103fa 0x125444c898b0572) (w 0x5a453982b91a16 0x1a4c0b5889910f6 0x1b14576416b8bea 0x2f547328e7300da)) (q (w 0x20dc28b83791d12 0x1b9c6b08dab106a 0x1a8415d8b471aae 0x185433886c3087a) (w 0x1daa2fac16b1a22 0x2e4c0d9886b149a 0x3bda362cd0d0486 0x355c362856b1726)))) (q (q (q (w 0x137433889ef0506 0x348c21c46e79ac2 0xaec373476b8cc6 0xf5479985388dcf) (w 0xb7c21b84731976 0x2ec0b780d105b6 0xde40098009001e 0x12542678f4319de)) (q (w 0x19c477c8d570dce 0xaec6b0851709ba 0x100419a87e88dcf 0x235c67d876b0b12) (w 0x28144eb88d9072a 0x39cc4d184cf0532 0x145c2f386e71132 0x358471c8ef909ba))) (q (q (w 0x17d433886930576 0x3484219416b82d6 0x1b1214cc6b91af6 0x10f465c82830542) (w 0x17d615783aa866b 0x1ce4381801d1c19 0x68c6268e750fbe 0x6cc121866d0b26)) (q (w 0x16144648ce6803b 0x111c0d582af060e 0x26a44d08a4d13aa 0x21ac4a9802e8d8b) (w 0x1d2c054895b0dcf 0x32742b585a30d8a 0x185414182a1066a 0x204121843d1972))))))) (q (q (q (q (q (q (w 0x1b160b48076866b 0x32e4484887710ae 0xba3b5c081087a 0x2594445886d12ba) (w 0x1d34706402f8102 0x20de05d8d4b106b 0x218c157805905f9 0x90c0b4883710ee)) (q (w 0x20de41a80e885fb 0x16405d8a7382de 0x32e417e888110ae 0x222217ec243087a) (w 0x3d6c17e895b0dce 0xbe040876b005e 0x744ad86c51111 0xbf6040843d1972))) (q (q (w 0x30ec05980bf1911 0x33f438880e501d2 0x2b641578169073e 0xbf44b2888b1cca) (w 0x369435e85bf0d2a 0xbc269841310b2 0x10f465c8615066a 0xbf63278a94805f)) (q (w 0x1bba19ac5a914d1 0xaa439f8c570096 0x32b461781f103e6 0x266400e8a9b039e) (w 0x6cc6168e410b26 0x12e0d180810486 0x22943ed85bf18f1 0x95c30087510c6a)))) (q (q (q (w 0x19b414188130592 0x13420646c58b46 0x68c2c987e7039e 0x21dc435875d185a) (w 0x90c0d9890904c6 0x5bc7618e0c8dcf 0x2a56436876b8176 0x154c75a4aed92a2)) (q (w 0x17fc64b88a5069a 0x1af44f58f431966 0x1a842df8dc70bb2 0x218c2cf885b0b46) (w 0x1dc47a14b479eb6 0x1b145a386c10d76 0x1dac42d88630b3e 0x3d6c2d1866d0346))) (q (q (w 0x26845d88cfc8d8b 0x1c4c3888a2d1352 0x2ec0b780e50ee3 0x256c4a9886b09ce) (w 0x90c3738aed0d8a 0x22cc00e88b68d8b 0xa846d283d10b7e 0x1b14269841302f2)) (q (w 0x164467402f805e 0x23643888f5b01d2 0x232c157807719fa 0x5ac47184e702d2) (w 0x204c111802280ef 0x1bc43dd86390542 0x30a40be823d07ee 0xcd41a68657107e))))) (q (q (q (q (w 0x27b446787110b52 0x4540d989a7149a 0x204c65940239132 0x15c2c2883f0c02) (w 0x1f340e182a50356 0x268467e8a4d1656 0xc1c38887170e36 0x1640b7899501d2)) (q (w 0x3d6c20988cf10ba 0x236c01188d90b46 0x1dc43d88cb1132 0xbc46b88e309ce) (w 0x2eb4054402382d6 0x36a202bc243003a 0x29341d7407789a6 0xf465808340875f))) (q (q (w 0x6cc00e861f0c2d 0x98c3258f108c2f 0x185c4ad461f9672 0x2f1471e46c58b2e) (w 0x57c17187068dcf 0x1b9c0578c050872 0xa8479780770cba 0x256c3b5887709a6)) (q (w 0xf5402c85a10486 0x25947ad891f12ea 0x5ac01189750d8a 0xb8c65288508de3) (w 0x301421c815f0302 0x2c5c02c86e7015e 0x744b08f5b1236 0x3cbc03b85bf0cba)))) (q (q (q (w 0x1dac43984d30542 0x38f2580c24312ae 0x2c023b8c4e70ee2 0x1eb401186f10dc6) (w 0x1ef2011c16b0046 0x166430f84dd0c9e 0x5ae18681b3134e 0x1bc60cc86a3116d)) (q (w 0xd5e1ab864f0c3d 0x275c47383950875 0x33342c443958d26 0x37f415285e704ca) (w 0x348230fc1b31ac2 0xcf46bd82cb1b76 0x194c32b86b90d7a 0x4c06847bd898a))) (q (q (w 0x2c061718816934f 0xfb47908009134d 0x36ec2a888b9101a 0x269e26282a10596) (w 0x2b5259cc65d0865 0x19040b24ad58366 0x694176856482cb 0x204e4098e6c968f)) (q (w 0x366a5d6c2bb1b55 0x5b40434bb18572 0x2b6627b8ad8810f 0x172e2628d7b0b95) (w 0x2ec25e2c1b306ad 0x10247034bb18c1a 0x151c0bf852697ab 0x11bc1ee85468a4f)))))) (q (q (q (q (q (w 0x30ae04e80d0980b 0x31ca569cad313a9 0xd1a626c2430366 0x251437380af0176) (w 0x8c4a188d5189a 0x31366468130868f 0xa840028029180e 0x2ec21c88690602)) (q (w 0x1a5434b865d015e 0x250c46a86e711ce 0xd1e0118911068e 0xa8403b88f3118d) (w 0x1b9c05780bb10d2 0xd1c011894311aa 0x38f21a3c0231222 0x68c05d86b78d6e))) (q (q (w 0x2354463c66d0486 0x134c43480231286 0x322641a8e3c98e7 0x31cc1a34c8d8176) (w 0x21a21a3c0231222 0x98c2df89991e5e 0x235412181b3003a 0x250c08a8f2b128a)) (q (w 0x167c1a3c023068e 0x250a4ccc0231286 0x26647ac89450b26 0x8e0118115068e) (w 0x175c1a3c65d0b95 0x13144d38d650d7a 0x269e16585509333 0x23ca639c6bd071e)))) (q (q (q (w 0x172c21988a9134e 0x13144cc8c730cba 0x8c64bc4711333 0x329632e833c993b) (w 0xd1a65cc01d119d 0xd1e262838f1152 0x3b5c48d85971229 0x30a43de88e6871f)) (q (w 0x11c426286530cae 0x239c1a88ca49153 0xd462628ba70aa2 0x322a614ca4d0e21) (w 0x21345f8875d00a6 0x6cc121801d04c6 0x322e1578b4097e3 0x235c46f88e310f6))) (q (q (w 0x14c6dc4bf197e2 0x3292666c22d194b 0x213c5f588150346 0x16fc5f8895111b2) (w 0x5fc0c386931aca 0x3afc2628c730596 0x23bc5348351015e 0x327423888a9066a)) (q (w 0x22a4534858d0046 0x3d52011cc9d0046 0x358477c89ef1346 0x229c338814100da) (w 0x1fac381805686a3 0x19cc49388d115aa 0x8c08a89250ca6 0x22a61868bc480af))))) (q (q (q (q (w 0x454492859f124e 0x11dc4fe4a698046 0x8c486843d14d2 0x11dc68b4a69822a) (w 0x5a4655875e97d7 0xa6c441870f09d2 0x15c121876b10ca 0x2494798849507aa)) (q (w 0x248c49686e31262 0x234408a8023114e 0x1b8c4988beb0b56 0x248c21e8a69125a) (w 0x29a608a8023121a 0xd425f5c50d1d6d 0x3cc25f8c023022a 0x5ac4938beb1e7a))) (q (q (w 0x7a20b5c115114e 0x5ac53441e98486 0x5ae08a8023121a 0x168c46888c70e8d) (w 0x4542cf88a9124e 0x2bc60347478046 0x219414186e7030a 0xabc2fa81e91e8e)) (q (w 0x45401189250b3e 0x2ec71d886483d3 0x24942cf86e7015e 0x3d1a2fac1150046) (w 0x220c0bf85f5191a 0x454492824303d2 0x15c3a388d10046 0x8c08a8529124a)))) (q (q (q (w 0x26841838c1a80af 0x6ac38885851352 0x24c20f4ccd101d2 0x454486816b00ae) (w 0x22a202bca690046 0x167430b416b8b32 0x24b449288d10beb 0x1b9e011811506a2)) (q (w 0x1d646cb898f18f1 0xa6c260870f10be 0x19b4121876b10ca 0x268c4f685bf0346) (w 0x3cc45028a6b1436 0x167437389270b4e 0x229c3388351125a 0x249449180570662))) (q (q (w 0x217a14dc1150046 0xa8442c86bf07be 0x89c2df88650c76 0x24a4720801d0096) (w 0x8c08a892d00ae 0xd601a885e8097 0x216401a86951b6d 0x27f43b588650542)) (q (w 0x23440258243124e 0x24c4371892d1772 0x15c19889250536 0xd601181151246) (w 0x16a4493804b11a1 0xd429480571e4a 0x2fc449889250c2a 0x2342025c023022a)))))))) (q (q (q (q (q (q (q (w 0x15c79589270c2e 0x24942ce80350a52 0x8c08a804b125a 0xd61528dce8047) (w 0x312025c51f1e09 0x5bc43640578542 0xa6e254853e818b 0xabc4e6889f142d)) (q (w 0x12a60b780e486a3 0x85230bc1ff0bc5 0x1af210acc250c8e 0x89c3b446e79672) (w 0x1d1e0d98b788e1f 0x2eea14dc3d30535 0x300a028c05105da 0x31d44b7489f809a))) (q (q (w 0x14ec24d8bfc918f 0xc246334a178a7a 0x16bc2d88a0894d3 0x2fc05986f69413) (w 0x2de60578e0c9673 0x3c72591c4111645 0x5840744bb98a1a 0x25a6116896897d7)) (q (w 0x256a534ca69088d 0x244a5f8c965003a 0x22c2601c9151972 0x355c5764c2589ba) (w 0x319e121816b128a 0x2bc57683a11115 0x139c3b8802f06a2 0x5ac4a2895d12ca)))) (q (q (q (w 0xbe121802318ce 0x16fc4848f2f10c5 0xbc48a89111806 0xe860b588ce805f) (w 0xbe64b802f11b2 0xbc000c0230001 0x242627b8350805f 0x1a3e34782a90d99)) (q (w 0x2bb62cd82e919d9 0x28264b383d51411 0xba45b2864f1471 0x345a601c1a30b3e) (w 0x118c22b4c6788d6 0x4dc0724c75881e 0x31e64c78c62826f 0x15ea646c28f1589))) (q (q (w 0x16846ff457b835a 0x117428d832c993b 0x16743124ca588b6 0x15ec13146258b82) (w 0x90c05980bf1957 0x160c56185809973 0x194c32c8bc29587 0x96452b86b28cb3)) (q (w 0xa3c33480c7095e 0x2bd42cf86a499cf 0x2fca352c66705d2 0x41633380c7020a) (w 0x19425f9c59d0ad1 0x12e42a586950972 0x1c5437c88d68973 0x65c0cc86628df3))))) (q (q (q (q (w 0x343614f86c099db 0x4544694d158bb2 0xc7422b4d1d91a2 0x1c1410381d29a97) (w 0x33ea103c1a300b2 0x15de22b86630aee 0x38326b2c2e918e1 0x27c087490b9216)) (q (w 0x11a46a5409f825e 0x5844404d4b8a0e 0x141c0374d9790c6 0x14c7174da988d2) (w 0x36e608a88a69b57 0x36ee64f811510bd 0x19ec22b865f0b15 0x371e33c8a7c9b87))) (q (q (w 0x37361d8800f0659 0x4c1bc82db1aa1 0xfbc6f3885f001e 0x36fe2838dbe9aa3) (w 0x3626e7c5010971 0x115c6efc45d0a16 0x11a46e78c990cea 0x3c33a8d4a9bcf)) (q (w 0x379e2348dcf1bce 0x36a44f0817f01b1 0xd52703c00d06f2 0x141c6d3cda7060a) (w 0x103c16f8cc7001e 0x373c7038c991bce 0xb2c4794de788d2 0x2e9c1f3803306aa)))) (q (q (q (w 0x31ca703c32308d2 0x19d42d4845d0cba 0x38ee19184690992 0x1ae635c86531801) (w 0x1ae40a68e3b091d 0xc8c1f384690992 0x7d4039448f9c0e 0x28b43948b27133a)) (q (w 0x90c69987590ebe 0x202c00a82af1012 0x1ec43e787bf10fe 0x61c0c284dd091e) (w 0x2e9c1f3854702fe 0x379c1bd84c9029a 0x240fac4690102 0xc06c448f8026))) (q (q (w 0x190e3218cca8d73 0x1ac6358863d0d69 0x304075801b0841 0x1f0c50587cd0e36) (w 0x2c8e25f8b229803 0xc560dc831506ad 0x8ee1fb823b0129 0xd5e33c85091509)) (q (w 0x158a542c1870125 0x20b44c787e10ece 0x19f42f48b5b1056 0x1d9e2e086650aaa) (w 0x115a5adc28d1e11 0x1e1a665c2dd05be 0xf4c5ff4de78e06 0x139c371821497ff)))))) (q (q (q (q (q (w 0x1a2c3448e34842b 0x38ee72a86229c0f 0x2d0a569c24315a5 0x152271fc4af0806) (w 0x234438a88cf1e3e 0x300c3258b909cdb 0x6540cc85869d07 0x22ac33d83211d0b)) (q (w 0x14642898e729d6b 0x3aee2078cec9d6f 0x6640ca800d1bc9 0x3aee3498eba9bcb) (w 0x371a27dc9f309f5 0x19e475d49f38a12 0x3b5e20a83789d77 0x347a59dc4cb1675))) (q (q (w 0x130c3b04d1f89ba 0x3bbe36f8a468ec3 0x1d9a77bc5f5148d 0x3b5c5544f058b26) (w 0x1c008858b064e 0x2aa60cc8195001a 0x111a76bcaed0f65 0x1b943114f098612)) (q (w 0x162c01785e7118a 0xcc40cc81950ce6 0x170c786c59b07aa 0xc243fd878d116e) (w 0x10243df8307061a 0x261422388f7131e 0x1c0088a690886 0x3c3e45d889d001a)))) (q (q (q (w 0x2aea6dcc02f1b71 0xcac1d88af3077a 0x8b4786880b060e 0x128c31587bf044e) (w 0x446dc88c50b82 0xf54198800d000e 0x1eac3ff8b2b087a 0x2b543fa43bd8b36)) (q (w 0x14f429b815f077a 0xf5400680070022 0x26843e087ab0fce 0x1b9401188c4877b) (w 0x263c3fd8f0c9577 0xbc46285c10ac2 0xc1c18682ed116e 0x3c3c320864b0f7e))) (q (q (w 0xef42218985088e 0x3400380110b36 0xef64598abb0662 0x28d255dc28f1085) (w 0x5251ac4a315da 0x229c15082e91af2 0x23244628ebb1d46 0x76c30a86e30dca)) (q (w 0x443d983bd0fa6 0x287a00ac00d000e 0xa844ce88c50946 0x28d250fc0c30506) (w 0x33dc29b4a3587aa 0x5e4594887e95ab 0x2b5424a8c0702be 0x28d44628ea31192))))) (q (q (q (q (w 0x30c51d885b143e 0x185445380d305d2 0x1ecc33683d503b6 0x226400680070022) (w 0xa8447940d3802a 0x38346f3854883b7 0x10cc66b82e3015e 0x3400380110f66)) (q (w 0x10da50fc40f08ce 0x133c269830101a2 0x1f0c4d98b51118a 0x1a1450f84950a6e) (w 0x34c233840f19da 0x1f4c33a83d50662 0x166c44c8243077a 0x3400380110f66))) (q (q (w 0x121c72d4015802a 0x19d4676869f06d6 0x232427387d3081e 0x79c00680070022) (w 0x1344193837881a7 0x15dc50f84570d32 0x19c43418197081e 0x44003800d1012)) (q (w 0x33240578ebc832f 0x179c304865d044e 0x2c8c36d88b1059e 0x22ac27488790576) (w 0x202c42d8181032e 0x90c4818283051e 0x16ac40481a31086 0x185406986710d06)))) (q (q (q (w 0x1b9426e83d50662 0x23143d985c10b36 0x340088007002a 0x22dc3408de481a7) (w 0x188c3fc8a450b22 0x19c415d86db0bce 0x139c27488c910f2 0xcc406984671156)) (q (w 0x1b9400a84dd07aa 0x443d985c10b36 0x34e462800d000e 0x65e75d8db91155) (w 0x139c3e985ab0351 0x5406981971192 0x1c00886150662 0x133c50f41e7801a))) (q (q (w 0x9f44048aa90486 0x79c33d846708ae 0x1ecc3e9859b081e 0x34c0cb88c909ce) (w 0x3400380110c2a 0x13741ea833103c2 0x30c7414015802a 0x1dfc4048a0b01a7)) (q (w 0x1c00887b314b6 0x541ea88a7001a 0xb942e38986802b 0x15bc18b856c832f) (w 0x79e322890683c3 0x28b44c78b6305b1 0x1eca18bc1a70cda 0x1c00888c50b82))))))) (q (q (q (w 0x1c6407343bd801a 0x90c4e282d8890f 0x73a2bbc04d017e 0x15dc3d9459194c6) (w 0x3400380111012 0x1d2c77587508aef 0x3cbc42d48798486 0x2b1c12d87bf0176)) (q (w 0x90c00680070022 0x169c0008eb4920f 0x68c43c8906930f 0x1fd445987410cda) (w 0x1c0088809130e 0x100c29a4741801a 0xd2445384a30186 0x19cc75a8587063e))) (q (q (w 0x3400e88b70b4e 0x20243328199032a 0x1d0446283bd0f66 0x228c00680070022) (w 0x1eca00ac577002a 0x1c00880150b3a 0x1bac4534015801a 0x3ad467a8b55060e)) (q (w 0x65600681990ce6 0x1344648c2d039d 0x6cc46287411a2e 0x6543fa85f5148e) (w 0x20240d184750b3a 0x340038015115e 0x1958022 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980435031),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,10939670625),(14,59380540940341),(15,1477242805553799236),(17,16979599447),(22,1139537707908390965),(23,139102516740183),(26,140195182403647),(29,6494006103054195196039),(36,12101532534548367704071),(37,9408875428115404546150),(40,99136086640990143778463749),(43,9335137985916090704029),(49,6936768500364279586829),(54,9408979023553701060770),(55,8302034751047723458720),(57,47522051017484428944849675546907615249),(58,4722938491705206939710),(59,139104999874717),(63,609136323133382041685091147919),(64,67),(67,153936527073297),(76,316951038063939522226207498313),(77,15827675737901775355923),(79,4462669911486872350414054800662668),(83,27716804658),(84,1387164214594281522),(85,60450460408816211336028227),(88,7674732831760427630725),(92,188022797328471),(98,1035913683048079393),(101,13208337187768912715823),(105,1531279404348022837),(109,139104060407969),(111,9408924972659309617328),(125,47525620721578902731620967330032533518),(129,127008761372873),(130,37782068178777850683736093),(131,9408852908468805558429),(132,12987512200983682351136),(133,12987084341976316436511),(134,7379269648765816537155),(137,188025011920983),(138,16979255381),(140,14093884498193834295327),(155,1261060126694170644),(157,135256105222345),(158,4416048466223395081827097284055133390625062970),(160,1148557009375191202),(161,1013431976714764445),(165,62871706577752443885592712),(166,1139528917520589001),(174,127006949040225),(177,3969690555134157295794631275832246199942234148),(178,881479806750249125659288428580),(181,6912925769),(184,1080973868241920017),(196,767554863031216586732395970564),(197,38690238350582458104586260),(198,72846082639510304825008273),(199,9335065929974206136480),(200,15237573618615762698299),(201,1351812),(202,1044945625408217189),(203,63145226135999178799948867406387585097),(212,15571017941),(218,262474420603587145679784525828),(221,5152341178370962201361577613508743),(222,1148548762434330850),(225,188022797295635),(229,129359785628248726321930260),(235,37480611392548597035008028),(237,139101979844765),(239,1540300898059345990),(240,7261909808262209505806627541467208),(242,11363757363134139375652),(243,128452906755573419745255460),(244,71939646596699983966371848),(245,102266259734690),(248,170432825565231),(250,76776124611458376775385220),(255,130304879992992),(259,10920940921527537672239),(260,13209264929842041069615),(261,13503521126143398363185),(266,4685981958111478079561),(270,38388006954232195318456352),(282,6936836653536546731024375380779012),(285,72845197002109745213046920),(296,12483715218),(298,1387141674136010772),(302,16576921686),(303,170428396429350),(307,314474553079782138636379930655),(312,126941712344346214680379418),(315,77078245480486929828659406),(317,9408947493957659320510),(318,1144046262788087982),(320,1022421581635739802),(329,32038784983802034472189980),(330,77078097884006441846825117),(332,76473782453572829649191112),(333,106390195001530326393815069),(337,9076798003793396162710),(344,38085074311364760144543774),(350,77078097798411661318832287),(351,17614238568165740544017971682778382365),(352,139650795937950),(360,22884286472),(361,30225949719762040749342724),(362,262474421489161483201370275844),(364,11363649242107861958661),(365,887298196832829572),(366,896305396087570564),(367,950348591616016516),(368,124804368744580),(377,11953868503918762827780),(378,11953940561512800755716),(379,11953940565911115702276),(381,72846340934460285912645768),(382,12618144956902162350131),(384,112163609419908),(385,116561655931012),(386,116561924366468),(394,57181517570055),(395,126034501659974902866935813),(396,12027736546106405347334),(397,12027736550504854511622),(402,23112671029202437314668662215748398775233290076196),(405,963883583378350214),(406,1035941177416278150),(407,1035950524204638342),(410,135256105197769),(411,1139532216055480372),(413,9076798003793396162695),(414,9335065929974743187652),(419,76473413541209353595003080),(422,18791276561),(424,576530577600733215),(427,1148557008301646014),(428,9371954918370355814558),(430,68623991745296173017468281411783376900),(434,15053020595190753755202),(436,923326993851793540),(438,419248647587067170928275128061873673764880),(439,932334193106534532),(441,115457138711704185628008527),(442,986377388634980484),(443,8302003224201131188381),(444,119860593524899),(447,69292256807205571728209434992437534756),(451,12581165904211053289492),(452,277332120402588641210264829996),(455,131956832010345),(458,77078356133918778265870484),(464,109958075703348),(469,34088417484829),(470,124826313813712612855767113),(471,423386196279033876),(482,8892371093253319286929),(488,3837283095438648672264),(501,277331515939669825596911108140),(508,13134550210374361849861),(518,108209781791927237704302596),(521,9335137995815117889633),(524,9408965509455546138830),(526,3431418694817707868166),(528,1531274456545656852),(532,9298244511517264707756),(548,188022797295683),(549,2793753),(550,1751936540138848260),(551,12655015937497543360562),(552,170432825442335),(553,1477236208014245956),(554,122608969900183),(556,999917878962077846),(559,9408812373322373521543),(575,12987084341976249294928),(576,10404391531424638009371),(577,2353017033360195295243216618029064),(579,28789866504),(580,65289853509024612403519621),(583,628950012817080541043446350025),(596,153938137686036),(604,1139534415682822360),(620,5111763974927156791759565879345288),(625,106390194929469434357874719),(633,423386199231971335),(637,2150173131189928875084353894891550),(638,17614218290707897049534109230584676396),(639,2555846082063747991168796903096350),(658,153937332576288),(659,5152289178844166540922229622423713),(676,1477237857751474244),(683,222108194734179),(684,131957301747884),(686,572004987136548895),(687,7707632599821125209434564791410725),(697,1612349146718330950),(698,9076798002144061571207),(701,32038969451238373051219972),(702,194065949949960),(703,1661885440325894152),(706,1071984270166769830),(708,196819964190821),(712,1391669462012559368),(726,67797767510161628064445292594118279200),(731,114852675792886373586264117),(732,18777495616067495222851165422361100332),(733,140203706269759),(734,1013414382380908703),(741,76472860098353096193310920),(744,2596428234849711257023324615229513),(745,13208332683066888069164),(746,307042076661112988414421516332),(751,138554573168844),(752,138554573168812),(753,131957301805228),(754,138554371571884),(761,4169459615997977436177),(762,581026481250803765),(763,13503521126143398363182),(764,13503584177088541343790),(765,13503584176538181550126),(775,1080995317645164718),(776,1144046262788145326),(777,1144045712428351662),(779,1080994216388575392),(780,257522056942897136030431387656),(781,169331569164341),(783,1148557008099401829),(786,111225898334040836929265712),(791,8892407134143825543328),(792,9408947495606993428642),(799,526981636522041382),(801,14020102025498287898675),(808,139104999932065),(810,14020097521897922011165),(812,9113547359708362563741),(830,14093884498193834369118),(831,8892344075504718635209),(839,1720445434923302971),(840,1387155418501308469),(847,1144052860663316666),(849,140203907670242),(850,7221379657119178553019815273578569),(856,14020102025498287898684),(859,4279973417013827895316),(860,86871553228933),(863,1139540462795194525),(866,9371527023073199710261),(877,140203706269886),(878,1135017065582338117),(883,9335043411976606220476),(884,2810165),(886,1769950938648330244),(887,1787965337157812228),(888,140203907113062),(889,15237379927543069704211),(890,1823994134176776196),(891,1842008532686258180),(892,7221379678577279841314652278915092),(893,972894631594008597),(894,3481897),(895,19931594760),(896,1261037034869424133),(897,3547445),(898,10920927395334150471688),(899,3837283095438514454536),(900,3481873),(901,1751958533056086060),(902,56628405862429),(903,103364830945329),(906,109956867596340),(908,3514649),(909,3547417),(911,3318043),(912,1130525566757953671),(913,3514653),(916,3514655),(917,1878056573507878932),(921,3023145),(922,20804182054),(923,20737048614),(924,3547433),(925,14352044320389790793794),(926,14499618272979467206722),(927,1783483730447679532),(928,139101711130628),(929,1819512527466643500),(930,1842030525603495980),(931,124826313813712613996814430),(934,2531609),(935,940873120095352198416701169733),(938,115154169283443240294711316),(939,2548009),(941,3449143),(944,8302007727800557576352),(945,14942340130748496445506),(946,990910679573217301),(947,38388006967746843095375966),(948,103365905481791),(949,454916892235546653),(951,3252549),(952,38387305919405100231991316),(955,3252551),(956,111225898279995991730552877),(960,3023177),(961,18858000422),(962,2941257),(964,1044962122310475873),(965,129661795582611912733114394),(966,14610298737421724516418),(967,1032561983153131928835169337394),(968,14832672917),(969,15385134060406556999730),(970,15938536382617843548210),(971,15790962430028167135282),(973,122060220833927),(974,3468267136524231106586),(976,75566940541927564233556102),(978,841834288699143239014478413833),(980,3449175),(982,1144046255405277236),(984,80273342496875),(985,80273342496868),(986,900800198816596040),(989,626470506219228777598032273553),(990,9335165022911246041301),(991,954843394345042004),(994,990912329042010308),(996,3514721),(997,1134987379439861884),(999,1143994578694602878),(1000,1080944183911415920),(1001,963850593599782998),(1003,3547447),(1004,3449189),(1005,3481957),(1008,3449191),(1010,972894631594926228),(1011,3481959),(1014,119989097659022580941733892),(1015,2271899778577775274351287710793772),(1018,1035908187637710950),(1023,3481969),(1024,1008886589873487968),(1027,15237560107816880586802),(1028,80273342496820),(1029,657604719426961424),(1030,1139531116745236680),(1031,4722875449006065483793),(1032,309519165997544756919897989124),(1033,1139543211641258146),(1034,126039851738175487900819476),(1035,13134568226422339960885),(1037,126035239624324992524320828),(1038,227056064118871),(1043,115759370103550851404333136),(1044,419247152002633912475140212974032112369668),(1050,1265567024185491476),(1051,3726481021159518404616),(1054,126034796825896133218549796),(1056,1540401503171960870),(1057,4722929494952251981877),(1068,139104395829405),(1071,981901280825409620),(1072,114852675792889672457035836),(1080,8707709976289488240772),(1084,1391668916484743172),(1087,711649014467035166),(1095,13208422760010325221414),(1099,122060220833942),(1101,572004987136524319),(1103,153933775609861),(1104,1148550411634589793),(1106,1071984270166999137),(1108,57181517570121),(1110,1013428127752511638),(1112,140204511576254),(1114,1612358493171146853),(1116,1013430876934627488),(1118,77077323039690005949947956),(1119,13208440776058035019846),(1121,37480722203630075017445425),(1123,1720514704223068254),(1126,140204712886445),(1134,7748766872353378643851472991404070),(1139,1139548160786137292),(1141,9335133486168378351764),(1142,69823657410009289765077124),(1143,9335133488917157421204),(1145,139101979844796),(1147,119998505593084561551015940),(1149,1080990362929848372),(1150,13208337187768711503919),(1151,89767464981835224367890480),(1153,38689795678274732819775505),(1155,93096623225766873527656484),(1156,70377267716127),(1157,2353026940507877404982411127980052),(1164,940873120095352198417036779580),(1173,106390195001530327535157321),(1181,881448370657337257603008897060),(1188,18790645767),(1194,555397317357814419137704059915254924689474),(1199,1148557009375518882),(1204,1333127619088252945),(1206,15348159491521852506119),(1208,1085498367650955409),(1212,12618036868861838114889),(1213,2892057),(1214,38689205319407377898962952),(1215,38690238350587407584632864),(1216,14093889002893778599998),(1217,14093889002893778599967),(1218,188022797295701),(1220,153938137612305),(1221,140200551743650),(1222,14093889002891698135102),(1223,3416421),(1224,8486475169636828758163),(1225,423386198426517524),(1226,423386198426517512),(1227,76473413518675958536765585),(1228,1139534415280120008),(1229,106390158108042179981795401),(1230,169330495422517),(1231,9408812373322977894598),(1232,3383639),(1233,140204712763580),(1234,180875971715142),(1235,1013430876934635709),(1236,3383607),(1237,2547993),(1238,34088417493012),(1239,46733405364256),(1240,1720444885033295903),(1241,3416445),(1242,3121505),(1243,2596457951153752788647355769126992),(1244,2596457951153752788647355769126944),(1245,316950433490380778416003194912),(1246,6287861445940965769256792995545094),(1247,14093884498193834369086),(1248,140203706269907),(1249,93394057986749173678776356),(1250,20736802824),(1251,423386199231823880),(1252,3468379744109852885009),(1253,1589841045729558590),(1254,1544805049455853630),(1255,1013432525395492894),(1256,188022797295667),(1257,1085497268139065455),(1258,20804255797),(1259,140204713017564),(1260,12544308438262644121620),(1261,9408839395470833500310),(1262,3383679),(1263,3137917),(1264,1013428127551529110),(1265,3121521),(1266,21270183535851543029125133690326450256),(1267,11363716799950764785693),(1268,1062970466795225140),(1269,105014904504479),(1270,119302649348148),(1271,140204712886460),(1272,4280068014048962846740),(1273,1148557009174143191),(1274,38689205319407381590458400),(1275,3137889),(1276,15385134055458754699346),(1277,1148541614803320991),(1278,16175128792),(1279,15503917257),(1280,1008925070632681544),(1281,3449141),(1282,1148557008704086178),(1283,2548021),(1284,111230030418220847813369929),(1285,3416405),(1286,279806487847947183247622979588),(1287,1040449725718405270),(1288,3449173),(1289,940942028977764200924332826669),(1290,115465033922674082192277591),(1291,67797767510158001028691497626867335197),(1292,8302007727800893153481),(1293,140204713017532),(1294,2596457951153642117193411770941478),(1296,8892402627796627202245),(1297,3023207),(1298,262470492037476332793191841836),(1299,1139540462392541341),(1300,76472675513805021669228689),(1301,9335025395928627650708),(1302,3416373),(1303,14093884498193632993367),(1304,10367592619970448998420),(1305,2793781),(1306,316950433158339385089231331401),(1307,2353026940507877405003853953908809),(1308,257522057164249056065618214932),(1309,38689906309189132674957341),(1310,74356907868128918866485383),(1311,3514709),(1312,25692699239112873404039188),(1313,139102985756733),(1314,3383655),(1315,4722929494952386535477),(1316,14093889002891899527230),(1317,13171443699621292458022),(1318,227055460081702),(1319,15384967400829514850324),(1320,1148557008301629628),(1321,8302007725051375820960),(1322,1013431976714764447),(1323,3121461),(1324,38690238463179045388828701),(1325,1477236208819634249),(1326,93394242494730004807254076),(1327,2596457951153752716569418014162964),(1328,126034501659974905484714052),(1329,2531625),(1330,5152286701149998147341654684778638),(1331,316950433490362739825284775965),(1332,59157582676319694354885823030704488452),(1333,15571149016),(1334,13540387581146570522690),(1335,2271904730338006202848682145497134),(1336,8302025742198798286993),(1337,30528955852337956301996040),(1338,3449161),(1339,2596405950115504701278193147478024),(1340,2596428235151942702909336152440840),(1341,2596405950115504647231149126713352),(1342,1148557009711120606),(1343,3137847),(1344,38690312250153691563573286),(1345,32039670540121858879045636),(1346,8301971678658546483336),(1347,1661885440325894180),(1348,2596457951153752811165353905881165),(1349,106692426510490925729022012),(1350,2596457951153752739105010149195808),(1351,1387172460931489828),(1352,1400676115739746357),(1353,9076770979995400183955),(1354,69518990471414868764696626),(1355,2793801),(1356,1139531116677685405),(1357,170428463489062),(1358,77078356133924276226678990),(1359,14130782474546442895440),(1360,88517128732700),(1361,3514711),(1362,2810167),(1363,10920940921526195453990),(1365,12544222866021097578525),(1366,138546787033125),(1367,4686035998005317124127),(1368,2596457949340068861777887034310688),(1369,9408924972660920205478),(1370,11879637126),(1371,103365838430368),(1372,12544308438262509625364),(1373,4722929494952251924509),(1374,4868332964281059952614886513688712),(1375,169876694138888),(1376,11678310534),(1377,9076870068535266394286),(1378,2596457951153752739106110466129952),(1379,169330495365156),(1380,104465417109565),(1381,9298244511517264969932),(1382,1080973870121197640),(1383,1148555905367113890),(1384,2353026940507877404993407586697224),(1385,522451645662404628),(1387,62870636653085369849487502),(1388,572004986129915935),(1389,1085498367650144305),(1390,114852675792886372512530483),(1391,423386199231971366),(1392,287234733948715503537556340772),(1393,130305551278227),(1394,238046415061000),(1395,3121433),(1396,3514697),(1397,7708197101385844351988185782845500),(1398,126035128889805808591347785),(1399,2596457951153752716569416604745736),(1400,106390158108042180115562513),(1401,12101573072442572193800),(1402,12544240884268099321929),(1403,10469679125),(1404,21270183535851542844617151759216427081),(1405,1477242806694649926),(1406,38690238328064459967733780),(1407,117653515968549),(1408,13134969048988400787509),(1409,314468809833471633322033012780),(1410,109956867596293),(1411,2596405950115430860254854154289160),(1412,4722929479555867885597),(1413,102266460979345),(1414,108210298332288151586324518),(1415,316950433490412300864011780116),(1416,124524082349799007863873556),(1417,38690238400125903974064148),(1418,4280108551392136036360),(1419,16107765865),(1420,2596428236965589709276756016758816),(1421,2596428236361126799469441429405728),(1422,125732454658992389506015302),(1423,1333121019938250790),(1424,75566055071195379098968221),(1425,1148538315798208669),(1426,2924841),(1427,1387155418031472676),(1429,3481929),(1430,2695449),(1431,31435023117833409923285000),(1432,7010609527005029597329),(1433,572010484694687775),(1434,900799097895395409),(1435,1878051627853185044),(1436,1842008535035191302),(1437,68010268680581851062206621),(1438,1535774205734699044),(1439,972895731307806868),(1440,572019281996062782),(1441,4280059003001081430036),(1442,10367592637564782788628),(1443,107598678058756990325825541),(1444,1148557009711120574),(1445,66499000599473590939918484),(1446,20805312550),(1447,1139506924200648861),(1448,114852675792889672457035868),(1449,9076811516241478590614),(1450,135255501316309),(1451,114852675792889672456642605),(1452,14094388902452416749655),(1453,11363757363133736697901),(1454,316951037953344634974104174639),(1455,6936768500367971418221),(1456,4722929499898980507677),(1457,107598678076773038303895588),(1458,257522057164172478927826354196),(1459,72543851193610551338541168),(1460,1085498367650930864),(1461,8523404687681584226503),(1462,1860050424959746098),(1463,13208364209916567248966),(1464,10367565622565296332870),(1465,1531292598621872157),(1466,115457138711704186299146334),(1467,38690238296525518076616724),(1468,1387190605624811570),(1469,314474553079809160784370073648),(1470,13245338775502938030142),(1471,12581147876616525348872),(1472,74357239914028594649227462),(1473,9076811514592278274246),(1474,1603338098971279413),(1475,13422952457),(1476,38388006967746293204910118),(1477,103915527094429),(1478,1148555360443572383),(1479,648580474184736820),(1480,12544240880419607224340),(1481,3579091736497408614429),(1482,314470321470415540720478142508),(1483,31435281412784490321313800),(1484,1032480683002407281767987511332),(1485,258645838963316661145715440551426370846758),(1486,316951037621262697704135925808),(1487,38388006967746293205008422),(1488,12544240884268099248157),(1489,3468379732013882802196),(1490,170432557203494),(1491,9335065929974206242976),(1492,309521885896220999690804895773),(1493,111225898279994892218916935),(1494,140203907473567),(1495,990910679572709523),(1496,140202833731759),(1497,8302007728900270194847),(1498,8892344072205848141984),(1499,8302021240249377882269),(1500,9408920465212465315952),(1501,99136086640987943144554504),(1502,10920940921526195453960),(1503,38388006945224996063715360),(1504,911213333594141971482772103176),(1505,75564874335441879278280861),(1506,57181517570118),(1507,8855473099851636269140),(1508,8855401035659521876039),(1509,2576175539736601708340870654853168),(1510,1148553160883462334),(1511,9408911461310067622054),(1512,62871190005867435479146638),(1513,12101573076290862874641),(1514,2150150844642001512495151921020932),(1515,235851753881617),(1516,9408852906269715513494),(1517,62871559003799854343397511),(1518,1148555360443285615),(1519,13208364209916567396390),(1520,9408852906269715611798),(1521,911162559226249511320073068592),(1522,77078245480485829981446353),(1523,414377899525931028),(1524,9408947495607328972962),(1525,153933708501000),(1526,1080980468465827889),(1527,1080973871395962929),(1528,1144040757645901877),(1529,107598678099293235464142884),(1530,106390158162085375644442656),(1531,3394583752916426981384),(1532,436895897662758920),(1533,262474119626695511910847709250),(1534,123314603042287727034376258),(1535,911162558709727164258098880589),(1536,1589821251701178373),(1537,3726683702386955296788),(1538,8302034753247149416649),(1539,76473413518675958738165908),(1540,3023129),(1541,628947897750361596845895303334),(1542,20804255763),(1543,12544308441011691626564),(1544,59157217600375073434152276631864574024),(1545,1148557007630352543),(1546,1148555359906750654),(1547,1788082989398769696),(1548,8486403073003550941265),(1549,1540401502702059582),(1550,4280059002999739252756),(1551,140204712845471),(1552,1612345848116297798),(1553,14093889002892771991583),(1554,140204511314015),(1555,9408812373322977894601),(1556,154487692648486),(1557,85772041625732),(1558,1337638915230441525),(1559,20804157447),(1560,1144034165945630846),(1561,62871559003799854209179781),(1562,1148521270884958367),(1563,1783487581959700529),(1564,106390195001530327400816672),(1565,18790744071),(1566,19931742246),(1567,18791079968),(1568,88521222373392),(1569,238052790550559),(1570,106390158108042179981680672),(1571,106390195055573522459525152),(1572,14020102025498824892508),(1573,114852675792886372512530491),(1574,4462669911486872354917104068214924),(1575,1148521270884950173),(1576,307042983687519092713074475052),(1577,119860593524836),(1578,76773726314028768258408464),(1579,33853833920188962826453008),(1580,107598678076773038303649797),(1581,1040453574143418569),(1582,25390246441303524251942918),(1583,9076798001594171465878),(1584,13208377720165357969481),(1585,13134604256868827963428),(1586,1396143375564267558),(1587,140203303641303),(1588,981897982156275909),(1589,6896281739058667973788143892611076),(1590,11953868506667541897220),(1591,9408924972660920287408),(1592,107598678076773038438522948),(1593,9335178533160372371672),(1594,9076811516241478590662),(1595,1148550411634589886),(1596,15385107033861393260580),(1597,1477237857751474246),(1598,945892580209095124489345818656),(1599,3791296842547965798876687812898302277837701124),(1600,99135754568059523376398344),(1601,153936527097876),(1602,12101532540045925842961),(1603,1333122671084699653),(1604,454903698096013332),(1605,572019281996062751),(1606,21270183535851542438757256938066804765),(1607,29058932753),(1608,115457138711704185225207870),(1609,623989487689483388551901184148),(1610,72845418376549429549342860),(1611,139103322153160),(1612,65894390187793823386845316),(1613,119688268305299409180672066),(1614,111225898279995991260733488),(1615,981902380337037398),(1616,9408947495606255190178),(1617,15089819494550180372486),(1618,4990042280206309504225031536951430),(1619,63145550647122476612680803369643114532),(1620,126035128849273411609174061),(1621,767554863326387012109378666500),(1622,20804059155),(1623,1333122671218819080),(1624,115154464449364470646194244),(1625,1085471976418697361),(1626,196819494412367),(1627,12987503176741796053024),(1628,93695662027146852265459733),(1629,981897982156275784),(1630,571978045544718344),(1631,5132058769069541985837987443212450),(1632,1400689311489990687),(1633,572025878662660127),(1634,7969952822025300115588),(1635,1013429776953188487),(1636,65894427121819315724681364),(1637,609133602681357510002217107588),(1638,1873559574372712465),(1639,122408425186410819356295234),(1640,34087410860040),(1641,119688342092277903713206338),(1642,8228216247351033626654),(1643,120960709206164),(1644,15571017929),(1645,1914087018787536904),(1646,463926291654377480),(1647,20804591666),(1648,12987503193784427724832),(1649,106390195055573523063545888),(1650,132503634845858),(1651,37783433354946639397535773),(1652,10367646683509694267424),(1653,38689795628729637749915668),(1655,1080983771162443888),(1656,67797767510158001028691496528966598688),(1657,74356907868128919269482655),(1658,9076843046387410583686),(1660,4169428086950012788744),(1661,1884387),(1662,227055460081726),(1663,70125667485965818562945222),(1664,114854926309179113373270108),(1665,2596435660676447550407540109213716),(1666,140201759989950),(1667,196828621234277),(1668,943348999841841029945620226149),(1669,9335178522162974015650),(1670,139104060407981),(1671,14093889002893778731102),(1672,1148557009375371469),(1673,72845455265533977341075596),(1674,139104395952301),(1675,17114661080),(1676,1387137825308385300),(1677,1144046262788169902),(1678,139102583947316),(1679,9076770979996205047879),(1680,130305551278212),(1681,12483715221),(1682,7674638256168252850309),(1683,1148538315999994054),(1684,886442145340542819275419435046),(1685,1076486768202145926),(1686,1076488417469587590),(1687,4564077015301645584507787325751447),(1688,15571099863),(1689,170432825565215),(1690,12987084341976450539537),(1691,8302007724501753921695),(1692,2576175539736601708340871393149008),(1693,1148550411634221218),(1694,631424986976117399559463297158),(1695,940872213290279993158461399100),(1696,188024743510103),(1697,1080995317846433966),(1698,911162558709718157058575302673),(1699,4990042280206309504225034221305990),(1700,8892344075503711551645),(1701,9076811512392852299977),(1702,115457138711699237825658942),(1703,115457138711699237221589071),(1704,626465669999504546960073957460),(1705,227055460081746),(1706,9076770979996407218326),(1707,140204712829085),(1708,15385071003414905135124),(1709,56826646987983072070380302455825514500),(1710,572004986935099423),(1711,8560329699926614810820),(1712,140204712902846),(1713,316951037621262697704135925768),(1714,881448370804924730888380129353),(1715,107598678099293235598630948),(1716,38689205319407381858934816),(1717,4722929486155488092192),(1718,1085491220154228896),(1719,8892344075504382976160),(1720,12544308439912179998740),(1721,24092926002),(1722,8855432568010047725680),(1723,4103511361706824297865518482581042586588905538),(1724,53332018757661),(1725,990910679573217413),(1726,106390084321065885143474208),(1727,12987084341976316379165),(1728,29058400276),(1729,20804591669),(1730,1013431976714698909),(1731,29058981941),(1732,153935184920605),(1733,114852675792889671047356461),(1734,1531277205324726301),(1735,139104060465309),(1736,8265145769249180598430),(1737,126035239624308495621701677),(1738,8117540287063193264261),(1739,900806797362266145),(1740,1148555360108077278),(1741,1148548761964372158),(1742,131957436235919),(1743,881448370657337264749968695332),(1744,93091568137790504300855325),(1745,8523368657784919343254),(1746,139104060407965),(1747,36890458415884101869809691583304491140),(1748,1013428127551529120),(1749,18790735889),(1750,572004987136368669),(1751,20805312562),(1752,140203303542985),(1753,9335137996364538552496),(1754,76473413541211550940110996),(1755,1139548159376588957),(1757,9335034403677772824780),(1758,1139528917520195732),(1759,8302007728900203085969),(1760,2924853),(1761,71939609662750368669941926),(1762,9076770979996205965462),(1763,1148557009174118615),(1764,1040455223679312073),(1765,140203907547337),(1766,8486484173537817460935),(1767,1139534415481471191),(1768,4722938507099443208239),(1769,9408879927867479834831),(1770,115460643597584540124455015),(1771,89767022237457257977364516),(1772,15571026135),(1773,188022595969055),(1774,102763306875732796166021140),(1775,4990029902921573750759529332752518),(1776,77078319244940828550234284),(1777,1261023839924658184),(1778,9076843046386605293731),(1780,1085495065357164625),(1781,63477777053699895502483684445704020000),(1782,135255434207433),(1783,16108069005),(1784,106390195001530326931054624),(1785,1139534414273044532),(1786,990910679572062229),(1787,262463237744553761983627837444),(1788,2941237),(1789,108202698242201285311119367),(1790,140204713033950),(1791,911162558709727164257830248496),(1792,16576921702),(1793,8892407130847169839230),(1794,1008926177124515936),(1795,37783470270965980770877486),(1796,77077913376015167102664861),(1797,15976740414958695407654),(1798,1387164214124494868),(1799,86871887847441),(1800,116558701961237),(1801,8744747577974843482260),(1802,2150173130585465956269840052797468),(1803,119687567288493311217205314),(1804,262470492295739760873408970758),(1805,66498890031625530464845957),(1806,61151911484971802054776107259610660942),(1807,9076870067985174806567),(1808,21104030009139818081447655068085469228),(1809,262474119257666047147497807878),(1810,4686035998007800537161),(1811,8302030241950336262196),(1812,170431215026229),(1813,4259616578595181690058221913135451563962613804),(1814,20804591678),(1815,153933708402696),(1816,153937332576264),(1817,29058301960),(1818,309519165997544756919495245870),(1819,1139534415615606836),(1820,140204511707326),(1821,4103511359879034376757657827126801516070387756),(1822,18791079956),(1823,37783211899442161298677780),(1824,572013784303312944),(1825,67707889606689053230489713),(1826,1333122667527847953),(1827,3837377663882857152520),(1828,11678310551),(1829,7342691439533838475398),(1830,107598678058756990325727277),(1831,1135026966690889852),(1832,1333122669205651492),(1833,1652879341253935148),(1834,279808000370424893023302664236),(1835,1477290086768582729),(1836,227056533954661),(1838,106390195064580722184085584),(1839,107599010140684363212816420),(1840,279807395833728110513388732462),(1841,14130782491039117271102),(1842,1035947774888738918),(1843,1080952431926181916),(1844,1148553160883462366),(1845,88521356574736),(1846,1477297239432495156),(1847,15385039471619370270793),(1848,1013431426018943028),(1849,119860593524788),(1850,13134604257418516668452),(1851,123151745458197),(1852,124830151204862554710745175),(1853,6711582741),(1854,15053110678729783885870),(1855,1477242805083996177),(1856,284510456374389121731173684360022534103182),(1857,12544240880419003080724),(1858,1108013067185733795),(1859,9408924972659376521391),(1860,981897982155915292),(1861,911162558709700142109169156143),(1862,107603142224867673034735652),(1863,1842018981268070406),(1864,115457138711704186298810415),(1865,1013432525396369460),(1866,93091568245876895357747245),(1867,12581188424408213397524),(1868,4685936921014887161876),(1869,235851553103957),(1870,849265557261980495376026419238),(1871,74357830281905344559308966),(1872,770033767195435506656944341012),(1874,38689795655752885721489440),(1875,4612122914325990211604),(1876,4722803382616874172447),(1877,1013431426018943123),(1878,140204511576223),(1879,9408965430831403950132),(1880,139100904914972),(1881,115457138711704182876135463),(1883,1148540514956050484),(1884,9298240000214143328352),(1887,15503990985),(1888,29961965646353279914391515904291907012083186728964),(1889,20736901140),(1890,2535563671855448907461402672087084),(1891,38085074311364760010285086),(1892,767560909431247135197869998110),(1893,767560909431238123600568746014),(1894,12987084350772745043985),(1895,8892344074404938490016),(1896,169337474949173),(1897,8892393620597171101872),(1898,187468880183304),(1899,8458126323718103358363893343363145),(1900,463918595878305799),(1901,127007082676276),(1902,2150175606465360032561456377667590),(1903,8117288054694178029629),(1904,96767761178685),(1905,37480611392548597034950684),(1906,37480611401557445557133340),(1907,9335137989765186732189),(1908,1139534414272167966),(1910,8302025743848468717727),(1911,4686036006804967432245),(1912,391858252457328647),(1913,140204712886429),(1914,9335133495514562396317),(1915,563012082741321781),(1916,1148557009710866622),(1917,153941292359732),(1918,423386199433322528),(1919,38690312209626244867145781),(1920,51682885673013),(1921,594279228978057636565531295941),(1922,4686036006804967432286),(1923,76472675581357917373481117),(1924,1540282755446333513),(1925,1148544913472381135),(1929,311994441502579288907440308268),(1930,11363716796102272516101),(1931,124809201172684),(1932,9408852906269178667168),(1933,139103456428220),(1935,7047028788),(1936,66498963818600725992767636),(1937,4279883335674223558675),(1939,1139542661885812940),(1940,1139529467276009619),(1942,23689691156),(1943,139104060350621),(1944,1148557008704340130),(1945,194068701511700),(1946,76473450412165205803139229),(1949,30831113605845255811284996),(1950,9335065932723455115348),(1951,860289795288826018),(1954,1139532216055480348),(1955,1139534415614607388),(1956,14905446626656480772125),(1958,114912388489348),(1959,11363716799951167463444),(1960,11474451344426820943934),(1965,15503892681),(1967,14315123807345938309124),(1969,79168327131165),(1970,1139542662221308052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d04483804d0b21 0x740d988c50b7e 0x169c3fa85f5148e 0x20240d1866d032a) (w 0x4400680070b3a 0x34c5198ac6832b 0x2cc6fb40d38346 0x2d6c0d88287017e)) (q (w 0x81c3828a8f1c1a 0x22ec44e87390e06 0x90c02c866d0346 0x216c263843a8333) (w 0x383414780af063f 0x90c33681a3151e 0x2bc05d831e8693 0xef626380d0863f))) (q (q (w 0x38f229ac433086e 0xd243a98719063e 0x6643ef881705c6 0x1a044cc88c50b82) (w 0x1efc2cd8015115e 0x6543da880901a6 0x3400880070f66 0x1efc00a88af16aa)) (q (w 0x6543da880901a6 0x3400880070f66 0x232477787f48333 0x26643388673118a) (w 0x34c3df84710332 0x1ecc0ca87b51012 0x22bc00680070022 0x5fc5d94015802a)))) (q (q (q (w 0x6661578efe832b 0x152a18fc38d0a95 0x15de2808349896e 0x82611582090525) (w 0x164633a846b08ad 0x33c2375c51d01b1 0x12b40cb474189c6 0x216e6308a24832f)) (q (w 0x227605a80c10de9 0x161c2c0821f0c21 0x241e2858590843f 0x119c21b8a2d16f1) (w 0x34c38287bf0e62 0xb8408187b500b2 0xb7c16d88090486 0x261e0d580150f66))) (q (q (w 0x1a7a50fc467086d 0x10cc744866309a6 0x34c3df876b08ce 0x169c48387b51c0a) (w 0x944157824310fe 0xb7c1b482db06ea 0x18440f1821f0f66 0x19d416e89870b16)) (q (w 0x541b786c305c2 0x377a34fc8090c2a 0xb7c16e859108d6 0x1d1e2cb8746920f) (w 0x90c34f80a70fe9 0x20cc46e40a79012 0x23763ae87d70fce 0x1efc4c3c0591c61))))) (q (q (q (q (w 0x332c23684670f6a 0x142c72188dc9467 0x6cc39a8a3309ba 0x21fc05387110b2e) (w 0x1a7c3fa8675055e 0xda41ba836f1012 0x5448340a7802a 0x1e842c5469f8cea)) (q (w 0x1b343fa85e70d0a 0xb741708d4d0d9e 0x2022367c01505be 0x20cc3eb82610486) (w 0x1b8c33a80a70d9e 0xda41b7869f1c0a 0x3862367c01506ea 0x10840738407008e))) (q (q (w 0x14b450587190846 0x27544d787590ebe 0x1efc404866f0186 0x332c23684670f6a) (w 0x1b3c26e84e109d6 0x1ec433a869f1c0a 0x541b4837506de 0x5a429240a7814e)) (q (w 0x33d4340845c8d3f 0x38e428e860f01b2 0x9440f182b50db2 0xb8430a86630cf2) (w 0x541b782df05ba 0x94605387cf0cf2 0x119c66586eb08b9 0x1b3e33c82df05ba)))) (q (q (q (w 0x147443f816912fd 0x3b5c3da46eb89ba 0x115c519846d0e26 0xb7c16e88090dd6) (w 0x5436787bf0cf2 0x94434987cb0dca 0x21a128c0a70f9e 0x14242c846cf8e36)) (q (w 0x1bac1288e048dd7 0xdd41b782df05ba 0x29c3e7801506d2 0x1e862d38cf484a3) (w 0x1efc66483bd0865 0x33d434087b301a6 0xcc42d088a90fea 0xb7c16e82db05c2))) (q (q (w 0x1b9470288090ce2 0x8c3e586df0f9e 0xdd41b78251193e 0x1fd21dec01506d2) (w 0x32ec75f87b30bea 0x1b947028809077a 0x94464f80230f96 0x541ba836906de)) (q (w 0x743d087f4877b 0x14d23d0c2e11012 0x10ca29ac7bf08e2 0xfd4405487f898e) (w 0x1cc424a89690aa2 0x30c6ac83870846 0x11d443f87bf0806 0x68c1478e89030a)))))) (q (q (q (q (q (w 0x1ecc2e0859d1086 0x327c16f82db0cd2 0xdd41b4836f04a2 0xcf2405c3bd002a) (w 0x202c3e58dbb08e2 0xdbc12882df05b6 0xcf600a837506d2 0x1ecc21185c11d2d)) (q (w 0x19bc06187cb0946 0x11cc3df8dbb0806 0xcf47028251193e 0x541ba836906de) (w 0x2c3c0f3879e9017 0x68c06181e78846 0x128c3d985c10b3a 0x36ec201866f0f96))) (q (q (w 0xef41288c9f0f7e 0xda41b7833d1c0a 0x242a19ec01506ea 0x1d545a886430c8a) (w 0x1ecc2e0859d0346 0x10dc05783bd0cd2 0xb6c16f8433092a 0x190e405833d002a)) (q (w 0x190c3e584d301a1 0x202c19e84370866 0x32ec00a82df05b6 0x541b4836f06ea) (w 0x190e2398432867b 0x314a19ec33d1011 0x112c5c8479f8b82 0x2be2405c4031c7a)))) (q (q (q (w 0x2bb458e48a98cce 0x94c575490787aa 0x263c4d98b910ad2 0x94e174866f1416) (w 0x261a4bfc71b130d 0x17042cd82530e26 0x100c08a87cb0f66 0xda41b78251193e)) (q (w 0xcf4404801506ea 0xb7c29a8253877a 0x10ca29ac01505b6 0x1e7c4db84950d02) (w 0xbc33687cb0d0e 0x1fd4339821f0f66 0x18543e7821509ce 0xb7c16e82db05c2))) (q (q (w 0x1efc4048331077a 0xf541288c9f04a6 0xda41b785351c0a 0x87e19e801506ea) (w 0x2bc6ac87131c79 0xb86404833d0b42 0x1d14184830d1cf9 0x1fec5e08af30c46)) (q (w 0x2e6402c87310efe 0xa1c1708439092a 0xb6c3d88843051a 0x94c3df83bd05be) (w 0xf541288c9f0b42 0xda41b785351c0a 0x1b0c19e801506ea 0x170440481a3043e))))) (q (q (q (q (w 0xdd41b7836918a6 0xbc3e5421f802a 0x327c12987bf043e 0xdd41b4836f04a2) (w 0x87e19e8331002a 0x15d2128c5070ae9 0x191c22242538a02 0x13742dd826085b7)) (q (w 0x268422284470c9e 0x10240c842df9352 0x1bdc2bd836505c3 0x18f451b433d8362) (w 0x22921b4c6470c8a 0x2cc376436f8cbe 0x33bc004821e86eb 0xf9c6638013077b))) (q (q (w 0x22e42a885030a6b 0x2a22ddc4750a96 0x18f651689b315ba 0x18e2082c28f0209) (w 0x385c221479f8b46 0x68c79147b18dde 0x128c4bb47cf8166 0x263c49d841e9467)) (q (w 0x74a49dc66b1416 0x129c29f4a378dfe 0x380256ac3cf1553 0x1ada56ec25d02d6) (w 0x1e0c07446b78486 0x287a023c0470372 0xefc22b41b9881e 0xeec1df8458943f)))) (q (q (q (w 0x2bb602c8cae95d7 0x1bfe02c86ff0e09 0x2be626884bf0011 0x2c7633d83271701) (w 0x52604781490129 0x3b3a594c55516c9 0x2940944b798986 0xa3c12a40a5813a)) (q (w 0xa1c2bd4b818176 0x32be1d38e2298c3 0x1ac614885c90d61 0x1db4385824d0899) (w 0x3b24130424d85e6 0x331e2748ec68e17 0x2ca2676c37d05ed 0x14041514b298346))) (q (q (w 0x33d61f0854699e3 0x292a67bc4bf0869 0x164c2aa8b850366 0x6942058bd49497) (w 0x2e164c785650f26 0x2f5623685a91bb1 0x3b4a5fbcaf717ed 0xc7400445db8bb6)) (q (w 0x336468e4c999932 0x167446b4d4d8b1a 0x36ee1c68e729b73 0x30fa6efc4850766) (w 0x37de29e8de792f6 0x152c2a883ed139d 0xfbc1f18e729c0b 0x2df65be85889c2f))))))) (q (q (q (q (q (q (w 0x1b7c08c89df16a1 0x18644684e318d0e 0x396e734858a9c87 0x2bc3e08ce10869) (w 0x21740b783af149a 0x238c03b88d509ce 0x372c32986570f7a 0xbc0d98473066a)) (q (w 0x1ef621e8d1d0046 0x309c4cf83270b55 0x23344d184bd1ce6 0x22640a0898b0586) (w 0x103c23388e10352 0x534267829899c3 0x358477c85131ce6 0x19c4233840f19c2))) (q (q (w 0xeba14cc8e10d26 0x3ac40d988d502de 0x236434986bd18e6 0x234c4708d170b4e) (w 0x2bc6b084dd0532 0x1b0c4f4862d072a 0x3be419b8d171692 0x234c01788e10ce2)) (q (w 0xba1cac8e10532 0x234c470839508e6 0x23344c543958532 0x236430f88e0919b) (w 0xcdc46b83bf0c12 0x1f0408549e991c2 0x137428f887b19fa 0xcdc46a89e91bfa)))) (q (q (q (w 0x234c0118495098a 0x23841ca82a50532 0x238444c8395119a 0xa6602c8bf88217) (w 0x39ca0a3c1470a9d 0x2bdc30483958982 0x19ac30f8c1d11b2 0x23440b48dfd092a)) (q (w 0x307c43d82a511ae 0x3adc34982b91a16 0xa7c0858d1d1346 0x187e47088991316) (w 0x38dc16383b50a9d 0x37f430f88d508d6 0xa7c68589a31d6e 0x1a4c44c898b0572))) (q (q (w 0xa7e470810b1a3a 0x187e0728e590e21 0x3ac446c8af702c2 0x234444c8a050542) (w 0x19c45a485e711ae 0x3adc4d18c1310f6 0x42c68e829f1ac2 0x322c46c410b91c2)) (q (w 0x1a0c2d3829f91ae 0x11b433a810b11c6 0x2dd2466cbd511be 0x1ddc39e8cd30d1a) (w 0x2e945be473d8eea 0x16243f587d70366 0x2df66b9858893d3 0x1384512819f02c5))))) (q (q (q (q (w 0x2df4324837316ea 0x2ffc4f482ad0552 0x1f9c4c787f9105e 0x15542c487e3148a) (w 0x235c46c88fb0cd6 0x232c3d686830b4e 0x19d408588e311b6 0x2f5446f8d4d08da)) (q (w 0x233c470841b1a3a 0x23844668ee882c7 0x106c68e816311aa 0x11720b1c8cf11c2) (w 0x53462f85151932 0xcdc6bd4649881e 0x28f467980d5014e 0x233446f887b0c92))) (q (q (w 0x226433a840f17aa 0x233c08588e311c2 0x29e0b189ed11a2 0x165c74e88dd1081) (w 0x1ef446f46498366 0x37cc46a84e70c92 0x3d6c46c810b11c6 0x8c467816311a2)) (q (w 0x58e05388d311c2 0x8c0b1890910f5 0x238c47080a711a6 0xbc68e40a78216) (w 0x29c19888e1087a 0x2da41f28e7282c7 0xfc468947bd8c72 0x5dc3038e7300d2)))) (q (q (q (w 0xfc46d946078f7a 0x35c06a8cca8f7b 0x2e8446b48cd91da 0x29c02c8ed5094a) (w 0x23b642e8af702de 0xf422bec57d1889 0x119c33a8457060e 0x13746fb49e9881e)) (q (w 0x1eb42d083d513d2 0x29c02c810b11be 0x10ca5bec16311a6 0x1c6c17187cd196e) (w 0x2e9602c8c3f0e0e 0x33245ffc00301a1 0x11746e28991065a 0x304e20784670cea))) (q (q (w 0x37642c683071841 0x291446c88d70aaa 0x2df44fe8c3f0e22 0x119c053885d02de) (w 0x58c46988ed11a2 0x1ae600286b89843 0xcda62fcc2b1989 0x317c6bd86b90a36)) (q (w 0x20346098c2108ae 0x119c2078b7d13fa 0x23840b788ed11a2 0x234c33a80a70662) (w 0x74219bc85d02c6 0x89c0d58561164a 0x18e42c285bf0aa6 0x20362d18633114a)))))) (q (q (q (q (q (w 0x180477384d50729 0x39b21cac8990bfe 0x1dfc40688ed878e 0x12545688a61060e) (w 0x154c6c78f1b0b7e 0x3c7c38a88a50cd6 0x168c1ca88d111ae 0x44475883310826)) (q (w 0x29c4708059066e 0x12540578996872b 0x203c53086f9107e 0x235c46f85a10662) (w 0x98a209c98f1416 0x6ac24186f98c9e 0x363c360858b092a 0x3ac433a84130b7e))) (q (q (w 0xf5408587ad0222 0x2eec3bf87870fae 0x238402c83370b42 0x237c053816311a6) (w 0x3484797480d872a 0x103c26984331af6 0xc9c406480f88ce 0x1b0435f84d51ce6)) (q (w 0x2eec3bf84130b7e 0x1eb402c81111d62 0xe5446f85a10216 0xcdc40788d10cd6) (w 0x29c198816311a6 0x234438a88d711c2 0x29c19888e1101e 0x203619b816311a6)))) (q (q (q (w 0x24ec24181bf0df1 0x16fc64e86c1092a 0x2ba43eb84131006 0x1c5433587870efe) (w 0x235c40788d11cda 0xcdc0888eb10662 0x58c46988e100b2 0xf542d0810b0f5a)) (q (w 0x179c053839511be 0x1f845864395901a 0x376446944138fae 0xcc41ca85ab02c6) (w 0x291445a46f9814e 0x119c4688a5b0efa 0x238c46f83d50df2 0x29c0b188d30216))) (q (q (w 0x1be646b839511b2 0x1ce45308adb03a1 0x20fa3d6c7870efe 0x39b464283c712e2) (w 0x203619888d10e2a 0x125c2508c511ac9 0x20343bf87ad131e 0x232c2c48cb50bce)) (q (w 0x67c0d986150b32 0xcc438a8059162a 0x125e46b88d10cd6 0x359473683c91185) (w 0x263c57481d1181e 0x1f8c3f487391416 0x1a040d984970fd6 0xe5446c85991196))))) (q (q (q (q (w 0x19ac19887150df2 0x16446b846711a2 0x125e053816311a6 0x2e4421084a11505) (w 0x15c43c284528f5b 0x8ba3c2c5550b32 0x32c44e8749069a 0x282c52281d10f5a)) (q (w 0x1dfc3be871b0e72 0x166446d88cb0f0e 0x2c540cf81a50c2a 0xc2c188866b00b2) (w 0x21ea065c1b30f0a 0x15844f587df1886 0x8be44c85bf0bb2 0x18dc32e8a1f1ce5))) (q (q (w 0xb3c11786bb0d7e 0xf1c41f8181047a 0xc1c0658e6d190a 0x6cc38a866b0f0a) (w 0x3ac4407885911a2 0x235c2aa86f9092e 0x4441ca88d90b32 0x58c4698675066e)) (q (w 0xcc408588e311c2 0x3b3c73940cb814e 0x58e6e78bb51c6e 0x57c0bf8cbd10f5) (w 0xf841f68e72845f 0x42c11788e2866f 0x1a0c2d5816300b2 0x29c198856b0cea)))) (q (q (q (w 0x235420d8d1d08d6 0x2fda085c8e10196 0x42a0b1c495099a 0x325c468410b8366) (w 0x235405383310216 0x2662085c8e10196 0x36fc7b1422f88d6 0x57c2668e3710ba)) (q (w 0x21ec0b3883e872b 0x152c2a8850b1c2e 0xe566e7815f072a 0x125e2a883c70e0d) (w 0x61c41f83d90e0d 0x58c2c688df092e 0x8bc4688715072a 0x29ac02c833113fa))) (q (q (w 0x446980a708d6 0x32c46a810b11b2 0x140470b40a791c2 0x39ca065c54b0aa2) (w 0x12ec6df810b8996 0x385a0b1c1830196 0x389c2a543958d32 0xcda24bcbb51a92)) (q (w 0x13362a585510a02 0x1766053866511ad 0x27f40688c2b1321 0x23442078cd71af6) (w 0x21740538495095e 0x21ec0c6883e8d7f 0x3a40af816102da 0x1334280810a82db)))))))) (q (q (q (q (q (q (q (w 0x42e0c28bb5092e 0x238c57b82af1839 0x21ec28488d102c2 0x39cc0ca854f0986) (w 0x2ed4085885d066e 0xf1c63d418d899a 0x10542c8854f060e 0x6362ec818d0a02)) (q (w 0x238c32685091a51 0x38b40d982af04c6 0x5fc43d89fd11b2 0x29144d4818d058e) (w 0x5b438b8b2b0e22 0x1afc02c810b10ba 0x20ca085c3310216 0x21ec08c816115ca))) (q (q (w 0x116c45688e309ba 0x35ec0578c2b17c2 0x12bc468840f19ae 0x125433a80a710ba) (w 0x20cc38d80e882db 0x238c43d811902ce 0x20fc26e85090a16 0x12540b681630286)) (q (w 0x46646f8059014e 0x238c43d8e3111ad 0x29c26e85090a16 0x1c54241416d91be) (w 0xec433384570802 0x132c26383ff11a2 0xf640b6854f0286 0x29c0c28163107e)))) (q (q (q (w 0x237c02c83310cea 0x61c41f41638232 0x5b61e383d90a9e 0x32c2a784b71c2d) (w 0x20fc5d0818711a2 0x2f2c40f822d1422 0x235c33285c116a2 0x217405386870dbe)) (q (w 0x237c0b685a102c6 0x1b541ca854e8197 0x63657b880a82c7 0x130c468833791ae) (w 0x39cc70b85510996 0x1424286850311a6 0x2b74471818702c6 0x102c19e8a4c82c7))) (q (q (w 0xc24176855b033e 0x1c1c51b89c90e22 0x59c6d5837b07a2 0x1444281887b1ce6) (w 0x236c46584dd0a1a 0x387a19ec66500b2 0x59c1ff8cd10762 0x153c2a5887b071a)) (q (w 0xa9416382bb0cb6 0x235c19e86db0daa 0xcc4053816b11b2 0x2b7447185a100b2) (w 0x237c0b1883f045a 0x152c1d88dba872b 0x1a642c882c70a9e 0x142436d86d51382))))) (q (q (q (q (w 0xf641ca88d28907 0x237c0b1883f0906 0x50a1cacadd11c6 0x39b442e8497898e) (w 0x1ff438d8a75010e 0x8b419e8627100a 0x170478f833107b2 0x390a043c0a711ae)) (q (w 0x152c70b8495096e 0x390a266c1870a9e 0x39cc2a884950986 0x61c26685031c2e) (w 0x132c0c688d08ab7 0x15442818e730986 0x61c2ad83c702da 0x182446f8087107e))) (q (q (w 0x3c7c46b80590bfa 0x1542043c16b11b2 0x37b4467418d917a 0x46406545d98cea) (w 0x11ac30a829f0bb2 0x235c08c8e30853f 0x11ac05386150bb2 0x466285887b09ba)) (q (w 0x1afe24a8a5510f5 0x342426e8b51053e 0x11ac33285c10ece 0x29c36f86870b2e) (w 0x236430a88fb11ae 0x1c8469686ea8df3 0x1d26284846b0cba 0x349c70b838d07fd)))) (q (q (q (w 0x18242bc854b0a9e 0x42c36c85ab058e 0x142468b858d0e92 0x233c23586750906) (w 0x15e61528e2c87ff 0x2a1441f805319f1 0xc1c1a7834b0432 0x19746a586eb0c1e)) (q (w 0x1fac3eb85791162 0x237c6ce88d90b12 0xffc68b8dcb1d7e 0x120c2f3850911ae) (w 0x233a1a7c46b0cea 0x1be446f85a90216 0x11ac33a86830b1a 0x5fc1c98e048217))) (q (q (w 0xc1c43d835319fe 0xfcc0d98bc51aba 0x164c468840308ea 0xe821ffc3a111ae) (w 0x1afc5a843a18b52 0x11d468484dd09ee 0x16ac33285c10ece 0x23ec2c6868711ae)) (q (w 0x234c1d088df0dbe 0xe8605388d90216 0xa9414182270b79 0x2d045cf8b8910f6) (w 0x99e2c981b304ce 0x35b21ffc3ff11a5 0x114443d89cf02fe 0x179c2c487eb0fae)))))) (q (q (q (q (q (w 0xfcc1ff8a191596 0x235c32b826711be 0x5ac46784750d06 0x42c46983a10366) (w 0x42e46c80a70d42 0x99e31982330c25 0x26cc1d0cb5111ad 0x1a1c4cd87c307ff)) (q (w 0x27c2228c0a70dc2 0x2362241c4e70cce 0x16f61838321117e 0x128c309ca8b0a6d) (w 0xf6c67446338cce 0x29a235fc173069a 0x235c4678b17168e 0x190432588d91eb6))) (q (q (w 0x268452684430366 0x232c3e187c1131e 0x1dfa320c61511b6 0x356c1768051170a) (w 0x6c418486470c96 0x293422389d10886 0x3872028c5a11342 0x1fe45798bab14da)) (q (w 0x19942e080510efa 0x168402c816b11ae 0x29c37288db1196 0x1f543b68c108dd7) (w 0x1cec33285c10aaa 0x6cc18988d7149a 0x36c446c858d178a 0x126437588cf1eb6)))) (q (q (q (w 0x236c4658537094e 0x190405386e50d86 0x25c3d0464191a2 0xd543b6805b089a) (w 0x15840d282e318da 0x155424487d50ac6 0xc1c52686650b82 0x2f1418a81b311ae)) (q (w 0x3d6c6d888d90b1a 0xf1c1ea88cf13da 0x232c35f883f0c82 0x234405386e50ce2) (w 0x15541418b9a8913 0x6cc46b8a1d0b82 0x3d6c6d888d90b1a 0x323c4024641814e))) (q (q (w 0x89c11b8dff107e 0x182c5c582bd059e 0x233c2d0816b11b2 0x5e436d85e70c82) (w 0x13a4342887b0576 0x234424484dd1d5e 0x1b9446986711132 0x186446b42bd814e)) (q (w 0x234c2d083d500b2 0x2612320c0a70946 0x2c2c4d0869b1d5e 0x17cc312883f0ff2) (w 0x29c2e086e51132 0x2f3445245f3844e 0x2e2c16746eb8ce2 0x179c30585f30df3))))) (q (q (q (q (w 0x22642d388d70dd6 0x3aa443d81790576 0x100c05386e50946 0xaf432088cf11a6) (w 0x1e8668082ce8e93 0x199c2e085f31a12 0x128c754887b0576 0x17ce20180a70dca)) (q (w 0x1eb64128e0b1031 0x81435a8e070d5d 0x235a3f4c2831716 0x21ec0bc85e70be6) (w 0x29c37284a31d52 0x1d2446c82bd0806 0x2d4463f45f391a6 0x92c06088190f32))) (q (q (w 0x2b7c4f88a4d06f6 0x1a6426e851f1ce6 0x17cc36b86db0d0a 0x2f1418a81b30626) (w 0x236c465874911b2 0x21ec15d86670ce2 0x29c37284a31d52 0xaf432088d30806)) (q (w 0xac18142bd9b72 0x1a41ce85bb0266 0x140c7398e170996 0x2b3c11f85e10db2) (w 0x19c405386a11132 0x2f4c3c086268057 0x8fe467871507b2 0x20fc11f8e710b75)))) (q (q (q (w 0x179c304802b046e 0x235c2e08db90c2a 0x6141678227014e 0x2d5413d802b91a2) (w 0xac1ca423f8ce2 0x169c46786810d86 0xaf446a8615047e 0x156c19e883e8057)) (q (w 0x15442a588b9078e 0x233c02c802b098e 0x29c11f86810b4e 0x89c46b8db911a6) (w 0xaf446a8185059e 0x21ec0b389948057 0x14c26e8511060e 0x2adc41f86db179e))) (q (q (w 0xb3c01582310c16 0xaf446a818511a6 0xf1c116833c8057 0x132c0b18551107e) (w 0x6f473988cf0d02 0x1b6c32d86991db6 0x2e2c3058bb10dae 0x1b0c05388990056)) (q (w 0x19c46dc818511a6 0xae15e88d511ae 0x30340dec2490af5 0x1c440d289a904c2) (w 0x59c6d58a3719a2 0x98211fc22d00a6 0x321a13dc265037a 0x9ec32681a51bae))))))) (q (q (q (q (q (q (w 0x233a181c261181a 0x10c02c809507ea 0x177c0028870867b 0x4a425d84cb021e) (w 0x6fc5b1410f8266 0x26a413282610606 0x39c3898711131e 0x19c19e810f015e)) (q (w 0x21ec0f6823f107e 0xb1415a82bb1316 0x236c46582a50586 0x36e40c286a11132) (w 0x235446b85c10cca 0x43e0538615057a 0x39cc2868d050a9d 0x11d42dd84bb0996))) (q (q (w 0xac46c816b119e 0xaf446a8185021e 0x632015c61511a6 0x11d46b683f30a1a) (w 0x196c5f2879e821f 0x1a8c2fe8d3b13fa 0x43c467816b11b2 0x234c3388899030a)) (q (w 0x4ba087c02b11be 0x148c10082c7091a 0x18d43758ddf0766 0x10a43cf8e09189e) (w 0x17f44508d3b0b46 0x235405386a11132 0xd347578c28831b 0xfa4739883f0d32)))) (q (q (q (w 0x1be20dfc3df07ee 0x20fc36b823d0c0a 0x1c443eb834d0af2 0x3abc4c28a4d0f5e) (w 0x6cc46a86711132 0x233c2d48db111a2 0x43c0c688d902d6 0x8fe469802b11be)) (q (w 0x39cc30285db159d 0x1a6467280df0c72 0x3bea06fc8990d36 0x8fc52681810e22) (w 0x16a40df80df1d5e 0x23640b581b3119e 0x237c08788d5031a 0xa52015c8d30056))) (q (q (w 0x2f742c440df8a3a 0x43e4d48a450af2 0x3ada0c6c46d1b95 0x228469d85a316d2) (w 0xd3c46a88990bfa 0xc4401086f4837f 0x315c2b88743190a 0x744326824b03de)) (q (w 0x1bf4595826315da 0xa9c15589a9148a 0x166466887110e2e 0x6344678059187e) (w 0x185446d88cb0366 0x21ec0b481bf11b2 0xd3c46a889901be 0x190a0f7c6710056))))) (q (q (q (q (w 0x20fa11fc4d105f2 0x1a6c26e8b0b0d7e 0x19c444c86d70db6 0x23540f788df0dca) (w 0x92e053802b069e 0x276c2ba80a501b1 0x16842518b18856b 0x11b423388cf11a2)) (q (w 0x115a15ec0a70dca 0x1b6432e86831a86 0x137435f43038ce2 0x5cc1ed82bd0606) (w 0x179c05388df0dca 0x23442d381a8857b 0x1f2461f8ce3119e 0x29c40288030e36))) (q (q (w 0xc0c31288d68607 0x146443d860f02d2 0x1a6c36c84dd0a3a 0x86415e883f1616) (w 0x19c444c824b0bce 0x23540f788df0dca 0x89c053802b069e 0x92e4bd834c8433)) (q (w 0x311a10cc2c50431 0x2d7a125c1690496 0x18c315419b8336 0x1bf43ff808912d2) (w 0x18e029822d0e12 0x30fc46c8f5b119d 0x18c3ae87170af2 0x92c46881a90b1a)))) (q (q (q (w 0x7bc46f86e507b6 0x23540b48219014e 0x262c14e802b069e 0x2bc07140639132) (w 0x72446880898372 0x359c3158c4705c6 0x263c3ff87c918e2 0x17043ac875d0ebe)) (q (w 0x236446b8e2d0cca 0x29c372858d0b4e 0x1a0c0b48c3f119e 0x11b40f788df0ce2) (w 0x23540b48c3f119e 0x309a15ec02b069e 0x16c4048085082e 0xf1c04a80911866))) (q (q (w 0x30fc467846d057a 0x23540b481350432 0xae4152802b069e 0x18c41f80670302) (w 0x267a181c8991316 0xc8408180850cbe 0x244467805b08da 0x16e1e383d5012a)) (q (w 0x163446784dd1749 0x103c0d48f5b056a 0x16c62388d108ce 0x26a43e6857911b2) (w 0x19c18187110e36 0xa74031883f0302 0x19c444c898b0572 0x29c0f788df0dca)))))) (q (q (q (q (q (w 0x23540b481350432 0x234202dc02b069e 0x13743e689e9188e 0x16461f8df70e36) (w 0x18e05386e50b42 0x18ac342820910c1 0x38b42e0810f054e 0x3d6c2c688d911ae)) (q (w 0x1f3462388d10352 0x26cc4d48a450ffe 0x1c4c38887170e36 0x1b94088867111b6) (w 0x5a403188cf014e 0xd3c46a81ef11be 0x72404440858056 0x15842b1862b05c6))) (q (q (w 0x39ca044c7df100a 0x9043318699047e 0x170404487d704c6 0x33ec2aa81b30cca) (w 0x309c2c688d911ae 0x29c20781a91eb6 0x1e82044c46d0ce2 0x1cfc4d981810b92)) (q (w 0x92c60b87c3107e 0x234433384a3188e 0xaf415382ab0112 0x232c03188cf010a) (w 0x7bc46f86e511b6 0x23540b48219014e 0x18e02d802b069e 0x1e3441187c909c5)))) (q (q (q (w 0x199c2518c170fd2 0x335a042c1690dca 0x1a1424a86631a46 0x22620786ad0d6a) (w 0x321c0cf80450499 0x98c73a8c7103a2 0x1f5c39c87d90c3a 0x224412881f0f5a)) (q (w 0x33ec0d986650b82 0x36e47ad88d911ae 0x29c46d88cb11a2 0x2b9c3f44089919e) (w 0x22433384a3010a 0xa0c5c58297040a 0xf6c41f8181059e 0x18c1ea83cd07a6))) (q (q (w 0x226446d88cb00b6 0x7bc46f86e50ce2 0x29c015834f11aa 0x2464468405b8432) (w 0x6cc31f8cd70f5a 0x236408e81210b2e 0x2e2c111860b02b2 0xb3c34285e70506)) (q (w 0x14740bc86d90db6 0x226402d887b0576 0x7bc46f86e50ce2 0x29c015834f11aa) (w 0x191c681402b8432 0x21742558af71372 0xbbc541405b8cce 0x35e45a181b105e2))))) (q (q (q (q (w 0x18e0b784ed04c6 0x10141e683d309fd 0x1a142f38b0f13ca 0x21ec15d86d90db6) (w 0x2c4c26e89a900c6 0x16742e0805b1622 0x19c436188db1196 0x21740b784ab087a)) (q (w 0x2bdc05386670dca 0x16e1a788d50056 0x36346be8df105a5 0x28443e4889f1876) (w 0x207c41184070e36 0x12ac3558b0f104a 0x18e33386e502de 0x28ec6238f3305e9))) (q (q (w 0x2a0c37b83cd0ee6 0x101c33386e502de 0x30ec0d88782810b 0xf3427f40898c9e) (w 0x2146008c4719c6 0x5bc25584050112 0x18c2e38ea70dca 0xaec28e86d90d0a)) (q (w 0x1b0c46d88cb10f6 0x21740b7843d0ce2 0x23540158af7014e 0x1d0202dc05b069e) (w 0x26cc3e686b10e8a 0xa9c15587130e36 0x2bdc02d8c1d01ca 0x12ac46d88cb0cce)))) (q (q (q (w 0x1b94015885d02de 0x16e053834f11aa 0x1a140728ae716a1 0x309c7ad841911ae) (w 0x35f429d88cf09ba 0x119c05386e50c2a 0x34f2031cf2d081e 0x349c34c833b068a)) (q (w 0x1f940dc8c931d6e 0x119c33880a70d42 0x18a042c1a9081e 0x16c4688085015e) (w 0x21740b780a70956 0x16e1a788d50056 0x9242fc8ba91ca5 0x43c1318cb50d0a))) (q (q (w 0x187c10889a9148a 0x235c66887110aaa 0x16340578059187e 0xcd40d48085119e) (w 0x29c25586c311b6 0x2354015885d02de 0x23640d98671069e 0x18e02d88df037e)) (q (w 0x63446787150531 0xac42e806311a2 0x16c46f834f11aa 0x234c015833680b7) (w 0x18e46788d100b6 0x38fa042c3691151 0x11d446a8af702de 0x29c468866700c6))))))))) (q (q (q (q (q (q (q (q (w 0x16c469802b10ba 0x27b46f38d7c80c7 0x5bc05384ab0836 0xac42e847111aa) (w 0xa94375411d80c6 0x5ac46c85fd03d2 0x16c469868100b2 0x23540b7841b13da)) (q (w 0x18c015885d08e2 0x233a031c11d11be 0x27f446c816b1b96 0x47602d88d300c6) (w 0x199c2018af71685 0x21a090c8d311a2 0x1b0c1ca80878bce 0x474031805b11a6))) (q (q (w 0x130c2868e72831b 0xfd42dd854f090a 0x8b472241bf830e 0x43c39781bf107e) (w 0x2e3443d81610242 0x18c015885d014e 0x235c08e88df1b72 0x3afc46c81b30ce2)) (q (w 0x43e02d818d119e 0xb1c5228d070db5 0xf740e8854f0e5e 0x39cc11680530a1a) (w 0x18c0df8a19107e 0x235c08e88df1b72 0x233c75f88d90366 0x43c34c865d031a)))) (q (q (q (w 0x153c1c684da83d3 0x27c40af84dd0b76 0x7a4468812115ee 0x235c332810f0d32) (w 0x29c350818d119e 0x234c08e80630056 0x26a4656410f80b6 0x7440d2872f05aa)) (q (w 0x8b40298ae119ba 0x19942e081b30aaa 0x6fc46b88d9107e 0x36e403188db1d7e) (w 0x16c469811d11be 0x12bc46884b1093e 0xac42e80a7021e 0x67c27e8c0c831b))) (q (q (w 0x17047608bc11ab6 0xf641848969190e 0x2cac3ff88d7045a 0x26a44d082df0dfa) (w 0x58c3888717107e 0x233c02c808717d6 0x12c44fd887b031a 0x36e40878495093e)) (q (w 0x1b0c05388db1196 0x16c469802b10ba 0x235408e88df00c6 0x12a41ff8712810f) (w 0x1a1434c8c93015e 0x106c2448eaf0cba 0x12ac372816f0242 0x47446f80870a52))))) (q (q (q (q (w 0x217402d88d300c6 0xae05386a10056 0x20b43eb87a91081 0x18e42f38a2f1066) (w 0xd3441f823d07ee 0x293446f87110b52 0x27fc46c81b30c92 0x238c27380a70dc2)) (q (w 0x3934149405b8056 0x2d4443085530956 0x235c45286650b3a 0xaa41568a2f0bce) (w 0x236c55189cd1062 0x139c05386e10d0e 0x38f46fa8bba80c7 0x126402887110efa))) (q (q (w 0x11443328495094e 0x27f446f88d7162e 0x5ac02c88d111b2 0x232c02d88cf1c4a) (w 0x238c27380a711b6 0xab414940518056 0x1f5c13d405b8552 0x173c02d89811066)) (q (w 0x236c46586ab0d5e 0x16c36640878d0e 0x2b143e085cf13ba 0x1b843438bf5177e) (w 0xbbc581410f8cce 0x193c07a841f0f16 0x15ec3a182630e3e 0x1e7c46f40f5855a)))) (q (q (q (w 0x1a0a08ec2270456 0x236408e81d30b1a 0x3d40cf85cf1cea 0x14dc2f383c7074a) (w 0x1f2468786cd0d1e 0x1ce44ee8a110fb2 0x206440f88230fae 0x5a40708087104a)) (q (w 0x1a1c46d88cb021e 0x19d401588e30dc2 0x29c333805111a6 0x235c06080b5017a) (w 0x15842a98102810f 0x23641ea87d9119e 0x2d443b389b7103e 0x1b84343859d0b82))) (q (q (w 0x2c2070c0a70cca 0x329422b817d02a2 0xf5c43d8307107e 0x29dc6618785078e) (w 0x236402c80030366 0x27f44678cc50b1a 0x38446f83350d06 0x103c0dc82e311ae)) (q (w 0x1b84057808711a2 0x19d401588e3014e 0x2022043c05111a6 0x35c0a880d51a4a) (w 0x109a058c45d08ae 0x100420788d105a2 0x21ec183817d0162 0x238c0d98cc30f0a)))))) (q (q (q (q (q (w 0x14446986750056 0x1640538665010e 0x26cc2af8aec8163 0x15c43f587e30e72) (w 0x6cc2aa80b10666 0x20fc11e89fd11b2 0x1b8434383c707ae 0x29c332802b11c6)) (q (w 0x38cc3e640b19e3e 0x1b8402c80b10a6e 0x29c043802b11c6 0x2c6133863a810f) (w 0x19d4043813b119d 0xd4a043c05111a6 0x291446785bd0b4e 0xb8c46c83c707aa))) (q (q (w 0x3843b389b71032 0x237c2ce85c116a2 0x1b843438665010e 0x234c01588e3014e) (w 0x235a043c8d700a2 0x233c22e83070f0a 0x330c43d8a3d01ae 0x386171840f0366)) (q (w 0x19340e381c10ac9 0x1c6c4c7826101c6 0x26c4419882b0fae 0x21ec66182af02d2) (w 0x117446b80d70cca 0x202407088d90652 0x35ec05780cd05c6 0x21742078cd70866)))) (q (q (q (w 0x125425184ab11a2 0x237a070c675014e 0x3d60538b5113fa 0x29d461f852f0681) (w 0x3d4412881f0e36 0xc1c46b80590b3e 0x103c62d8457119e 0x114a087c4dd0cea)) (q (w 0xc1c19088cf0e2a 0x40c467411d91ae 0x115c200865f15ea 0x207c5088a75023a) (w 0x43c46888d701ea 0x384043867509ba 0x1a1c370805111a6 0x3d6053802b11c6))) (q (q (w 0x173c2e6825f1c55 0x26cc41786ab0d5e 0x1fac3f187e70fae 0x1d62081c6650d0e) (w 0x234413288cf1cde 0x1a0c200840f0b52 0x237c363830708ae 0x40c45a85890ae2)) (q (w 0x236c46585930aaa 0x6cc33a80a70dc2 0x138427580f511b2 0x234c070808709ba) (w 0x14601588e300a2 0x1b2c41984131059 0x14602888d6810f 0x2774070c73d03c1))))) (q (q (q (q (w 0x180421440f5948a 0x43e5c5829d0207 0xb3a08ece631301 0x8f408e82a5021e) (w 0x57c0b7883f10ba 0x39e43888c3f069a 0x139c340816b11b2 0x1a8444c846711a6)) (q (w 0x29c01588e30dc2 0x2e2c42e412180a2 0x8740af816f059e 0x29c44c85e70c02) (w 0x29da09dc02b11c6 0x18e478f8715078e 0xac47186e10276 0x48446884a30662))) (q (q (w 0x1640288681014e 0x7e40b7805a8277 0x1a1c4db86331bee 0x16e25186670dc2) (w 0x1abc2cc81b30f59 0x18e414188d90bce 0x20fc11e8cb30276 0x21ec02d83c707ae)) (q (w 0x1b8434388db055e 0x48446884a30cce 0x238c0288681014e 0x8f4564405b8056) (w 0x26cc41f815f0d5e 0x272c4158d3517ea 0x1b84343805b1302 0x48446884a30cce)))) (q (q (q (w 0x16e01588e3014e 0x181c03d810102b1 0x8f40be8cb31716 0x5cc41f413b9132) (w 0x58e0b7885d0276 0x6361eb8de70a7d 0x4ec1418af715dd 0x58c0c6883f1966)) (q (w 0x16c26e84ef10f6 0x128c33386e10d0e 0xac47180510d02 0x164053812111a2) (w 0x1b2c2df89d280b7 0x1c444d989dd0d56 0x39ca09dc6870e26 0x53c0808bd107e2))) (q (q (w 0x22644f58067192a 0x39a0a7c2c7058a 0x19c0a78129015e 0x16461f816f10ba) (w 0x21ec4f582c70586 0xb1409d889909de 0x128c340805b054a 0x234405386e10cce)) (q (w 0xac47180510242 0x20fc0b9818c8277 0x238c25186e10276 0x29c09088d10056) (w 0x1aac6f485368277 0x20ac41889b30f92 0xa94162813b1302 0x1b84343868100b6))))))) (q (q (q (q (q (q (w 0x199c028802b11c6 0x29c09088d10946 0x1abc1418cb280b7 0xa940b98823107e) (w 0x21ec03a89f51d36 0x234c27384031d52 0x27b423686670946 0x1b84343805b119e)) (q (w 0x144053802b11c6 0x208c3ee806280b7 0x19244c288d91d36 0x27b423688d309ce) (w 0x18e05386e1119e 0x128c37086870741 0x29d47364121814e 0xcc420d8121103e))) (q (q (w 0x8ac315412187aa 0x2c0c3fc8e350277 0x47473c82a9055a 0x358c253849911b2) (w 0x234c2738451042a 0x16409088d108ce 0x1a0403183d50b42 0x238c37088db1196)) (q (w 0x237c02880a70056 0x168409d405180b6 0x18e273811c80b7 0x42a090c64b1961) (w 0x235401588e31d7e 0x264467413b80a2 0xac47180a70276 0x237c2d1810e8133)))) (q (q (q (w 0x1a1c350889910c2 0x14446a810b014e 0x235c141802b11c6 0x10455a413b8592) (w 0x237a020c5810b06 0x2c2c4678e6d171e 0x19845e18edb19ca 0x238c08588990cb6)) (q (w 0x23540c282cf0056 0x23b42a8414f80a2 0x53c02086810b4e 0x343c2f3813b059e) (w 0xa944d98b2b1062 0x21ec3d387ab1546 0x6141a8898500ea 0x26424a84af10ba))) (q (q (w 0x42c33980a70836 0xac471805111aa 0x1fe423e8d5280eb 0xdec3158bcb1c2a) (w 0x50c2a88e93078e 0x236c4658111098e 0x2d542c680591ac6 0x27f446f85c10cca)) (q (w 0x5fc053847111ae 0x3d6c467835110f6 0x42c339807511a2 0x14446a802b11c6) (w 0x20fc36788048133 0x14141e38e170c56 0x5b209dc54b0aa2 0x12542618bcb139e))))) (q (q (q (q (w 0x163404c885d0276 0x237c2e0866516aa 0x29c23888d713fa 0x233c1a8887b02fe) (w 0x19cc03a88d11eb6 0x235401588e30216 0x316447b409980a2 0x1c6c4d087d91c7a)) (q (w 0x1ab44128819103e 0x89c61b82cf0506 0xaa443d817f0132 0x170408e8351054a) (w 0x233c46b88df0cca 0x2d547ad89fd0b1a 0x232c03a88d108e2 0x19cc053868711b6))) (q (q (w 0x238c02888d50216 0x36bc16740758056 0x1a94087864d0133 0x7b40de413b8d42) (w 0xa944f5826104ca 0x217409d88d6829f 0x27f423a88cf16e6 0x1e9c3eb8a0b131e)) (q (w 0x100c44c89850f5e 0x237c2d18b5511a2 0x19cc05380750dbe 0x235401588e30216) (w 0x17fc739413b80a2 0x10426584bb02c7 0x3fc5c58281025a 0x21ec0578af70566)))) (q (q (q (w 0x1ebc38d8dab01ce 0x168c5aa88d1130a 0x3394119810b0ce6 0x8f441f80531132) (w 0x237c09d805111aa 0x238c05380750dbe 0x36b443d413b8056 0x4ec0c2817f10ba)) (q (w 0x237c2d18b5511a2 0x19cc05380750dbe 0x238c02888d50216 0x11ac4fe40758056) (w 0x238c02888d50216 0x1254065413b8056 0xa7c43d817f0a96 0x4ec46f85d90232))) (q (q (w 0x14446a810b08d6 0x2e5a065c02b11c6 0x326c05a80c10fda 0x1704454880b05d2) (w 0x232c46b840300b2 0x1d427a868711b6 0x29c36f80cb11a6 0xac47188df1b72)) (q (w 0x20fc1168bca816b 0x133424a86650b82 0x11c40b6854b11ae 0x29c02c80b511a2) (w 0x13dc43d817f09ba 0x36e406588d300ea 0x238c02888d511be 0x3afc46740b58056)))))) (q (q (q (q (q (w 0xac471810b016a 0x2b2a05ac05111aa 0x2bdc6a484bb02c6 0x1e8c2a6871b01ce) (w 0x137430c8af5078e 0x16446b859f0806 0x2e5c1878e8e8233 0x46425683651016)) (q (w 0x236c465859f00b2 0x13d427880a70d42 0x1c5446b8403119e 0x13dc43d817f1ada) (w 0x32c469807509ba 0x2d42d18b5511a2 0xac471810b0ce6 0x2762015c05111aa))) (q (q (w 0x198a028ce3d0896 0x274050845b0916 0x349c19d832c80eb 0x193c2038caa816b) (w 0xc441858e188197 0x4664e0899e8217 0x115a09dc3b50762 0x58e33a8467081e)) (q (w 0x192c22b83070ad9 0x142454e416d8802 0x6961b38358831b 0x371a0dec17315e1) (w 0x14da0dfc6030a32 0x368a0f0c4eb0792 0x288c31141e98652 0x225c04e82dc83df)))) (q (q (q (w 0x2c820fcc1630f36 0x2c5ff4209897e 0x10cc72584928433 0x88e34c8276843b) (w 0x1b64685822114f9 0x7e466b423f8d26 0x92620784671af6 0x12ac37086691919)) (q (w 0x2fc1ba424b8d0e 0x27744d08dea849b 0x3cfa132c4e70a7a 0x3620fdc27303f6) (w 0x142422b8bd9082e 0x2e1c07342678cf2 0x9de05d886684e7 0x6c179427b91a6))) (q (q (w 0x60c2638a708527 0x108c1c182d2853b 0x192c5b2429f884a 0xaf6212864f056b) (w 0x2302162c21f0fa1 0x31c5bb4015802a 0x100c08240c79612 0x25cc439893d05a3)) (q (w 0x12fc10c42d3925a 0xb7e20884370866 0x378a17ac1871b7d 0x177468643038176) (w 0x26041088d0e8623 0xcce07f81588423 0x3cf219bc6f10029 0x140c25c433d898a))))) (q (q (q (q (w 0xd3e33485b6868b 0x21fa129c41504a5 0x1434785435188e2 0x4ee28c813a86b3) (w 0x3c1a104c4110411 0x8c016436989aa 0xdd63728a34805b 0x367a1cac3e31aa1)) (q (w 0x19a45ad439d8cd6 0xe9633d88cc8743 0x31a08cc5190231 0x16c41c440c7851e) (w 0xf6e121840c8713 0x2ca21efc2e91275 0x112447b43e98b26 0x1036332863c87ff))) (q (q (w 0x3a02209ce85197d 0x199c0f343b7876e 0x10562248a6883cf 0x32a09ec5a10279) (w 0x16cc4fc40cb85ae 0x30c47042d78b6a 0x90c7508262883f 0x109e5108aca884b)) (q (w 0x1e4a214cd3b18dd 0x2182224cb6d17f6 0x1aba228c6870dbe 0x314a229c68908f6) (w 0x24921f0c3ed07c2 0x256223ec935022a 0x962244c0230dbe 0x2d42245c2430cd2)))) (q (q (q (w 0x732249c6870dbe 0xa3c4f341cd98ca 0x9ac13044cd8cd2 0x11c4083426d84da) (w 0xfbc65d4107898e 0x19c09744e387c6 0x13b615b89eb1716 0x21e400d801716c9)) (q (w 0x6cc6168a8f039e 0x5e0d185550486 0x13d625b84c31975 0x13f227fc0cd175d) (w 0x98c22183a7041a 0x26a44d0844513aa 0x6cc65744fd8486 0x111422184ad093a))) (q (q (w 0x26842118c2f04c6 0x1c4c3888a0b1352 0x30c12186670806 0x28fc64d8c6a8a47) (w 0xc643a987771226 0x6cc0e083a7158e 0x268413184450886 0x90c20188e51352)) (q (w 0x148c073804d1292 0x30c48b8115123a 0x7047508cac8633 0x1e645638e0d053e) (w 0x39c02683190e96 0x90c06185231292 0x199c20188e5122e 0x110a0e0c115123a)))))))) (q (q (q (w 0x39a18cc445195e 0x233a060c04d0182 0xc7c5d9454d8382 0xf9c196431f8a16) (w 0xd9c2a3872108ae 0xcfa2adc65d0ca6 0xd2219fc34119da 0x16a469843498a0a)) (q (w 0x15865568ac68abf 0x15b62a5838d0a9d 0x2ef2225c44b130d 0xe4c67f45718b3e) (w 0x2fc1ed457586a6 0x1bf43ac8a2d1c1a 0x98c1edc75d0fce 0x256405382430af3))) (q (w 0x3afc4b145818366 0x104479045818b02 0x22e421a843b0716 0x21d40c284c70aa2) (w 0x24bc35b80af0176 0x256406981a30cda 0x16d62c0891d014e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980435031),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1966243),(11,38387674885820569786744885),(14,59380540940341),(15,1477242805553799236),(17,16979599447),(21,52),(22,139103723774005),(23,139102516740183),(26,140195182403647),(29,6494006103054195196039),(32,9076870068535266394289),(35,463910897149280263),(36,12101532534548367704071),(37,9408875428115404546150),(40,4280059004100794720276),(43,9335137985916090704029),(45,111225898279994890608255021),(49,4722938508748308275262),(54,9408979023553701060770),(55,8302034751047723458720),(57,47522051017484428944849675546907615249),(58,609134811717862121814629720211),(59,139104999874717),(63,609136323133382041685091147919),(64,67),(66,2596457946922069666610437853691977),(67,316951037953331121976131436582),(68,5570297863),(76,1396219250390335538),(77,15827675737901775355923),(79,4462669911486872350414054800662668),(82,6936696433976968110220),(83,1015860),(84,1387164214594281522),(85,60450460408816211336028227),(88,76775681939149551442723022),(90,5172623584951930333818784113606856),(92,188022797328471),(96,18791178245),(98,1035913683048079393),(99,576529477484847133),(101,93695662112728989416390660),(105,55531042054197),(109,139104060407969),(111,77078097884002593556127901),(112,19185017532748789600633554892381428970491161101379034101121090),(122,2531778426083681900221251404773470902758985703825022189634),(125,47525620721578902731620967330032533518),(129,76171219011327284965925036),(130,4612068869479248314397),(131,1148541614333091997),(132,12987512200983682351136),(133,262474421489152474352848510994),(134,7379269648765816537155),(135,623994626140793125587750502557),(137,188025011920983),(138,16979255381),(140,9408911453064871403718),(142,4722938508748106948670),(144,115154464449364470646071364),(155,1261060126694170644),(157,1148536666665394383),(158,539068416287035532449596773375519211667514),(160,1148557009375191202),(161,1013431976714764445),(163,68010268680583499658551447),(164,67405289081771194986889352),(165,62871706577752443885592712),(166,1139528917520589001),(167,767580556542283579481741475844),(174,127006949040225),(177,122060220833990),(178,881479806750249125659288428580),(181,6912925769),(182,7261711771709979369254528056352851),(184,1080973868241920017),(196,767554863031216586732395970564),(197,38690238350582458104586260),(198,77078356133924276428005582),(199,9335065929974206136480),(200,15237573618615762698299),(201,1351812),(202,1013428677844271263),(203,7708157487304587255853132758491209),(204,38690312209626244867072031),(205,6936768500366360551461),(210,1144037465621373086),(212,15571017941),(218,262474420603587145679784525828),(220,118211795779732),(221,5152341178370962201361577613508743),(222,12987079847173117689873),(223,1148557009375387855),(224,900767759934750773),(225,188022797295635),(229,129359785628248726321930260),(230,93702671961027249285939236),(235,37480611392548597035008028),(237,139101979844765),(239,1540300898059345990),(240,106390195064580722184020041),(242,11363757363134139375652),(243,21270183501185594708872706897444372500),(244,8523368657784918950023),(245,102266259734690),(247,108505815185863076356096080),(248,170432825565231),(250,76776124611458376775385220),(252,8191322759755786788996),(253,105016045478050),(255,130304879992992),(259,10920940921527537672239),(260,9224371956382870790301),(261,13503521126143398363185),(264,14093889002893778599983),(266,4685981958111478079561),(268,10470203527),(270,340319257460493890709275695937201821098118),(271,80273342496881),(273,77078097879507244292989134),(279,1139534415213011144),(282,6936836653536546731024375380779012),(285,72845197002109745213046920),(287,9408979023552426246306),(292,999920077985456290),(293,38388006895683748143300637),(294,1769950940997263366),(296,74357239914028594649227399),(297,9076811514592278274183),(298,1387141674136010772),(302,16576921686),(303,170428396429350),(306,1022644862644788687788525084704),(307,77077323008161509486608518),(310,20804247611),(312,126941712344346214680379418),(313,153945050841108),(315,963856087936049173),(317,117658213859349),(318,1144046262788087982),(320,1022421581635739802),(329,11953868503918762827785),(330,77078097884006441846825117),(332,436895897998622749),(333,106390195001530326393815069),(334,1013427027636887697),(335,56494542827986648748514142050712600580),(337,9076798003793396162710),(344,38085074311364760144543774),(346,257522056610770156716539805716),(350,6896306498766480087492445184753684),(351,17614238568165740544017971682778382365),(352,139650795937950),(354,131951194325124),(360,4612077878327770497053),(361,623994323245169848737755209778),(362,262474421489161483201370275844),(363,229255355736146),(364,11363649242107861958661),(365,188024743452742),(366,896305396087570564),(367,986407079945732231),(368,124826203083700328628674619),(377,11953868503918762827780),(378,1013428677844263057),(379,11953940565911115702276),(381,72846340934460285912645768),(382,12618144956902162350131),(384,112163609419908),(385,1261037034668171272),(386,116561924366468),(392,139102986543277),(394,57181517570055),(395,126034501659974902866935813),(396,6936846558568128991572802887286790),(397,12027736550504854511622),(399,8302007728900068868255),(402,23112671029202437314668662215748398775233290076196),(405,963883583378350214),(406,1035941177416278150),(407,1035950524204638342),(409,67102393593621030745907342),(410,135256105197769),(411,17114095718),(413,9076798003793396162695),(414,1139534415615606868),(415,6653432566578965862610439078215684),(418,1148557008301678808),(419,76473413541209353595003080),(420,8302021240249243664543),(422,18791276561),(423,14020102025498287628341),(424,1013427028241186973),(427,1148557008301646014),(428,1148544913673707727),(430,68623991745296173017468281411783376900),(434,15053020595190753755202),(436,9334975841486903722141),(438,419248647587067170928275128061873673764880),(439,1071984270166876257),(441,115457138711704185628008527),(442,37783101282034715055530057),(443,8302003224201131188381),(444,119860593524899),(447,69292256807205571728209434992437534756),(451,12581165904211053289492),(452,33854018585804027250196524),(455,131956832010345),(458,76472860107361394892087380),(462,107598235323386772274618404),(464,1387177408264028205),(466,69823657410009289765150852),(469,34088417484829),(470,124826313813712612855767113),(471,423386196279033876),(475,34730280319139297086324912641604313245),(478,8855419053362740609158),(482,8892371093253319286929),(488,3837283095438648672264),(493,1400676115739484210),(495,126034354072506568654004260),(496,1085491219885858916),(500,3800484180133484576788),(501,277331515939669825596911108140),(508,13134550210374361849861),(511,14648255077280830267396),(518,126035239624313446041354293),(521,626472017708684324443113701564),(522,7221384604042931439805398319177732),(524,9408965509455546138830),(526,3431418694817707868166),(527,138546787295253),(528,1531274456545656852),(530,2353021987538277876472970360438804),(531,9298244511517264969925),(532,9408924972660920287394),(548,4650267540636868263155823890742109337513639986),(549,187472437387317),(550,1751936540138848260),(551,12655015937497543360562),(552,14020097521898996146236),(553,114852675792886372714111036),(554,122608969900183),(556,999917878962077846),(559,9408812373322373521543),(574,139102583947364),(575,12987084341976249294928),(576,10404391531424638009371),(577,38388006895682650913808404),(579,28789866504),(580,581034178503278679),(581,1387177408733814804),(583,628950012817080541043446350025),(585,14020097521898996146268),(587,1013431976446304413),(596,153938137686036),(604,1139534415682822360),(614,1387177408264028189),(620,5111763974927156791759565879345288),(625,8302016732800453058632),(630,544751349470919662742692642961),(633,423386199231971335),(634,8302030245798761529416),(637,2150173131189928875084353894891550),(638,68623545455525960599561125613449682988),(639,990910679572783251),(657,84931650991375521872937013),(658,153937332576288),(659,5152289178844166540922229622423713),(666,8855450585157538005193),(676,1477237857751474244),(678,109957001945160),(683,222108194734179),(684,131957301747884),(685,621515421257923492424256774349),(686,572004987136548895),(687,132506252402889),(688,1387247232017408053),(694,1013431976446238880),(696,10920927395334150553608),(697,1612349146718330950),(698,70125851971423153459634374),(699,8302021240249378316448),(700,463926290513543206),(701,32038969451238373051219972),(702,314470925711973424698256162824),(703,1661885440325894152),(704,138553566240892),(706,1071984270166769830),(708,196819964190821),(712,1013431976379171014),(726,67797767510161628064445292594118279200),(730,138553566363772),(732,18777495616067495222851165422361100332),(733,9408920465212263964832),(741,76472860098353096193310920),(744,2596428234849711257023324615229513),(745,13208332683066888069164),(746,307042076661112988414421516332),(753,131957301805228),(754,138554371571884),(762,581026481250803765),(763,13503521126143398363182),(765,13503584176538181550126),(776,1144046262788145326),(777,2596457951153752739106110466293820),(779,1080994216388575392),(781,169331569164341),(791,8892407134143825543328),(792,9408947495606993428642),(801,990909030104375492),(804,4722938502151641219159),(808,139104999932065),(810,14020097521897922011165),(812,9113547359708362563741),(830,14093884498193834369118),(831,8892344075504718635209),(839,1720445434923302971),(840,1387155418501308469),(847,1261061227682373663),(849,140203907670242),(859,522457692506456084),(860,10604437637),(863,576522881220722705),(866,9371527023073199710261),(877,140203706269886),(878,1135017065582338117),(883,9335043411976606220476),(884,2810165),(885,9408911461862038028385),(886,1769950938648330244),(887,1787965337157812228),(889,15237379927543069704211),(890,1823994134176776196),(891,1842008532686258180),(893,972894631594008597),(894,3481897),(895,454903698095915040),(896,1261037034869424133),(897,3547445),(898,10920927395334150471688),(899,3837283095438514454536),(901,93696400077055434808459294),(902,56628405862429),(903,103364830945329),(908,3514649),(909,3547417),(911,3318043),(912,1130525566757953671),(913,3514653),(916,3514655),(917,1878056573507878932),(921,3023145),(922,20804182054),(923,20737048614),(924,3547433),(925,14352044320389790793794),(927,1783483730447679532),(929,1819512527466643500),(930,1842030525603495980),(931,15237587135462965567582),(934,2531609),(935,940873120095352198416701169733),(938,115154169283443240294711316),(939,2548009),(941,3449143),(944,8302007727800557576352),(945,14942340130748496445506),(946,990910679573217301),(948,103365905481791),(949,454916892235546653),(951,3252549),(952,38387305919405100231991316),(956,111225898279995991730552877),(964,1044962122310475873),(966,14610298737421724516418),(967,1032561983153131928835169337394),(968,14832672917),(969,15385134060406556999730),(970,15938536382617843548210),(971,15790962430028167135282),(974,3468267136524231106586),(978,841834288699143239014478413833),(980,3449175),(982,1715931938147852326),(984,56826646995409805427251419695739355140),(985,80273342496868),(986,900800198816596040),(989,626470506219228777598032273553),(990,9335137996364336988305),(991,954843394345042004),(994,990912329042010308),(996,3514721),(997,1134987379439861884),(999,522473085669212179),(1001,963850593599782998),(1003,3547447),(1005,3481957),(1008,3449191),(1011,3481959),(1015,2271899778577775274351287710793772),(1018,1035908187637710950),(1023,3481969),(1024,1008886589873487968),(1027,15237560107816880586802),(1031,1139528917520547997),(1032,309519165997544756919897989124),(1033,1139543211641258146),(1034,126039851738175487900819476),(1035,13134568226422339960885),(1037,126035239624324992524320828),(1038,227056064118871),(1043,115759370103550851404333136),(1044,419247152002633912475140212974032112369668),(1050,1265567024185491476),(1051,3726481021159518404616),(1054,126034796825896133218549796),(1057,4722929494952251981877),(1068,139104395829405),(1069,3991987215781190081523141789265487285484634156),(1071,981901280825409620),(1080,8707709976289488240772),(1084,1391668916484743172),(1095,13208422760010325221414),(1099,122060220833942),(1101,572004987136524319),(1104,1148550411634589793),(1106,1071984270166999137),(1112,140204511576254),(1114,1612358493171146853),(1116,1013430876934627488),(1123,1720514704223068254),(1134,770037394747716157782482468902),(1139,1139548160786137292),(1141,9335133486168378351764),(1143,9335133488917157421204),(1145,139101979844796),(1150,13208337187768711503919),(1151,89767464981835224367890480),(1153,38689795678274732819775505),(1155,37783101282034714451451974),(1156,70377267716127),(1157,2353026940507877404982411127980052),(1173,106390195001530327535157321),(1188,18790645767),(1194,555397317357814419137704059915254924689474),(1199,1148557009375518882),(1204,1333127619088252945),(1206,15348159491521852506119),(1212,12618036868861838114889),(1213,2892057),(1214,38689205319407377898962952),(1215,238049972265013),(1216,14093889002893778599998),(1217,14093889002893778599967),(1218,188022797295701),(1219,153937332740149),(1220,153938137612305),(1221,140200551743650),(1222,14093889002891698135102),(1223,3416421),(1225,423386198426517524),(1226,423386198426517512),(1228,1139534415280120008),(1229,106390158108042179981795401),(1230,169330495422517),(1232,3383639),(1233,140204712763580),(1234,180875971715142),(1235,1013430876934635709),(1236,3383607),(1237,2547993),(1238,34088417493012),(1239,46733405364256),(1241,3416445),(1242,3121505),(1243,2596457951153752788647355769126992),(1244,2596457951153752788647355769126944),(1245,316950433490380778416003194912),(1246,6287861445940965769256792995545094),(1247,14093884498193834369086),(1249,93394057986749173678776356),(1250,20736802824),(1251,423386199231823880),(1252,3468379744109852885009),(1254,1544805049455853630),(1258,20804255797),(1259,140204713017564),(1262,3383679),(1263,3137917),(1264,1013428127551529110),(1265,3121521),(1266,21270183535851543029125133690326450256),(1269,105014904504479),(1271,140204712886460),(1272,4280068014048962846740),(1273,1148557009174143191),(1275,3137889),(1278,16175128792),(1279,15503917257),(1280,1008925070632681544),(1281,3449141),(1282,1148557008704086178),(1283,2548021),(1284,111230030418220847813369929),(1285,3416405),(1286,279806487847947183247622979588),(1287,1040449725718405270),(1289,940942028977764200924332826669),(1290,115465033922674082192277591),(1291,67797767510158001028691497626867335197),(1293,140204713017532),(1298,262470492037476332793191841836),(1299,1139540462392541341),(1300,76472675513805021669228689),(1301,9335025395928627650708),(1302,3416373),(1303,14093884498193632993367),(1304,10367592619970448998420),(1305,9372080965826292457557),(1308,257522057164249056065618214932),(1310,74356907868128918866485383),(1311,3514709),(1312,25692699239112873404039188),(1313,139102985756733),(1314,3383655),(1315,4722929494952386535477),(1316,14093889002891899527230),(1317,463926291654541365),(1318,227055460081702),(1319,15384967400829514850324),(1320,1148557008301629628),(1321,8302007725051375820960),(1323,3121461),(1324,38690238463179045388828701),(1326,93394242494730004807254076),(1327,2596457951153752716569418014162964),(1329,2531625),(1330,5152286701149998147341654684778638),(1331,316950433490362739825284775965),(1333,15571149016),(1335,2271904730338006202848682145497134),(1337,30528955852337956301996040),(1338,3449161),(1340,2596428235151942702909336152440840),(1341,2596405950115504647231149126713352),(1342,1148557009711120606),(1343,3137847),(1344,38690312250153691563573286),(1347,1661885440325894180),(1348,2596457951153752811165353905881165),(1350,2596457951153752739105010149195808),(1352,1400676115739746357),(1353,9076770979995400183955),(1354,69518990471414868764696626),(1355,2793801),(1356,1139531116677685405),(1357,170428463489062),(1359,14130782474546442895440),(1360,88517128732700),(1361,3514711),(1362,2810167),(1363,10920940921526195453990),(1364,106390195055573522123956256),(1365,12544222866021097578525),(1367,4686035998005317124127),(1368,2596457949340068861777887034310688),(1369,9408924972660920205478),(1372,12544308438262509625364),(1373,4722929494952251924509),(1374,4868332964281059952614886513688712),(1375,169876694138888),(1376,11678310534),(1377,9076870068535266394286),(1378,2596457951153752739106110466129952),(1379,169330495365156),(1381,9298244511517264969932),(1382,1080973870121197640),(1385,522451645662404628),(1386,106390195055573521922596896),(1387,62870636653085369849487502),(1388,572004986129915935),(1391,423386199231971366),(1393,130305551278227),(1396,3514697),(1397,1076479072627450006),(1402,12544240884268099321929),(1404,995412629462950021),(1405,1477242806694649926),(1406,38690238328064459967733780),(1407,117653515968549),(1408,13134969048988400787509),(1409,314468809833471633322033012780),(1410,109956867596293),(1411,2596405950115430860254854154289160),(1413,102266460979345),(1416,124524082349799007863873556),(1419,16107765865),(1421,2596428236361126799469441429405728),(1422,8523409190731657134287),(1423,1333121019938250790),(1425,1148538315798208669),(1427,1387155418031472676),(1429,3481929),(1430,2695449),(1431,31435023117833409923285000),(1432,7010609527005029597329),(1433,572010484694687775),(1434,900799097895395409),(1435,1878051627853185044),(1436,1842008535035191302),(1437,68010268680581851062206621),(1438,1535774205734699044),(1439,972895731307806868),(1441,4280059003001081430036),(1442,10367592637564782788628),(1444,1148557009711120574),(1445,66499000599473590939918484),(1446,20805312550),(1447,1139506924200648861),(1448,114852675792889672457035868),(1449,9076811516241478590614),(1450,135255501316309),(1451,114852675792889672456642605),(1452,14094388902452416749655),(1454,316951037953344634974104174639),(1456,4722929499898980507677),(1458,257522057164172478927826354196),(1459,72543851193610551338541168),(1460,1085498367650930864),(1461,8523404687681584226503),(1462,1860050424959746098),(1463,13208364209916567248966),(1464,10367565622565296332870),(1466,115457138711704186299146334),(1468,8892344072205713907872),(1469,314474553079809160784370073648),(1471,12581147876616525348872),(1472,1387177408263913501),(1473,9076811514592278274246),(1475,13422952457),(1477,103915527094429),(1481,3579091736497408614429),(1482,314470321470415540720478142508),(1484,1032480683002407281767987511332),(1486,316951037621262697704135925808),(1489,3468379732013882802196),(1491,9335065929974206242976),(1492,309521885896220999690804895773),(1494,140203907473567),(1498,8892344072205848141984),(1499,8302021240249377882269),(1500,9408920465212465315952),(1501,99136086640987943144554504),(1505,75564874335441879278280861),(1506,57181517570118),(1507,8855473099851636269140),(1508,8855401035659521876039),(1509,2576175539736601708340870654853168),(1514,16174997705),(1515,235851753881617),(1517,62871559003799854343397511),(1519,13208364209916567396390),(1521,911162559226249511320073068592),(1523,414377899525931028),(1524,9408947495607328972962),(1526,1080980468465827889),(1527,1080973871395962929),(1528,1144040757645901877),(1529,107598678099293235464142884),(1532,436895897662758920),(1534,123314603042287727034376258),(1537,3726683702386955296788),(1538,8302034753247149416649),(1539,76473413518675958738165908),(1540,3023129),(1541,628947897750361596845895303334),(1542,20804255763),(1546,1148555359906750654),(1548,8486403073003550941265),(1549,1540401502702059582),(1550,4280059002999739252756),(1551,140204712845471),(1553,14093889002892771991583),(1554,140204511314015),(1555,9408812373322977894601),(1557,85772041625732),(1558,1337638915230441525),(1559,20804157447),(1560,1144034165945630846),(1561,62871559003799854209179781),(1562,1148521270884958367),(1563,1783487581959700529),(1564,106390195001530327400816672),(1565,18790744071),(1566,19931742246),(1567,18791079968),(1568,88521222373392),(1570,106390158108042179981680672),(1572,14020102025498824892508),(1573,114852675792886372512530491),(1574,4462669911486872354917104068214924),(1575,1148521270884950173),(1577,119860593524836),(1578,76773726314028768258408464),(1579,33853833920188962826453008),(1582,25390246441303524251942918),(1583,65289853518031259083923588),(1584,2535563663694314068745031096877060),(1585,13134604256868827963428),(1587,140203303641303),(1588,981897982156275909),(1589,6896281739058667973788143892611076),(1591,9408924972660920287408),(1594,9076811516241478590662),(1595,1148550411634589886),(1596,15385107033861393260580),(1597,1477237857751474246),(1598,945892580209095124489345818656),(1600,99135754568059523376398344),(1601,153936527097876),(1602,12101532540045925842961),(1604,454903698096013332),(1608,115457138711704185225207870),(1610,72845418376549429549342860),(1611,139103322153160),(1612,8043748802220925706402),(1614,111225898279995991260733488),(1615,981902380337037398),(1616,9408947495606255190178),(1617,15089819494550180372486),(1619,63145550647122476612680803369643114532),(1620,126035128849273411609174061),(1622,20804059155),(1625,1085471976418697361),(1628,93695662027146852265459733),(1629,981897982156275784),(1632,1400689311489990687),(1633,572025878662660127),(1634,7969952822025300115588),(1635,2555846082668395372912200869314599),(1636,65894427121819315724681364),(1638,1873559574372712465),(1639,122408425186410819356295234),(1640,34087410860040),(1641,119688342092277903713206338),(1642,8228216247351033626654),(1643,120960709206164),(1644,15571017929),(1645,1914087018787536904),(1647,20804591666),(1650,132503634845858),(1651,37783433354946639397535773),(1653,38689795628729637749915668),(1655,1080983771162443888),(1656,9076811514592278274198),(1657,74356907868128919269482655),(1658,8892344075504718643407),(1659,8080646798916378140820),(1661,1884387),(1662,227055460081726),(1663,70125667485965818562945222),(1671,14093889002893778731102),(1672,1148557009375371469),(1673,72845455265533977341075596),(1674,139104395952301),(1675,17114661080),(1676,1387137825308385300),(1677,1144046262788169902),(1679,9076770979996205047879),(1680,130305551278212),(1682,7674638256168252850309),(1683,1148538315999994054),(1685,1076486768202145926),(1687,4564077015301645584507787325751447),(1688,15571099863),(1689,170432825565215),(1691,8302007724501753921695),(1692,2576175539736601708340871393149008),(1693,1148550411634221218),(1694,631424986976117399559463297158),(1695,940872213290279993158461399100),(1696,188024743510103),(1698,911162558709718157058575302673),(1699,4990042280206309504225034221305990),(1701,9076811512392852299977),(1703,115457138711699237221589071),(1706,9076770979996407218326),(1707,140204712829085),(1708,15385071003414905135124),(1709,56826646987983072070380302455825514500),(1711,8560329699926614810820),(1712,140204712902846),(1713,316951037621262697704135925768),(1716,38689205319407381858934816),(1717,4722929486155488092192),(1718,1085491220154228896),(1719,8892344075504382976160),(1720,12544308439912179998740),(1722,8855432568010047725680),(1723,4103511361706824297865518482581042586588905538),(1725,990910679573217413),(1727,12987084341976316379165),(1728,29058400276),(1729,20804591669),(1730,1013431976714698909),(1731,29058981941),(1732,153935184920605),(1733,114852675792889671047356461),(1735,139104060465309),(1736,8265145769249180598430),(1737,126035239624308495621701677),(1738,8117540287063193264261),(1739,900806797362266145),(1740,1148555360108077278),(1741,1148548761964372158),(1742,131957436235919),(1744,93091568137790504300855325),(1746,139104060407965),(1747,36890458415884101869809691583304491140),(1748,1013428127551529120),(1752,140203303542985),(1754,76473413541211550940110996),(1755,1139548159376588957),(1758,1139528917520195732),(1759,8302007728900203085969),(1760,2924853),(1761,71939609662750368669941926),(1762,9076770979996205965462),(1764,1040455223679312073),(1766,8486484173537817460935),(1767,1139534415481471191),(1768,4722938507099443208239),(1769,9408879927867479834831),(1770,115460643597584540124455015),(1772,15571026135),(1773,188022595969055),(1774,102763306875732796166021140),(1776,77078319244940828550234284),(1778,9076843046386605293731),(1783,16108069005),(1787,4722803383715915964448),(1788,2941237),(1789,108202698242201285311119367),(1790,140204713033950),(1792,16576921702),(1793,8892407130847169839230),(1796,77077913376015167102664861),(1798,1387164214124494868),(1799,86871887847441),(1800,116558701961237),(1801,8744747577974843482260),(1802,2150173130585465956269840052797468),(1804,262470492295739760873408970758),(1805,66498890031625530464845957),(1806,61151911484971802054776107259610660942),(1808,21104030009139818081447655068085469228),(1809,262474119257666047147497807878),(1812,170431215026229),(1815,153933708402696),(1818,309519165997544756919495245870),(1820,140204511707326),(1821,4103511359879034376757657827126801516070387756),(1822,18791079956),(1824,572013784303312944),(1827,3837377663882857152520),(1828,11678310551),(1830,107598678058756990325727277),(1831,1135026966690889852),(1832,1333122669205651492),(1834,279808000370424893023302664236),(1835,1477290086768582729),(1837,77078097870500594793889958),(1838,106390195064580722184085584),(1839,107599010140684363212816420),(1840,279807395833728110513388732462),(1842,1035947774888738918),(1843,1080952431926181916),(1845,88521356574736),(1851,123151745458197),(1852,124830151204862554710745175),(1853,6711582741),(1855,1477242805083996177),(1857,12544240880419003080724),(1859,9408924972659376521391),(1861,911162558709700142109169156143),(1862,107603142224867673034735652),(1864,115457138711704186298810415),(1866,93091568245876895357747245),(1868,4685936921014887161876),(1871,74357830281905344559308966),(1874,38689795655752885721489440),(1877,1013431426018943123),(1878,140204511576223),(1881,115457138711704182876135463),(1884,9298240000214143328352),(1887,15503990985),(1888,29961965646353279914391515904291907012083186728964),(1889,20736901140),(1890,2535563671855448907461402672087084),(1891,38085074311364760010285086),(1893,767560909431238123600568746014),(1894,12987084350772745043985),(1896,169337474949173),(1900,463918595878305799),(1902,2150175606465360032561456377667590),(1903,8117288054694178029629),(1904,96767761178685),(1905,37480611392548597034950684),(1906,37480611401557445557133340),(1907,9335137989765186732189),(1910,8302025743848468717727),(1912,391858252457328647),(1913,140204712886429),(1914,9335133495514562396317),(1915,563012082741321781),(1916,1148557009710866622),(1918,423386199433322528),(1919,38690312209626244867145781),(1920,51682885673013),(1921,594279228978057636565531295941),(1922,4686036006804967432286),(1924,1540282755446333513),(1929,311994441502579288907440308268),(1930,11363716796102272516101),(1931,124809201172684),(1932,9408852906269178667168),(1933,139103456428220),(1939,1139542661885812940),(1940,1139529467276009619),(1942,23689691156),(1943,139104060350621),(1944,1148557008704340130),(1946,76473450412165205803139229),(1949,30831113605845255811284996),(1954,1139532216055480348),(1955,1139534415614607388),(1956,14905446626656480772125),(1958,114912388489348),(1959,11363716799951167463444),(1960,11474451344426820943934),(1965,15503892681),(1967,14315123807345938309124),(1970,1139542662221308052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569906 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c2dbc0d312b1 0x24742da8471125e 0x193451c45818b02 0x165c5f145b59482) (w 0x173e0b488928b7b 0x4bc0aa848509ad 0x1c6c3e6826489af 0x19c11d42658e22)) (q (w 0x1f5c4ea80a68477 0x1bac15289850f5e 0x25cc45085fd09ba 0x16044a689590b3a) (w 0x6cc21240a78b1a 0x176620f84258cde 0x29c4b1859311c2 0x3832053c90512d6))) (q (q (w 0x107c12189850dd2 0x29c4bb84e711c2 0x29e4ac8581129a 0x884195803f14c9) (w 0x1fe13e83bb00fe 0x88657a8edd1d05 0x29041778e230889 0x255412184031946)) (q (w 0x268451f896d0442 0x15843a58753145a 0x139426f89590346 0x100c482896b1e02) (w 0x19bc0538581129a 0xbc443c422191c2 0x6cc548826284fb 0x6c14f432b8486)))) (q (q (q (w 0x1bf451f8cad039e 0x1d2c3a887531352 0x6cc3378a4104b6 0x107c20182431db2) (w 0x238411080a70656 0x176200dc22102d6 0x25ac110801b0346 0x192200dc8e1120a)) (q (w 0x2d0a053c4e70dc6 0x17f437542218cde 0x1a6428b86d8853f 0x258c10a891c883f) (w 0x10142038e188a2f 0x21922b0c4210846 0x2bd22ecc863141e 0x34c46945db8c96))) (q (q (w 0x177e02c897c8bbb 0x137c1b28bfd1551 0x17922d6c5ad09ca 0x842100c2010736) (w 0x169c6af421189ce 0x30ec62e80e48737 0x17b40d7856e8bc3 0x17b61848c808bcb)) (q (w 0x17ce4d489a11835 0x154217fc2ff0875 0x7e466245f987de 0x191c40d41f9881e) (w 0xf241848a7a8c03 0x181e2558d7e8793 0x129c29b83810d55 0x8f41fb8bda8703))))) (q (q (q (q (w 0x18662e4805a8c1f 0x88a30ec04f0685 0xde464c422386e2 0x187e3438a6686f3) (w 0x6b43eb87390399 0xfcc2d28428839b 0x16961c1874e8853 0x3a2eec5dd1241)) (q (w 0x15da128c25304a2 0x1a6436c457788c6 0x13a46fb46258cee 0x268420a462782d2) (w 0x12944974633931e 0x104413a80ac8c7b 0x1e462981eb0f66 0x22cc0a9807d00f6))) (q (q (w 0x82413c81ea815b 0x1f40a8807b18a6 0x54603480671166 0x2c2c11281ab1499) (w 0x8264598b8b052e 0xe0420481f71449 0x1a1c56f868f0d5a 0x90c33482570dc2)) (q (w 0x89401589590356 0xa8414b8b0b040a 0x23d445989531716 0x1f043a588190506) (w 0x11cc18041f78412 0x1004104c4350872 0x314a13ac7a90886 0x7da13ccb230a3e)))) (q (q (q (w 0x1044629839f077e 0x49c13a882d0412 0x56413c895b09ba 0x19409180ad02a2) (w 0x1a408f817700ce 0x14142878c52824f 0x35c06a87b283ef 0x7dc4a18127126a)) (q (w 0x5dc056815102b2 0x48c032806900ce 0x145462940ad823e 0x27ac056411f8a36) (w 0x2d2a056c0671166 0x162c4a84123897e 0x8f44ab8ac1014e 0x78c49a8943059e))) (q (q (w 0x29c4ab41278502 0x24c2c5823d12a2 0x54c0938033007a 0x5dc07f86590502) (w 0x256c59889351286 0x47c1df83b30772 0x314c03e827903ee 0x1a40bb80ad0246)) (q (w 0x49e459806713d6 0xcc01e83b70125 0x2c2c07e803d8f66 0x49c199815902b6) (w 0x48c629807d13d6 0x1a403381771166 0xb3a049c0ad00ca 0x6ea093c177015a)))))) (q (q (q (q (q (w 0x29c48989510b4e 0x196414089570ee2 0x24d40938b0b047a 0x47c01f895b1286) (w 0x5640a9827903ee 0x1a40bb88b312a6 0xac08d80af015a 0x24c06687b300f2)) (q (w 0x19c45989eb00ca 0x199c73d89f0807f 0x137408a89590946 0x7dc4a1811f126a) (w 0xfe01f892500d2 0x3f4585803d18a5 0x564199815b0202 0xfc032806902ee))) (q (q (w 0xf6459806713d6 0x1ecc34e824f1785 0x1e462981eb1716 0x27ac01e807d00f6) (w 0x19403480671166 0xfe45989ea807b 0x28b4588819b158d 0x289203cc7591352)) (q (w 0x3244210820f0b4a 0x277451f88250d96 0x1b843a587530e06 0x1e413040938d0e) (w 0xaec4ad86e10486 0x4944ac8943046e 0xf424a84c11d56 0x249401580af054a)))) (q (q (q (w 0x314c01f84ed019a 0x1f407e81771166 0x2c2c1cc8870807f 0x27ac15984ed1716) (w 0x1e601e81771166 0xfe03d80fd007e 0x1ec01f8b8b0251 0x3f401e81771166)) (q (w 0xe341d98c52807f 0x4ac0fd84850122 0x24d2056c8b30252 0x7dc08f84d7022a) (w 0x24940bb8155007a 0x24410b80788203 0x2b40928101071a 0x13b40bb803d02aa))) (q (q (w 0xfc0aa80ad019a 0x3f401e81771166 0x29415b8b8a807f 0xf40bb88b3007e) (w 0x12141c68c52807f 0x24404e83b30256 0x1ec118815902a6 0xf40bb88b31716)) (q (w 0x2c0a03cc03f01fa 0x14da056c98d1a9e 0x1f5c3e481f10b72 0x101405688331062) (w 0x2bf414688f512a6 0xe6c48941018dca 0x19f429b895107aa 0x1e6450589dd0f86))))) (q (q (q (q (w 0x256c29081010846 0x2f0c4ab869b0dca 0xb3c585823d04d2 0x1354337894312b2) (w 0x2494755837b071a 0x1e4426e807d18a6 0xac05780cd0142 0x55c0a98495090a)) (q (w 0x1e4052812f0252 0x5dc45980fd007e 0x27ac199403d807a 0x24ba01fcb0b046e) (w 0x255a03cc93f0036 0x2860d9826307b6 0xb416940a58486 0x90c05289611eb6))) (q (q (w 0x246c01580a5887a 0x46e25d8cee8203 0x137469b854b1676 0x90c44d8f011122) (w 0x3d6c0508960824b 0x4041218125125a 0x28648d84750056 0x12ec5dc806f19dd)) (q (w 0x25d42dd80a50996 0x246c23a802b0142 0xf9c1118cee80df 0x1424633854f0b4e) (w 0x28633a8da908ea 0x255c25b8e991259 0x2f7a080c0a112ea 0x3bc0798b95036a)))) (q (q (q (w 0x1c8c1fc811701e2 0x1d443a98a450fb6 0x2e040b08ba90e96 0x22444968687051e) (w 0x2e9c18f84c312e6 0x164c0808cef06f6 0x11d448089670aaa 0x25d44ab81a31b52)) (q (w 0x28624a80bb0142 0x152c2a8850116cd 0x132c08d40ef9b52 0x258407780a110e6) (w 0x1bc49e8da91d7e 0x1be48d802b08ea 0xfa2050c5130445 0x3be1218e0d04fa))) (q (q (w 0x90c078c1b30af1 0x4060298c5681e7 0x255c07989ff12c1 0x120c6638262822f) (w 0x3c044ea899d0742 0x1e8c3eb87030486 0x6c20184a30846 0x24b433780c3022a)) (q (w 0x45c2368473127a 0x108a08dc94b12ce 0x33416241258946 0x1bc08d4127819e) (w 0x62a037c02b1236 0x4dc763411b8186 0x120c131844316da 0x90c24589d5051a))))))) (q (q (q (q (q (q (w 0x1c6c3eb84030946 0x1e644d087a30e06 0x4ae33780c31bba 0x26209bcaff158d) (w 0x18ec2df86b30506 0x2124323823d07ee 0x28fc41289890846 0x1d4c38189a90e32)) (q (w 0x4ac12181370e96 0x30c33785a90946 0x2d243178a1a8133 0x9740a8c14100da) (w 0x21220a9c8ab1282 0x34cc4c488850f76 0x1d2c3a989a90e32 0x22ac0618aff158e))) (q (q (w 0x1c642924155822a 0x964433875302de 0x54c0aa82830542 0x26403c81150486) (w 0x2662d4866f0186 0x293473c81b3124d 0x2a41f5415389ce 0x1f0435683810742)) (q (w 0xaa40a988190e96 0x19a434386e1023a 0xa845c58079040a 0x24a41418b9310ca) (w 0x24842738243114e 0x5de1a6884682af 0xa9444187111966 0x1b8408e890902a6)))) (q (q (q (w 0x3c4492415389ce 0x54c03c802d124e 0x54e490824302ae 0xd320a8c67102a1) (w 0x6cc42382631356 0xa7c1678927047a 0x4a4033884682af 0x2194076834d015e)) (q (w 0xeac3ce871901ca 0x220c3af816909d2 0xa944c582bb13aa 0x90c45385a902ae) (w 0x2e2c1fb8e8681db 0x13341a68865108e 0x1d643af8a2d0e32 0xa7c49381b304c6))) (q (q (w 0x1e407682c90586 0x90c0a9893102a2 0x16a404c88a71242 0x98c1ed895a8133) (w 0x2594076c2430366 0x1b2401189588253 0xfdc31c85e7145e 0x55e273884d047a)) (q (w 0xfdc4b18b59084d 0x213c4368a2b086e 0x38343b583db015e 0xd34221864702ae) (w 0x28b438c8aa31066 0x16a43ac875f0fae 0xcd432b8f5b08e6 0x344a0abc24309ce))))) (q (q (q (q (w 0x32cc31d8b8b0402 0x388a0c5c23d07ee 0x26ec6b5899504ca 0x213c0b98053069a) (w 0x258c34386e10316 0x139c3b5886d00ee 0x62e4ae88b70486 0x66e121815719bd)) (q (w 0xdb20ddcf5b12a2 0x1c0c1a681d30742 0x4a20e9c71b0e72 0x16a47ad8db10336) (w 0x66e015806f0132 0x34cc152818b1115 0x90c0ab8c2f13aa 0x4a432981bb0336))) (q (q (w 0x2647ad8db1066a 0x55e015806f0b52 0x2a6c1138ee1002d 0x6cc720859307b6) (w 0x24d449b866d0486 0x3d6c6d8812902ae 0xac03785a90132 0x7c412f81008133)) (q (w 0x5c0e785af03e6 0x747208c2d07b6 0x6cc12181a30b26 0x55e3aa86aa8203) (w 0x62e498832b12b5 0x66e12183db1c51 0x2620f1c51d1d59 0x2c0a04cc06f17aa)))) (q (q (q (w 0x10141778d8b09d6 0x1a1c37086cb1a1e 0x247c2f381250842 0x22944ee8a3f104a) (w 0x1d4c38186a30b46 0x3bc56389150e96 0x128c061891711ca 0x1c441a641eb8346)) (q (w 0x244a0f9c4e7149a 0x19a448a81f78202 0x24320fdc0990056 0x243c56382058352) (w 0x2a043ac84e7145a 0x812104c2431536 0x7cc140890f03d6 0x32cc672884501fe))) (q (q (w 0x218c33488a3059e 0x330c440824314b2 0x1b840d18209054a 0xb2408741f38d0e) (w 0x228c48981f3021f 0x1b8452c88630d42 0x7ce2d182430d0e 0x1d2c04989dd1491)) (q (w 0x128c563828d050e 0x1b8433480c30236 0x6a4031890e8127 0x245c4728093121a) (w 0x6a448740938dc2 0x1c440f58e79121a 0x211407f834d0502 0xb3c440823d19ca)))))) (q (q (q (q (q (w 0x43c04982a5055e 0x19a435088a30346 0x1a1c3708a5910c6 0x7cc48985a30486) (w 0x264015806f03f6 0x13343a683028127 0x2e2c3b4819a83d7 0x228c2fe8605122a)) (q (w 0x1c426e813e83e7 0x24540b4808b1142 0x262c0cd888100ce 0x8f445182a50576) (w 0x2a443c891480e3 0xb3c32d82830d46 0x10c02680711c72 0x1c611e81f30486))) (q (q (w 0x24543a881b319b5 0x382435180a90b1a 0x38e4167865b0506 0x22e0d182431146) (w 0xaec440816901d1 0x8f40f980710116 0x15ec5a682ce80e3 0x79414180b3017e)) (q (w 0x1d6c0548e0d0742 0x1c43928727145a 0x23941a68845047a 0x247c3348243122e) (w 0x364470940718346 0x18d40d48c350766 0x34ec6f08c6f1142 0x174c48a85a30bfa)))) (q (q (q (w 0x7944868283015e 0x2b1c0548e0d0742 0x1c4c3888a2d148a 0x90c451852900e2) (w 0x68c48f86690d42 0x1c43b5886280e3 0x1bc12180931226 0x2432038c02b0132)) (q (w 0x218a045c1c1005e 0xf1465d8a990952 0x262444088450f7a 0x1d4c4d487191a66) (w 0x40470689150e96 0x243433780c31226 0x54448f82430352 0x2474045890f1146))) (q (q (w 0x264015806f00e2 0x4fe33681008127 0x66e2d189151226 0x38344228bd70ea5) (w 0x2434489823d0186 0x243c0cd81a90126 0x24740a8891f0116 0x264451824300e2)) (q (w 0x244a038c06f0056 0x19d449b409381e6 0x7ce4ff80998d06 0x7ee1d08a571b15) (w 0x294c197803705f5 0x35b44fe820587e6 0x16a41f985510aea 0x14240c589648413))))) (q (q (q (q (w 0x15442ba82090642 0x62e2d483f31ada 0x30c4a280ef1285 0x62e0c5892313fa) (w 0x59c021823b1095 0x328429280e7110e 0x13742918869052a 0x100c780894d020a)) (q (w 0x24cc33881510186 0x22bc4a3894f1246 0x90c0c5847508da 0x62e2a6890e82a3) (w 0x3bc489420988d6 0x30c10489fd122a 0x5460a8890d1222 0x82648a80f11225))) (q (q (w 0x90c488847113fa 0xac037807102a2 0x3d6c6d88128841f 0x1c40a8820f0b52) (w 0x39920a8c02b00de 0x109c1df8c530202 0x8142c083530cd2 0x12142d48f5b098a)) (q (w 0x35b423a83f30aa2 0x85e06189f0841f 0x83c75f820519fd 0x35b41f984750b52) (w 0x8de55f84cc840b 0x85c42381eb10c9 0x18ec3348043047a 0xe4c1cc858105f6)))) (q (q (q (w 0x8145d384c30996 0x35b426e82430b52 0x11d41f98551092a 0xe644fe80b083d7) (w 0xfcc2a885a906ce 0x59c071420588ea 0x10c3af88490e32 0xd6c0618d33047a)) (q (w 0xee449088850c72 0x327c1078d37077e 0x16a436181eb040a 0x11d41f98551090a) (w 0xe641bc40439ada 0x3afc0d485750162 0x154424280431b52 0x1b0c23a83f31ada))) (q (q (w 0xf6c4a140438b52 0x2c612181b304c6 0x38e05889fd1289 0x1cb440080970dd9) (w 0x8f41fb860f1866 0x39c029884b02ea 0x21a406085251292 0x221c4a681050a46)) (q (w 0x157406181150806 0x11b423989331246 0x90c021894701c6 0xac03780710102) (w 0x62c486404382a2 0x7da04bc47108d6 0x22c48a891d0cd2 0x544488809713fa)))))))) (q (q (q (q (q (q (q (w 0xac03780710086 0x25c698890e812f 0x544015806f0336 0x10e03880431222) (w 0x822037c1a31701 0x2442038c2430b46 0x27f414f8c6f0a8a 0x3066608d32812f)) (q (w 0x187c43181791102 0x34ca0a8c2430dc2 0x218c440806f140e 0x544488818502fe) (w 0x24c48a8097123e 0x8da037c9130346 0x61c4318b870176 0x24e121815f030a))) (q (q (w 0x90c05d8ec30999 0xb1c038806e812f 0x244a037c043059a 0x30c29287130e56) (w 0x243c12181a9121a 0x10c0af80710116 0x882037c06f123a 0x205470684950c9e)) (q (w 0x30c2928713145a 0x25040aa893280e3 0x24dc4af8ebf0596 0x454455893501de) (w 0x22e5ea85a90186 0x90c01680f1124d 0x2a52078c921124a 0x54612180e3003a)))) (q (q (q (w 0x5444a181bb1269 0x3d6c6d8812908e6 0x194c03b85a917aa 0x1af42df84c5066a) (w 0xcd416586530d76 0x22e5ea808b01e2 0x39438982d70a45 0x57c0a8c0c30806)) (q (w 0xa3c1578ad282ab 0x5fc43288830176 0x5544918931030a 0x54c49841558cd2) (w 0x16a402181550256 0x1954499415380de 0x22140bc817f10ce 0x196c71c41559a66))) (q (q (w 0x250435185fd058e 0x26a4412893702aa 0x30c3a5870301de 0x24d44908243164e) (w 0xa7c491415595fe 0x229c49389310852 0x5dc491418b8b52 0x133443281850302)) (q (w 0x5de12187110e96 0x6cc0c586c302a5 0x26a44ea8263054a 0x57c121815102ee) (w 0x1bc045807902aa 0xcac4b141538086 0x54a0aac92f12b2 0x54e03785a919b2))))) (q (q (q (q (w 0x21b20bbc6e11211 0x4040c5c88b02f2 0x19a47ad81bb02ee 0x21ac080886c82ef) (w 0x24d408081f28337 0x66c0c280e302ee 0x4a42398669051e 0x16a40d48f5b1b62)) (q (w 0x256409f896282ef 0x19540bf80e28337 0x2094699818b1116 0x2a43a587031352) (w 0x62e12186690202 0x1d644358a2d0999 0x6cc0718263030a 0x62c49a89510376))) (q (q (w 0x36c409484730486 0x5dc2d481a91eb6 0x3d6c6d881290336 0x16a4021808b02a6) (w 0x292037c02b00de 0xb44b0408b830a 0x133413189730366 0x1c4c3888a2d1352)) (q (w 0x29601582431b12 0x24b440e8f5b12c1 0x13a41a68efd0e22 0x399c0c0889110a2) (w 0x22c4a580a510e6 0x10c48d802b02be 0x11b44ff404380de 0x24f423681168117)))) (q (q (q (w 0x1bc48d802b0086 0x34cc53f89828087 0x9b41068ee281c7 0x2aac08bc26304c2) (w 0x2c0421d41298486 0xaa0a9c4950d52 0x383c41c41779c22 0x140433f418b81d2)) (q (w 0x10e45718c4c8337 0x4c432e849104fe 0x128c25588648377 0x7ce2538e2083d7) (w 0x346c30883c315ad 0xbf412b41f783b2 0x20cc41687030f52 0x1082102c669145e))) (q (q (w 0xed41fd4209952e 0x85e2358dce841f 0x29e2110c5811299 0x166c04242378b36) (w 0x1dfc5dd40858b82 0x13c17680bf062e 0x100422b423b8b36 0x25a2127c30709ba)) (q (w 0x54a12ec22d11fe 0x263c5cc8d59015e 0x2d7451241538346 0x365427f821e84cb) (w 0x1824193811884d3 0x1a2426f89b88233 0x1b94251808484db 0x93e1ba8907049e)))))) (q (q (q (q (q (w 0x137453a8e5702c5 0xf5424989b7103e 0x9d634386650b82 0x28920f4c0d703d1) (w 0xc2414882890452 0x2ac41368b1b05ce 0x12ac0b78b0714f2 0x170402c83d50b3a)) (q (w 0x28ba136c6e50cca 0x1b7c12e4279904e 0x9f64e186b284bb 0x9fe432811510cd) (w 0x24d449080d3121d 0x68c516837e8503 0xa2424a840c8513 0x128c2ed839c8513))) (q (q (w 0x1d4c51f87510fb6 0x218c069886a8523 0x37dc68f83d0852b 0x191c0f3429780b2) (w 0x5a461f41e782ae 0x2202166c91d1126 0x1c6069807102d2 0x3cbc6038def0375)) (q (w 0x9ec15084d300ee 0x6ee0578921127e 0xb4e601864b0b69 0x25da16bc5c500b5) (w 0x9f2176c6e30dca 0x19b41478b81095e 0x24442368a0084fb 0xbf65b0829485f7)))) (q (q (q (w 0x2224181c0d31101 0x256c069891e862f 0x17f432d8c148643 0x4140432f8d46) (w 0xcc402143338056 0x39421b6c61506a7 0x68c169437598ae 0x217a169c2e90b3e)) (q (w 0x243a1bfc4c109aa 0x35ea1c6c91d0002 0xc9c2c2439395f2 0x4ac00d43998bfe) (w 0x127427e439b822a 0x144388819d095a 0x100c04089870d6e 0x30c08a801b0cce))) (q (q (w 0x21541fa854e873b 0x11d4073815f00a6 0xe7448f852302a2 0xe6c780894f09ba) (w 0x45400d896f0186 0xaa029c02b1282 0x14e029808b0642 0x22e0298f5b1261)) (q (w 0x54612181a316c9 0x283205cc4df0171 0x1c0c6178e5103ca 0x2cc05f87d70e72) (w 0x68c40b86b70fbe 0xac33485c10486 0x2044ad802f12ee 0x1684029893112de))))) (q (q (q (q (w 0x1dfa1dac08b123e 0x1704421801f02a6 0x1684029893112b6 0x38721dbc08b123e) (w 0x25d21dfc7450fee 0x40a1e1c2e3076a 0x74a081c5a303b2 0x7363348243039a)) (q (w 0xd0c0b283cf0f61 0x1e1c3d787df0092 0x1adc05980bf039a 0x164040859f0346) (w 0x10bc4ad80498cd2 0x2d545358977129e 0x18542d1802b0002 0x24c44b786730786))) (q (q (w 0xb8c045891f00a6 0x15a4310801e8003 0x1bf459587db0ae2 0x68c1218e0d0ea2) (w 0x256c01580590cda 0x22c48f8a6b0b1a 0x119c4fe897503a7 0x397a0ecc0531262)) (q (w 0xd0e0d18e0d1b82 0x250466b80af03b1 0xb8c02989310002 0x12dc58e8cc88003) (w 0x25d417181d283b3 0x14c4988001085a 0x24c4000842d13fa 0x10b44fe41d380a6)))) (q (q (q (w 0xf0e02989310002 0xeda1e2c02f12ed 0x253c4bb83d505da 0x250443b81d909a6) (w 0x25d401583b50176 0x10ac21881d30786 0x24c41718001085a 0x6045891f00a6)) (q (w 0x1cc43fd8207077d 0x210c5cc828d050e 0x167c4b7802b0346 0xf54176839f0b82) (w 0x13444a789771862 0x15ac26384d3097e 0x256c045891f1262 0xf120e9c49500a6))) (q (q (w 0x119c4a7894104da 0x256c48f896f08e2 0x17041478ca683b3 0x1dac4a7426d8cda) (w 0x20941368977098a 0x38343a887030fb6 0xac12181a30176 0x167c24a81d310ee)) (q (w 0x256c045891f1262 0x119c21941d380a6 0x68c35b43b5881e 0x247c21d80af0056) (w 0x250401789770cca 0x256c498808b076a 0x31521dbc0530002 0x4b403380ff1616))))))) (q (q (q (q (q (q (w 0xa0c05788550266 0x68c42186b71206 0x1704332859f1192 0xf54313889502f2) (w 0x253c43b82ed0056 0x25dc1db847103b2 0x74c1da8941005e 0x256c045891f0102)) (q (w 0x602989310002 0x5941738ef10f61 0x2bc12180810092 0x19b435b80bf0166) (w 0x167c0e687df0f5e 0x2722024c0590346 0x215426f840902e6 0x2b2c1e383e51d82))) (q (q (w 0x12fc2688c311c06 0x7343c385ed0092 0x25dc43b80b3017e 0x68c017876b0d6e) (w 0x253c02c82430cda 0x6a45aa802b1282 0x167c00089750b46 0x24c44b780810ce6)) (q (w 0x14c4ad808b123e 0x14e3e481ca8003 0x22e3fd86330ff1 0x331207fcf091ab5) (w 0x2be417f412d8726 0x51409841cb8012 0x1ae268806b0266 0x4c624c86890c25)))) (q (q (q (w 0x36f479480cf043d 0x51637082788267 0x77478d8ef50d75 0x18246cd41cd8d2e) (w 0x13141a3855083a7 0x18241d88e5a83b3 0x2041468c6083bb 0x1e2213cc257043f)) (q (w 0x1ffc2b186230aa6 0xbfe3ac875d131e 0x58e193851b02c5 0x7c46428c57154d) (w 0x1d64398877f043e 0x7ec1ef861b03ca 0x1b8434384a30522 0x68c2cf866f0486))) (q (q (w 0xb4c06480b705d2 0x3c6c0ae8e9e816f 0x19cc15084131dce 0x104467b40c98b46) (w 0xf601e82c482bb 0x349c289833b1a79 0x45401789248523 0x38f459685488677)) (q (w 0x13740af89c6868f 0xef21dbc5470aa2 0x3aac25d83bd801e 0x177449a43bf8996) (w 0xef600983bc8787 0xef21e2c1830bf1 0x60c1e28bb71b7e 0x124c090808487bf))))) (q (q (q (q (w 0x29f2042c5c10cd6 0x160a090c6090a32 0x394203fc58700fe 0x2120cfc22b033e) (w 0x21625182e90b36 0x16a0b8c17110a1 0x16e2d0819f0e66 0x139418489a50bd9)) (q (w 0xc1c26e8e5a833f 0x1c440d585f319fa 0xba602c8c3f19a2 0x35a2031c6e100c5) (w 0x24721f2c4df0936 0x243a1fbc07908da 0x245a1fcc47308ce 0x24821fdc93908da))) (q (q (w 0x10361fc890d08da 0xfde1fb84731239 0x154c3ed8e8d1435 0x167445287510586) (w 0x24d457f85a71c1a 0xac01682430666 0x244a199c6731692 0x11b428e8b1700e2)) (q (w 0x30c1fc8dfd0666 0x1854000840d0cde 0x1c2199c02b005a 0x104e58b8913183e) (w 0x268c1de44278c2a 0x103423684268853 0x3072213c02b005a 0x9fc215c2a502de)))) (q (q (q (w 0xef426084850c4a 0x3cc450284951346 0xfe41998609084e 0xb4206866f0186) (w 0x42b583370056 0x12141de43338c2a 0x109e34989a30d7a 0x24ca199c3330085)) (q (w 0xb4350838d08ea 0x11ac17d442d8056 0xbee2b58333085a 0xb3a199c61500dd) (w 0xa8401f814f829e 0x1f4072816f10c6 0x10be0be88a30102 0x135418889eb1451))) (q (q (w 0x228c54c82a11976 0x1da4606443182fa 0x10be03e842f007e 0x12a443182a10862) (w 0xaf44228b0502fa 0x1bf438c8a3f12d2 0x1d2c3a887531352 0x2c5c70681a300e2)) (q (w 0x30c1fd82431226 0xac016840d0cde 0x2444199891b1146 0x10c2038c46b08da) (w 0x26a469988810a36 0x30c1218e0d0e96 0xbec015802d081a 0x2114431807108da)))))) (q (q (q (q (q (w 0x103406181bd0952 0xccc48d802b005a 0x11ac236891105f6 0x3832038c07109ba) (w 0x90c03887cd0e06 0xac016840d0186 0x30c121883480e3 0xb420680710056)) (q (w 0x1c623689130056 0x2c9a0bec2430e6d 0x90c3ac8a2d15fe 0x4da0dec02b005a) (w 0x302a09bc02b005a 0xb3c1188b0b039a 0x9fc42482a10f76 0x5bc0b982a50356))) (q (q (w 0x14944ea826302be 0x221409b87530e32 0x10b42d381bd1a66 0x1b0c038838d1156) (w 0x19cc1fc840d05f6 0xac01686a10486 0x3c6c340807e80e3 0x134c150817900ae)) (q (w 0x98c0d5876b10ce 0x1b0c45582430ce6 0xac0168d33110a 0x1c4198852908ee) (w 0x9ec539886680ff 0xb403f8934826f 0x11c4140407f8056 0xcc403f81bd9266)))) (q (q (q (w 0x1fe015802d00e2 0xb403883310379 0x134c06441bd8056 0x106c706827b0376) (w 0x28b40de852908ee 0x1a84121807f0eb2 0x24d445580710662 0x24ca03fc02b005a)) (q (w 0x13142698059026e 0xcc41218f310502 0xb449a88ab00e2 0x1fe03f80010056) (w 0x4de26084d50779 0x4dc11b839f0635 0xa843ba8325092a 0x20dc0578177049a))) (q (q (w 0x68c02c892d0b36 0x178c6c741bd924a 0x16142c3803f03ee 0x13545b5851b00fa) (w 0xadc60541cd826e 0x1a040e68f1b1452 0x220c43288470542 0x57c0b4816f02e6)) (q (w 0x15ac0d581b1037a 0xb412180810ce6 0x11ac49180710056 0x6f603f8467114e) (w 0x2ec12f82d703ad 0x2014706861b03e2 0x1cbc39c8a2d1352 0x1640de87050e62))))) (q (q (q (q (w 0x90c49683d50dc6 0x1b0c038802b0d42 0x24a4492846b1246 0x1020dec07f08ce) (w 0xb3c42f85530bfe 0x21647268a9902f2 0x97c0eb8883054a 0x2a6c05d81770506)) (q (w 0x383430d81f11a66 0x1cbc516898f1352 0x1642cf87050e62 0x19b449486a10486) (w 0x2494038802b0ce6 0x6f42d1807f08ce 0x229c1bf80c88083 0x5dc53988648193))) (q (q (w 0x6ac1cc80590192 0x24940de85a30082 0x1c401582431246 0x10603f846708d6) (w 0x2244ce82851379 0x26a412d8aab080e 0x1c4c3888a2d1416 0x34c4a9805901d6)) (q (w 0x30c121808102de 0x392423040898cde 0xdbc064c11f169e 0x314c5b583990bfe) (w 0x21ac44488591532 0x1fc233846b0ce6 0x22459980d30b46 0x226015804100e2)))) (q (q (q (w 0x2240dec0d31285 0x1fc23580710056 0x1d3416c40898082 0x29020ebc04f0e02) (w 0x69e0d38231856a 0x1084771852d0d1d 0x27740f880eb04b6 0x1c6c3818a0b149e)) (q (w 0x1e1c3bf877d0fae 0x30c121801f0532 0x7e1ea80590cde 0x3c6c5b580c90399) (w 0xda445283bd0cbe 0xb3c4f582b703ee 0x1b0c23586731616 0x119c04482a1002a))) (q (q (w 0x2ccc444807f1532 0x185a064c02b0082 0xacc35e86bb09aa 0xa8434080c90d2e) (w 0x5bc0b98295109a 0x2224044833102be 0x104599807101a6 0x3d2408b40c98056)) (q (w 0x26a412d899d03e2 0x1c4c3888ccf145a 0xb9406480eb19d6 0x34c4a98957003e) (w 0x30c121808100b2 0x1c402080890cde 0x255a064c02b0d42 0x324371811781a6))))))))) (q (q (q (q (q (q (q (q (w 0x22402080710056 0x326243875e8113 0xac02080890379 0x10603f846b00e2) (w 0x1fc23581bd00e1 0x34c01540898056 0x35820fbc071039b 0x1304289886b0856)) (q (w 0x125450289a318a6 0x19bc04481f71e62 0x15ac19b802b0186 0x1fc02080010242) (w 0x16441b40898ce6 0x5dc432816f03ef 0x484038824306fe 0x248c33980410002))) (q (q (w 0x119c044892508d6 0xcdc798802b00fe 0x1062b580410002 0x1bfa038c0bf03ad) (w 0x12d429c407f8362 0xb9c3e68361074e 0xf44383871b0636 0x1ee43bd8059187e)) (q (w 0x2cc03f86ef0dee 0x2042b5807103ee 0xac01686a10486 0x24b42cd83d50222) (w 0x1c1203fc04113fa 0x22602c8243187a 0x34920ebc9c51c19 0xe946e1803f041e)))) (q (q (q (w 0x1354193851b00fa 0x75a01fc01506fe 0xfc603807d815e 0xa8402c80890356) (w 0x5a40b98883108e 0x90c198807f02be 0xac01689210a52 0x243201fc04113fa)) (q (w 0xfe020803f13fe 0x3cbc37380cf1a41 0x27f415089ff11d6 0xfc03fc4d30082) (w 0x10d40b18f44807f 0x218c02c81d7015e 0x219c42b840f13fe 0xb4121816902de))) (q (q (w 0xef2107c0410056 0x14f211bc4bd099e 0x410786e3166a 0x5412484dd183e) (w 0x1847a682c9012a 0xb2c180839703d2 0xa0c12c87530f92 0x35ec1da8d210d82)) (q (w 0x90c33689ff081e 0x58c11b8cd7015e 0x97e015804113fa 0x97c4288c850085) (w 0x96404a87511656 0xe5c14182cb0592 0x348403083010d82 0x35ec05782e31e9a))))) (q (q (q (q (w 0x58c11b8cd7076a 0x19b44fe824303d2 0x29ac2c689ff0056 0x21ca04ac40f0082) (w 0x97e01582430ed6 0x5408c82371e61 0x1b8c1ea829684f7 0x34cc5038e0c8533)) (q (w 0xa6443188810176 0x25412f827b0002 0xac1218673081e 0x16344ff820f13fa) (w 0x7da04ac04114d6 0x27fc04a890f0376 0xac01686a10486 0xfc107804113fa))) (q (q (w 0x27fc0fb890c812b 0xac0bb80410486 0xfc04a886502de 0xe5419e8550807f) (w 0x36d204ac18705ea 0x2bc05d81771e8e 0x1cc41418a2d1c1a 0x211c5f689691c8e)) (q (w 0x243402c81a3012a 0x85c5358ebf0b1a 0x90c490892d1246 0x1044fe802b005a) (w 0xe5c0a44095807e 0x35ec7a6830100c2 0x7a411b8249076a 0x221c113884b02c6)))) (q (q (q (w 0x1bf4699857112d2 0x38343a587511352 0x1640d180bb0002 0x252c434840f04f6) (w 0x26642c689331222 0x90c03f89ff14d6 0x27f400a802b005a 0x1f5c69940618082)) (q (w 0x18404a41499066 0x26644a1403f807e 0xa5a030c04113fe 0x21ac000816f0dc6) (w 0x1634207827b07aa 0x24d4489895700fe 0xb433989ff14d6 0x18402089fd0056))) (q (q (w 0xf5458b829680c3 0x249203fc9571226 0xa0201fc03f00c2 0x104015802d13fe) (w 0x10ba030c03f0836 0x218c21882a10a36 0x25a425488451cd6 0x2c144d486fd0e32)) (q (w 0x8c43a587510ea6 0x220458b81a31c1a 0x541218913122e 0x184061804113fa) (w 0x256015803f1666 0x98c0ddc9ab130d 0x90c040857b041f 0x39445318ac68463)))))) (q (q (q (q (q (w 0x261a12fc22b033a 0x2b1c13dc7530e32 0x101468f80ac8533 0x2cac0948afb0802) (w 0x1c5c50589a913ba 0x2044c387130e22 0x7c172829904be 0x9ec4ce401f8dc6)) (q (w 0x2c5c0698953003e 0x1a840158673012a 0x18401f804113fa 0x25602089fe803f) (w 0x7c056c1171235 0x27f40158001012a 0x10a200fc03f0082 0x4842d38291140a))) (q (q (w 0x18400f8d170d26 0x1044fe80150ce6 0x4841488428803f 0x345c3498281140a) (w 0x54015802d0ce6 0xfc20d804113fa 0x250c0698910812b 0x12545a282728243)) (q (w 0x197420088e70253 0x30c1de8b1d05ea 0xc7a12fcdcf0cde 0x57c0c7427b82fe) (w 0x1c644ce80e50506 0x34cc3ac875f145a 0x34ca0c7c0c30606 0x222448981bb8376)))) (q (q (q (w 0x48412f827b031e 0x1044fe802b00c2 0x254000801f007e 0x79a00fc04113fe) (w 0x16740e7403f8b3a 0x108c1c183188083 0x30bc6b889471482 0x90c780812b0806)) (q (w 0x26844d480c30cd2 0x2b1c3a98a3f0e96 0x10c3728b5080c3 0x24cc25181250c8e) (w 0x1c0c51f882500c2 0x15ac0618ac70ea6 0xfdc334846d08ea 0x68c198801f13fe))) (q (q (w 0x173414940618056 0x1db40e385650ac6 0x26a43ed844d04c6 0x1d2c3a88045009a) (w 0x90c0408e0d03ae 0x34fa022c1a30cd2 0x17040214095894e 0x2541798567031f)) (q (w 0x98c226821f0eda 0x26a43ed8825185e 0x2043a587510e06 0x248c0d186690486) (w 0x191c239892908ea 0x192c2058045017e 0x7c1fb8061081a 0x256015833113fe))))) (q (q (q (q (w 0x1d642e0859d1079 0x95c10f82630086 0x102c02280bf012a 0xfdc33482430c96) (w 0x24a401581a3003e 0x27fc030840d08e6 0x8d402040458662 0x228405980bf125a)) (q (w 0x1bf4551800104b6 0x1d7c26e84e7145a 0x98c56f87590eba 0xfdc33482430ad6) (w 0x248c01581a3003e 0x184206847508e6 0x106022833113fe 0x26842228f3b0885))) (q (q (w 0x6c410f861b0e96 0x2fc02681d6812b 0x205c1be862a809b 0x1b9405c83190b82) (w 0x10c4d087db0ffe 0x1d2c3a881c7038a 0x2540598e0d03ae 0x11402081b1009a)) (q (w 0x18420689231252 0x11cc23a82430ad6 0xcc400f89ff07ee 0x11b449a80418056) (w 0x4ac4a1404593fe 0x27fc1fb84750056 0x1140208331003e 0x1c0c13c8262808b)))) (q (q (q (w 0x18633482430fae 0x27fc23980451249 0x25c01540418082 0x16448e404582de) (w 0x2fe204ac01f0082 0x11449780950dba 0x39a04ac041003e 0x13343a987190176)) (q (w 0x7c04a8221038b 0x244a0e3c02b0486 0x191c6738059031e 0xac1218041020a) (w 0x41402c890c820b 0x2541108041038e 0x130c6344095803e 0x2d4c1248d2f096e))) (q (q (w 0x54020867318ea 0x4162078b1d13fa 0x34cc44884511111 0x41428585090002) (w 0x320a0c7c9fd0056 0x2ec288888502c2 0x71e020890f0056 0x127c0e7c5ef1605)) (q (w 0x1b343648b570b8e 0x1a1c36f86ad0d5e 0x20426e81c70002 0x1d4c38c89dd0cd2) (w 0x20940c7893d1272 0x13343a589a90e06 0x27f4015828f0486 0x114449a41c7812a))))))) (q (q (q (q (q (q (w 0x1c0c412818f127a 0x90c266874b1352 0x2544fe802b051e 0x21240c3854a83cf) (w 0x24d41368969092a 0x468b858d15fe 0x63c49e81c703ce 0x26a4147809513fa)) (q (w 0x1d443ed86fd0e96 0x90c2668703104a 0x12541da418f8056 0x68c1a1826d05c6) (w 0x20943a887db0176 0xac12184cd0e06 0x79e17183b4838f 0x7c110859b038d))) (q (q (w 0x71e4a180411222 0x24cc0e389fd1295 0x7c1108095031e 0x11c42338932831f) (w 0x256204ac095031e 0xac05d824303ee 0x104022891d02de 0x36204ac095003e)) (q (w 0xc1c98dc502c6 0x103c2338673000a 0x224c0b481f6800b 0x2bc06687cb03d2) (w 0xac1218959198a 0x119c00f8041123a 0x24720b1c005081e 0x7c49780410b6e)))) (q (q (q (w 0x7c43a81630056 0x16403e8cc482c7 0x21cc0218957000a 0x103c020802b0486) (w 0x98203ec46713fa 0x90c2ce8d590eb2 0xac0208cc5015e 0x58c2e0840f08ce)) (q (w 0x188c1d38f12831f 0x1fec1038afb0a6e 0xa1c398877f0f86 0x68c421805b1732) (w 0x21bc13a83d50b36 0x35ec002849510c6 0xac2b585c1031e 0x1b9420784670082))) (q (q (w 0x7a401e418f82c6 0x5cc0028889109a 0x63c03f886b02d2 0x104339807d0dca) (w 0x119c4fe840f02c6 0x22246448880807b 0x103c54982c503d2 0x35643bf418f815e)) (q (w 0x21ac2cd8afb0b82 0xb7422a80cd0bb2 0x2bc20d83070652 0x13440f38342838f) (w 0x144c0d4800f0b1a 0x5a4000807f1ba6 0x63c61582c501c6 0x2bc0e38d551526))))) (q (q (q (q (w 0x19cc0fc8cc509ba 0x103c020802b0486 0x1b9423389fd002a 0xac203fc16300fa) (w 0xa5c3988169040e 0x210c13a815300b6 0x21ac1ea859b0b82 0x1424a886310de)) (q (w 0xf4372807f1af6 0x19cc233840f00fa 0xf60b180410056 0x1f610f80b31911) (w 0x93c49488430112 0x19cc372802b0486 0x128c0d1803e80ff 0x1b94334890d0186))) (q (q (w 0x10403f803f8b82 0x2cc10f407f8056 0x90c0b48c890dfe 0x71e4fe892c831f) (w 0x1c4c0c78a2d0c35 0x49414380ca831f 0x282c4d4899d0742 0x261c3898711145a)) (q (w 0x32e06186690486 0x32c3898b05166d 0x254c06184a3130e 0x58c0158913124a) (w 0xfc02141258082 0x79e020802b007f 0x79c2e0823b00fd 0xac06981c70056)))) (q (q (q (w 0x58c01e812503ce 0x71e18b888280ff 0x22ec45380b71165 0x79e17e8864816f) (w 0x7e64c4897b1d99 0x7c40f0847f1449 0x26a43e68423032e 0x1c4438d8a0b1366)) (q (w 0x1b8433480810e26 0x254c4c383d50946 0xa340618117010a 0x216370811b050e) (w 0x104015803f1225 0xa1c65c8c88807f 0xf5442182ff00b6 0x249449685c10346))) (q (q (w 0x20458b80851252 0x10401586690486 0x90c644405b8dc2 0x277452480f6810b) (w 0xaa43a58a0304e2 0x19a4121828703ca 0xe2207bc6e10d0e 0x7c464886cb1426)) (q (w 0x27743ed8825054a 0x1d4438182cf1352 0x391c30d82270e96 0x7c20cbc6e10d0e) (w 0x87c39f87050eae 0x1c7407b8197051a 0x22207bc59f0346 0x2fc07b86ef0362)))))) (q (q (q (q (q (w 0x21602c80850166 0x3040408929124a 0x68459e842081ef 0x254c06580c3160a) (w 0x43c07b84a3039a 0x1a0402d8615016e 0x71c0f38179007e 0x434386e10182)) (q (w 0x58c00f82430ad6 0x1fc020803d0056 0x1fe01e812480b7 0x211c441818f0699) (w 0x57c0c0817900e2 0x2de06989290486 0x5a4026818f187d 0x2c2c42340f78486))) (q (q (w 0x17045c58903059e 0x1a6c496860b0dca 0x78c15d8c770db6 0x2dc07b81c719aa) (w 0x34c2cf892910ca 0xcdc03f81a3007e 0xac2b5805b0d86 0x254020803d02c6)) (q (w 0xbd41df83de807b 0x35643988969108a 0x2c5c56689130346 0x218c021846b0c2a) (w 0x884020802b1222 0x1004094403f803e 0x16e58e82f51172 0x22242848d330001)))) (q (q (q (w 0x314c265831f0286 0x261c38889a900b6 0xac061804101a6 0xa540c2846b176e) (w 0x88433480410242 0xac061803f003e 0x408c83bc807f 0xed44438d3309a2)) (q (w 0xb8c0f482df1352 0x38341a188010e96 0x252c58b80af019a 0x103c00289fd198a) (w 0x248c434894308ce 0x884020802b0486 0x154202dc03f003e 0x131c1a880051e9a))) (q (q (w 0x162358041081e 0x14241e3825d0001 0xf140a18551108e 0x6145db83bd077e) (w 0x2f2a03fc92d08d6 0x2fb424a8001078e 0xbd445c81190a9e 0x24b42e0807f0a0e)) (q (w 0x19a44fe8a6b0b1a 0xac23581a3030a 0x2de36f80e280ff 0x614002807f1249) (w 0x215c05b8000800b 0x1374285850910e6 0x14432810513fa 0xac01f805b08d6))))) (q (q (q (q (w 0x25401e801f0442 0x21246ac8ccc800b 0x3c21d83c5015e 0x13fc3e98f4d05be) (w 0x72a01ec935098e 0xf46bd80cf0822 0x2bfc49e89350b82 0x27f42a888b90b1a)) (q (w 0x19cc263847116aa 0x7c49f80410056 0x2540028867030a 0x104002890f0786) (w 0xfe07b8884807b 0x42d1829f0576 0xac37286e1127a 0x24cc49c801f127e))) (q (q (w 0x24d4020890f007a 0xfc015405b800a 0x243c49c801f127e 0xf449989350082) (w 0x24cc14f82bb000a 0xfe2d18005007a 0x22140bc810f0109 0x168c01f80010182)) (q (w 0xac040856b0c2a 0x24e4455801f127e 0xf4499809510ce 0x1449a8041121e) (w 0x24d4044802a807f 0x1fe0028041121e 0x90c03f807d1085 0x170411d805b1272)))) (q (q (q (w 0x24f449a801f127e 0xf4499802b007e 0x160208005121e 0x19a43568a570915) (w 0x15ec63c8712807b 0x1f3c074828d050e 0x1640d188430dfe 0x1c42cd86690102)) (q (w 0x178201fc02b0486 0x205c5cc8719094e 0x98c3ef87590ebe 0x1343e7857b00c2) (w 0x68c33482430102 0x18ac38789d480b7 0x54c1e387590ff6 0x24c26384710aa2))) (q (q (w 0xa1c431805b1222 0x2434141828f051a 0x245c0e0859d1086 0x10401585c1007e) (w 0x104489403f800a 0x1d34245405b807e 0x4e4240407181ca 0x6241ff840b0de6)) (q (w 0x32e438f86b70342 0x2684040873f0e86 0x26a413181ad13aa 0xb84259407d8486) (w 0x1bdc3dc85570b5a 0x171c05986ef0dea 0xd3c03881a10d5e 0xa1c0f2868b0d22)))))))) (q (q (q (q (w 0xe84617895300fa 0x26cc4d487cd099a 0x1c4c388871b145a 0xfc02d805901d2) (w 0x1412180810ad6 0x385201fc02b0cd2 0xcfc2048bbb0612 0x155c3b6819105ee)) (q (w 0x171c05986f5089a 0xd3c24581a10d5e 0xa1c0f2868b0d22 0x2cac1d08c2f00fa) (w 0x1c5c51689b31352 0x90c04087130e22 0x16e2d080590cd2 0x39fc315838505ed))) (q (q (w 0xf642d08b2b0ffe 0x171c259407f845a 0x1fc410834f0d5e 0x1a2c143866902ea) (w 0x129c2e389e480ff 0xf540cf85fb0f1a 0x1db40c8840900fe 0x1cb43f887b90aae)) (q (w 0x93437786f5089a 0x275461782a9054e 0x19a412180811352 0x2cc4c385a100b2) (w 0x75402d8e3d017e 0x1cec7af407f8d16 0x2160cf84991776 0x1bd42218557089d)))) (w 0x12cc187840908a6 0x1abc3b687b7067e 0x12b 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17047543934),(2,1892438),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1966243),(11,38387674885820569786744885),(13,138546787311701),(14,59380540940341),(15,2072807),(17,16979599447),(21,52),(22,139103723774005),(23,139102516740183),(26,140195182403647),(29,6494006103054195196039),(30,38690238463185093172568084),(31,1040401891056295968),(32,1892553),(33,917576),(34,8389402653),(35,463910897149280263),(36,36558090346849627966113933784848605237),(37,9408875428115404546150),(38,55528894382085),(40,4280059004100794720276),(41,106692426510474429296189460),(43,9335137985916090704029),(45,382498650602648398532434624588311838498844),(48,130870832136712735525322756),(49,572025878663061566),(53,527424421231330254857652379796),(54,9408979023553701060770),(55,16174153800),(56,562982942327177236),(57,47522051017484428944849675546907615249),(58,609134811717862121814629720211),(59,139104999874717),(60,138552828133500),(62,8376922400436998375365152162021404),(63,37726438431456598492111354680297410074870542508060),(64,67),(66,2010727696043872754672022274972251963078460967627207540740),(67,316951037953331121976131436582),(68,55530236583974),(69,913633905058179415021414064132),(73,8301935641613847560245),(74,5889419169644645411777399067547021868826480073949584580641715323085700566096791273476),(75,68723033767965),(76,1044961571883499606),(77,15827675737901775355923),(79,4462669911486872350414054800662668),(80,9408947495057036632279),(82,1080925489058807837),(83,572019281996030039),(84,1387164214594281522),(85,60450460408816211336028227),(86,1080973869248585781),(88,123152215310389),(90,5172623584951930333818784113606856),(91,4686036006804363059231),(92,188022998655063),(96,572025878662783007),(98,1035913683048079393),(99,576529477484847133),(100,20871020552),(101,37782843009596686133010436),(105,55531042054197),(109,139104060407969),(111,77078097884002593556127901),(112,19185017532748789600633554892381428970491161101379034101121090),(113,4722938508748106670111),(118,139646433288245),(119,463926292661051412),(120,1139528367696674869),(121,6913040437),(122,2531778426083681900221251404773470902758985703825022189634),(123,37782843027617681712259103),(125,47525620721578902731620967330032533518),(127,6936846556150277352340245801615364),(128,4685995473858565283893),(129,1135039612752101551),(131,1148541614333091997),(132,12987512200983682351136),(133,262474421489152474352848510994),(134,7379269648765816537155),(135,76171219011327285838233757),(137,188025011920983),(138,16979255381),(139,1080925488924926005),(141,4722929486155085217845),(142,4722938508748106948670),(143,1004420928095117412),(144,1008916274136916021),(145,66196547783641049131622548),(147,1080981019094589574),(149,563003285574426677),(150,65289853518034560571646100),(152,316950433269001833483510349884),(153,76472528052456166236668017),(155,1139542661952815261),(157,1148536666665394383),(158,539068416287035532449596773375519211667514),(159,572018732240248885),(160,1148557009375191202),(161,1013431976714764445),(162,2576175538829796663165456852115536),(163,68010268680583499658551447),(164,210564999979039),(165,62871706577752443885592712),(166,1139528917520589001),(167,51511398365474837816884709121526480900),(168,3837377684774584754196),(169,69290390808164275609894645232535314485),(170,1135033564162654261),(171,174245343525695838983214428212186218528788),(174,986407079945412756),(178,881479806750249125659288428580),(181,6912925769),(182,7261711771709979369254528056352851),(184,8855337954478413062225),(187,14228357141),(190,20737073190),(197,10330888335790044315656),(198,77078356133924276428005582),(201,1351812),(202,1013428677844271263),(204,38690312209626244867072031),(205,8892344074405139898569),(207,3837359664329499680776),(210,1144037465621373086),(211,257522056684557133011377881093),(212,15571017941),(218,262474420603587145679784525828),(220,118211795779732),(221,572003886819614751),(222,1008859098793975861),(223,1148557009375387855),(224,900767759934750773),(225,188022797295635),(226,562979093835128840),(227,954873082768957470),(231,2576145827664243249198766473338924),(233,1148544913673674942),(235,454892702778163208),(236,76473413541209353594929312),(237,139101979844765),(238,77078097838970448727629990),(239,1540300898059345990),(240,106390195064580722184020041),(241,140204511518879),(242,11363757363134139375652),(245,954848891298914397),(247,108505815185863076356096080),(248,170432825565231),(249,2576175538225075449395465035399212),(250,76776124611458376775385220),(251,3726571094802541314068),(252,4722875442960026206225),(253,38690238463176296609759277),(255,130304879992992),(256,16913375373),(258,2576175537922622588514282166984740),(259,10920940921527537672239),(260,1481734860644581396),(261,13503521126143398363185),(263,382846104058085414),(264,115457138711705834492715055),(266,4685981958111478079561),(267,139103322202327),(268,10470203527),(270,340319257460493890709275695937201821098118),(271,37782842847449505079640068),(272,16912449632),(273,9408947495057036656859),(279,1139534415213011144),(280,262468980695653301828569939972),(283,1139542661952872654),(287,9408979023552426246306),(292,999920077985456290),(293,38388006895683748143300637),(294,1769950940997263366),(296,74357239914028594649202823),(297,9076811514592278274183),(298,1387141674136010772),(302,314474553079800153584175448081),(306,95792573333863650376254342798710879578379436767526956),(307,77077323008161509486608518),(308,66498890031621679220834417),(313,153945050841108),(315,963856087936049173),(317,1013428677844246687),(318,7707625167042290613441294739210269),(319,1139528367697264668),(324,8458299659199740675033768210694197),(330,900805693085753372),(331,40878142403238242073681836510768865312),(333,106390195001530326393815069),(334,1013427027636887697),(335,9408924972660920139873),(337,9076798003793396162710),(344,38085074311364760144543774),(351,17614238568165740544017971682778382365),(352,139650795937950),(354,131951194325124),(358,10331311698345213263969),(360,4612077878327770497053),(361,454910296507981844),(362,262474421489161483201370275844),(365,188024743452742),(372,631423777755140798326122201120),(374,1144052852475175009),(378,1013428677844263057),(379,11953940565911115702276),(384,112163609419908),(386,116561924366468),(392,139102986543277),(394,57181517570055),(399,8302007728900068868255),(400,1144024264971296821),(405,56631627522101),(406,1035941177416278150),(407,140203907670206),(410,135256105197769),(411,17114095718),(413,139101643505751),(415,6653432566578965862610439078215684),(418,1148557008301678808),(419,468418346611146772),(420,8302021240249243664543),(422,18791276561),(423,14020102025498287628341),(425,1646704),(427,1148557008301646014),(428,1148544913673707727),(430,68623991745296173017468281411783376900),(434,15053020595190753755202),(438,1974473),(441,115457138711704185628008527),(442,49183707736392219377824810791376027664),(443,8302003224201131188381),(444,8043748803320638677191),(447,9335047913376740253780),(448,7708187197865530132002978174582861),(451,12581165904211053289492),(452,33854018585804027250196524),(455,131956832010345),(461,53332153114677),(462,3911142137025113169973),(464,1387177408264028205),(469,34088417484829),(470,124826313813712612855767113),(471,423386196279033876),(474,120960709206212),(475,68010194893607197840392200),(478,131956026753228),(479,1080987620459790493),(482,8302025743848334139537),(484,2596405950115504678759645254516744),(488,3837283095438648672264),(493,1400676115739484210),(495,72543851202621599487598737),(496,1085491219885858916),(498,4722803382067117948957),(500,3800484180133484576788),(501,277331515939669825596911108140),(511,14648255077280830267396),(521,5172640919134536538128351117246517),(522,7221384604042931439805398319177732),(524,9408965509455546138830),(526,3431418694817707868166),(527,1148553159608090783),(528,1531274456545656852),(530,262474421858096369623028375572),(531,9408979020253958357180),(548,4650267540636868263155823890742109337513639986),(549,187472437387317),(550,1751936540138848260),(552,14020097521898996146236),(556,999917878962077846),(559,9408812373322373521543),(574,139102583947364),(580,581034178503278679),(581,1387177408733814804),(583,628950012817080541043446350025),(585,14020097521898996146268),(587,1013431976446304413),(604,1139534415682822360),(614,1387177408264028189),(620,5111763974927156791759565879345288),(625,8302016732800453058632),(633,423386199231971335),(634,8302030245798761529416),(637,2150173131189928875084353894891550),(639,990910679572783251),(651,623991300413729154540505931863),(658,153937332576288),(659,5152289178844166540922229622423713),(666,8855450585157538005193),(676,1477237857751474244),(684,131957301747884),(685,621515421257923492424256774349),(687,132506252402889),(688,6896306499370610955911931900362758),(694,1013431976446238880),(696,10920927395334150553608),(697,1612349146718330950),(699,1013430327111753888),(701,32038969451238373051219972),(702,314470925711973424698256162824),(703,1661885440325894152),(704,16913277052),(706,1071984270166769830),(708,196819964190821),(712,1013431976379171014),(726,67797767510161628064445292593648517152),(731,1134975281523138613),(733,9408920465212263964832),(734,111225898343048036049805360),(741,76472860098353096193310920),(743,1134993975838253089),(744,2596428234849711257023324615229513),(746,307042076661112988414421516332),(751,38689205319407380650524692),(754,13208377720715449483311),(762,581026481250803765),(763,13503521126143398363182),(768,126035239624321692378751036),(771,12987084357369814712349),(780,111225898334040834915770413),(781,169331569164341),(782,12101532530700077006853),(787,4722803379867625267231),(792,9408947495606993428642),(798,9298113844446847803421),(801,990909030104375492),(808,139104999932065),(810,14020097521897922011165),(830,14093884498193834369118),(839,1720445434923302971),(847,1261061227682373663),(849,140203907670242),(860,10604437637),(863,576522881220722705),(866,9371527023073199710261),(877,140203706269886),(883,9335043411976606220476),(887,1787965337157812228),(890,1823994134176776196),(893,972894631594008597),(894,3481897),(897,3547445),(899,3837283095438514454536),(901,93696400077055434808459294),(902,56628405862429),(903,103364830945329),(908,3514649),(909,3547417),(911,3318043),(912,1130525566757953671),(916,3514655),(922,20804182054),(923,20737048614),(927,1783483730447679532),(929,1819512527466643500),(930,1842030525603495980),(931,15237587135462965567582),(934,2531609),(938,115154169283443240294711316),(944,8302007727800557576352),(945,14942340130748496445506),(946,990910679573217301),(949,454916892235546653),(951,3252549),(952,38387305919405100231991316),(956,111225898279995991730552877),(966,14610298737421724516418),(967,1032561983153131928835169337394),(969,15385134060406556999730),(970,15938536382617843548210),(971,15790962430028167135282),(974,3468267136524231106586),(978,841834288699143239014478413833),(982,1715931938147852326),(985,80273342496868),(986,900800198816596040),(991,954843394345042004),(994,990912329042010308),(996,3514721),(1003,3547447),(1005,3481957),(1008,3449191),(1011,3481959),(1015,2271899778577775274351287710793772),(1018,1035908187637710950),(1023,3481969),(1027,15237560107816880586802),(1031,1139528917520547997),(1032,309519165997544756919897989124),(1033,1139543211641258146),(1034,126039851738175487900819476),(1035,13134568226422339960885),(1044,419247152002633912475140212974032112369668),(1057,4722929494952251981877),(1068,139104395829405),(1069,3991987215781190081523141789265487285484634156),(1071,981901280825409620),(1095,13208422760010325221414),(1099,122060220833942),(1101,572004987136524319),(1104,1148550411634589793),(1112,140204511576254),(1114,1612358493171146853),(1116,1013430876934627488),(1123,1720514704223068254),(1134,770037394747716157782482468902),(1141,9335133486168378351764),(1143,9335133488917157421204),(1145,139101979844796),(1150,13208337187768711503919),(1157,2353026940507877404982411127980052),(1173,106390195001530327535157321),(1188,18790645767),(1204,1333127619088252945),(1212,12618036868861838114889),(1215,238049972265013),(1216,14093889002893778599998),(1219,153937332740149),(1220,153938137612305),(1221,140200551743650),(1223,3416421),(1225,423386198426517524),(1229,106390158108042179981795401),(1230,169330495422517),(1232,3383639),(1235,1013430876934635709),(1236,3383607),(1237,2547993),(1238,34088417493012),(1239,46733405364256),(1241,3416445),(1242,3121505),(1247,14093884498193834369086),(1249,93394057986749173678776356),(1254,1544805049455853630),(1258,20804255797),(1259,140204713017564),(1262,3383679),(1263,3137917),(1264,1013428127551529110),(1265,3121521),(1266,21270183535851543029125133690326450256),(1269,105014904504479),(1271,140204712886460),(1273,1148557009174143191),(1275,3137889),(1278,16175128792),(1284,111230030418220847813369929),(1285,3416405),(1290,115465033922674082192277591),(1291,67797767510158001028691497626867335197),(1298,262470492037476332793191841836),(1299,1139540462392541341),(1300,76472675513805021669228689),(1302,3416373),(1304,10367592619970448998420),(1305,9372080965826292457557),(1310,74356907868128918866485383),(1311,3514709),(1313,139102985756733),(1314,3383655),(1315,4722929494952386535477),(1317,463926291654541365),(1318,227055460081702),(1320,1148557008301629628),(1324,38690238463179045388828701),(1326,93394242494730004807254076),(1327,2596457951153752716569418014162964),(1329,2531625),(1335,2271904730338006202848682145497134),(1338,3449161),(1343,3137847),(1347,1661885440325894180),(1348,2596457951153752811165353905881165),(1350,2596457951153752739105010149195808),(1357,170428463489062),(1359,14130782474546442895440),(1360,88517128732700),(1361,3514711),(1362,2810167),(1367,4686035998005317124127),(1369,9408924972660920205478),(1372,12544308438262509625364),(1373,4722929494952251924509),(1374,4868332964281059952614886513688712),(1376,11678310534),(1377,9076870068535266394286),(1378,2596457951153752739106110466129952),(1379,169330495365156),(1382,1080973870121197640),(1385,522451645662404628),(1386,106390195055573521922596896),(1388,572004986129915935),(1391,423386199231971366),(1396,3514697),(1397,1076479072627450006),(1405,1477242806694649926),(1406,38690238328064459967733780),(1409,314468809833471633322033012780),(1413,102266460979345),(1419,16107765865),(1423,1333121019938250790),(1429,3481929),(1431,31435023117833409923285000),(1434,900799097895395409),(1436,1842008535035191302),(1439,972895731307806868),(1441,4280059003001081430036),(1447,1139506924200648861),(1448,114852675792889672457035868),(1450,135255501316309),(1451,114852675792889672456642605),(1454,316951037953344634974104174639),(1460,1085498367650930864),(1463,13208364209916567248966),(1464,10367565622565296332870),(1466,115457138711704186299146334),(1468,8892344072205713907872),(1469,314474553079809160784370073648),(1471,12581147876616525348872),(1473,9076811514592278274246),(1475,13422952457),(1477,103915527094429),(1481,3579091736497408614429),(1484,1032480683002407281767987511332),(1486,316951037621262697704135925808),(1489,3468379732013882802196),(1491,9335065929974206242976),(1494,140203907473567),(1498,8892344072205848141984),(1499,8302021240249377882269),(1506,57181517570118),(1507,8855473099851636269140),(1508,8855401035659521876039),(1514,16174997705),(1523,414377899525931028),(1524,9408947495607328972962),(1526,1080980468465827889),(1527,1080973871395962929),(1528,1144040757645901877),(1529,107598678099293235464142884),(1534,123314603042287727034376258),(1538,8302034753247149416649),(1539,76473413518675958738165908),(1540,3023129),(1548,8486403073003550941265),(1551,140204712845471),(1553,14093889002892771991583),(1554,140204511314015),(1555,9408812373322977894601),(1557,85772041625732),(1559,20804157447),(1563,1783487581959700529),(1564,106390195001530327400816672),(1565,18790744071),(1567,18791079968),(1568,88521222373392),(1570,106390158108042179981680672),(1572,14020102025498824892508),(1573,114852675792886372512530491),(1575,1148521270884950173),(1577,119860593524836),(1579,33853833920188962826453008),(1583,65289853518031259083923588),(1585,13134604256868827963428),(1589,6896281739058667973788143892611076),(1597,1477237857751474246),(1598,945892580209095124489345818656),(1604,454903698096013332),(1610,72845418376549429549342860),(1611,139103322153160),(1612,8043748802220925706402),(1614,111225898279995991260733488),(1620,126035128849273411609174061),(1625,1085471976418697361),(1628,93695662027146852265459733),(1634,7969952822025300115588),(1639,122408425186410819356295234),(1640,34087410860040),(1641,119688342092277903713206338),(1643,120960709206164),(1644,15571017929),(1653,38689795628729637749915668),(1656,9076811514592278274198),(1657,74356907868128919269482655),(1658,8892344075504718643407),(1661,1884387),(1662,227055460081726),(1671,14093889002893778731102),(1672,1148557009375371469),(1674,139104395952301),(1676,1387137825308385300),(1680,130305551278212),(1685,1076486768202145926),(1688,15571099863),(1689,170432825565215),(1691,8302007724501753921695),(1692,2576175539736601708340871393149008),(1693,1148550411634221218),(1696,188024743510103),(1698,911162558709718157058575302673),(1699,4990042280206309504225034221305990),(1701,9076811512392852299977),(1706,9076770979996407218326),(1707,140204712829085),(1708,15385071003414905135124),(1709,56826646987983072070380302455825514500),(1712,140204712902846),(1713,316951037621262697704135925768),(1719,8892344075504382976160),(1722,8855432568010047725680),(1723,4103511361706824297865518482581042586588905538),(1725,990910679573217413),(1728,29058400276),(1729,20804591669),(1730,1013431976714698909),(1731,29058981941),(1732,153935184920605),(1736,8265145769249180598430),(1737,126035239624308495621701677),(1738,8117540287063193264261),(1739,900806797362266145),(1740,1148555360108077278),(1742,131957436235919),(1744,93091568137790504300855325),(1746,139104060407965),(1747,36890458415884101869809691583304491140),(1748,1013428127551529120),(1752,140203303542985),(1755,1139548159376588957),(1758,1139528917520195732),(1762,9076770979996205965462),(1764,1040455223679312073),(1766,8486484173537817460935),(1767,1139534415481471191),(1768,4722938507099443208239),(1770,115460643597584540124455015),(1772,15571026135),(1773,188022595969055),(1778,9076843046386605293731),(1783,16108069005),(1787,4722803383715915964448),(1788,2941237),(1789,108202698242201285311119367),(1790,140204713033950),(1792,16576921702),(1798,1387164214124494868),(1800,116558701961237),(1805,66498890031625530464845957),(1812,170431215026229),(1815,153933708402696),(1818,309519165997544756919495245870),(1821,4103511359879034376757657827126801516070387756),(1822,18791079956),(1827,3837377663882857152520),(1831,1135026966690889852),(1832,1333122669205651492),(1834,279808000370424893023302664236),(1838,106390195064580722184085584),(1840,279807395833728110513388732462),(1845,88521356574736),(1851,123151745458197),(1852,124830151204862554710745175),(1861,911162558709700142109169156143),(1864,115457138711704186298810415),(1866,93091568245876895357747245),(1868,4685936921014887161876),(1874,38689795655752885721489440),(1878,140204511576223),(1881,115457138711704182876135463),(1884,9298240000214143328352),(1888,29961965646353279914391515904291907012083186728964),(1890,2535563671855448907461402672087084),(1893,767560909431238123600568746014),(1896,169337474949173),(1903,8117288054694178029629),(1904,96767761178685),(1906,37480611401557445557133340),(1910,8302025743848468717727),(1912,391858252457328647),(1913,140204712886429),(1915,563012082741321781),(1916,1148557009710866622),(1919,38690312209626244867145781),(1920,51682885673013),(1921,594279228978057636565531295941),(1922,4686036006804967432286),(1930,11363716796102272516101),(1931,124809201172684),(1932,9408852906269178667168),(1939,1139542661885812940),(1940,1139529467276009619),(1942,23689691156),(1943,139104060350621),(1946,76473450412165205803139229),(1956,14905446626656480772125),(1958,114912388489348),(1959,11363716799951167463444),(1960,11474451344426820943934),(1970,1139542662221308052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569906 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c463d862103a1 0x21404a844d061e 0x1df41a786af0b8e 0x1a2c03f88190e5e) (w 0x19a41218081050e 0x2cc4c385a100b2 0x1fe02d8e3d017e 0x1dbc377830f067d)) (q (w 0x1cbc3be81d1186e 0x164040807d0af6 0x298c72840858b42 0x1684115819d0742) (w 0x261c0598084812b 0x16c03f8e3d017e 0x1640e280950cd2 0x142b589530486))) (q (q (w 0xf202dc03f0056 0x140c1de403d851e 0xf142a588b900ff 0xf605d803c810b) (w 0x3122082c38b0779 0x1fec4108a090966 0xd8c631898f0fb6 0x1bbc2bd87b906be)) (q (w 0x71414381b10166 0x22404a804d1912 0x16406981a31086 0x90c040805b0b36) (w 0x16e01586690c2a 0x137413181c30af5 0x54c24b87590f4e 0xa1c146808108e2)))) (q (q (q (w 0xac1218005009a 0xac427381c2812b 0x275413181ad0af6 0x90c04087590f4e) (w 0x107432584f28233 0x205c2b180b30a5a 0x4644c78d591732 0x13404a891102d2)) (q (w 0x243448b86690486 0xa340d180050382 0xac1478863050e 0x17042ce88430082) (w 0x244c02d802b007e 0x2b4a01fc05b0082 0x218c15280bb051e 0x19a427a84c703a6))) (q (q (w 0x2bc6ac873080b7 0xe2c422843b12d2 0x22e428183bd09c6 0x68c02d85510a96) (w 0x11c44898b17159a 0x24440e08093121a 0x185400280410056 0xfc36f80010dca)) (q (w 0x152c1f7807e80b7 0x1f203fc1870aa2 0xa1c3538d5912a6 0x1c44516848b051a) (w 0x71433482730e26 0xeda049c24300b2 0x10d42008411020a 0x16404980af0876))))) (q (q (q (q (w 0x74a03fc61500fe 0x1fe03f88b9058e 0x1c6402c84cd0315 0x1d643af83e3145a) (w 0xaec16389d50a9e 0xef428681d3054a 0x1fc26384c3096e 0x19cc2388b550b1a)) (q (w 0x1854020802b0486 0x16c01f86df0002 0x59c423407f800a 0x1640498cd10186) (w 0x14340ee83e30356 0x71c1528615162e 0x153a049c1d30576 0x196c56180930d02))) (q (q (w 0x136c36a82b9030a 0xdc4286860903a6 0x7c015867306ce 0xfc36f80010082) (w 0x25603f800500b6 0x144082cc891249 0x125404a83bf02ee 0xac33486150486)) (q (w 0x14603f800500b6 0x41406989530739 0xe4476f40958486 0x11e423d83bd0d66) (w 0xf1c04983091d82 0x19143258d85088a 0x209420a856309ba 0x1843c387af0fbe)))) (q (q (q (w 0x6142e080590346 0x2fc0bb89251252 0x25405780c30166 0x19a430a8081162e) (w 0x10433980510dca 0x1b7c000802b000a 0x14603f805b007e 0x1acc03fc21f0111)) (q (w 0x1bbc184878d08f6 0x19143258ef1088a 0x105440b856305ce 0x1843d787df104a) (w 0x322402681a30166 0x19a412180810b82 0x251c4a180938b42 0xfc372805b00a2))) (q (q (w 0x273201fc0050056 0x186c20a8c3704d6 0x1cbc3a587d50ae2 0x2e4347813c80a3) (w 0x1bbc02889a113ba 0x139c04580890362 0x25ac040800105da 0x166c02c819f009a)) (q (w 0x25640028c890166 0x10401f891d0442 0x1460158243003e 0xb9c3bf898f17e5) (w 0x1bbc3c68ec10b86 0x26a44d08c2f0172 0x166c0cf83d50102 0xa0c62782cc80b7)))))) (q (q (q (q (q (w 0x1d2c2b8861b044e 0x14402d87110e5e 0x68c3b580b310ea 0x19b402c8c89009a) (w 0x88448e896b12b2 0x7c0158243007e 0xba201fc0050082 0xa7c15282bb0b9e)) (q (w 0x88400286730bfa 0x25cc2d18041123a 0x34ca028c01f007e 0x16e44982cd1356) (w 0x161409185ff1c9d 0x3fc183810f06f6 0x293405c81df0356 0x25ac46280811342))) (q (q (w 0x5e4273843d00f2 0x19c64a8e4e8117 0x32cc09189eb00d6 0x214c11e81031716) (w 0x5e40458711069a 0x2fc05d887500b6 0x1440008771015e 0x25ac03c89730b46)) (q (w 0xac11088c5123a 0x1421e8041003e 0x15c44264051807e 0x43c65982cf044e) (w 0x10c02c801f0056 0x19cc0208de5007e 0xffa02dc005087a 0x20439f8cb9154a)))) (q (q (q (w 0x168c02d4067817e 0x38f4033896710de 0x144022803f0086 0x39ac002802b069a) (w 0x1cbc3a5834d0742 0x11401582430e22 0x1341ae405b80a2 0x39e42d1891b12ae)) (q (w 0x90c040856b00b6 0x139c370803f0082 0x18c15682a9054a 0x16e028802b000a) (w 0x19a41468e950d59 0x39c3d2844480d7 0x1e5c38d87a7147e 0x30c20187950f26))) (q (q (w 0x251c2d18b551252 0x90c33985b312ce 0xac0288669007e 0x26a40a74079800a) (w 0x186c723874b044e 0x204492810f0b3e 0x5ec02c892500fe 0x30c05980bf02ee)) (q (w 0x1e400f802b1c7a 0x144000868700b6 0x1421e80411bca 0x1f203fc67316aa) (w 0x90c26686690742 0x26a44ea82a900fb 0x1fc3898711145a 0x1a1c02d80790056))))) (q (q (q (q (w 0x1fe00280510002 0x16c015861b1285 0x2244a1408b8002 0x22c05f80b3043e) (w 0x1d7c516871901ce 0x1e403f80590eb2 0x16c01580510d0e 0x89c723408b8002)) (q (w 0x13416780b3043e 0x250c087859f1912 0x22c4ea8263054a 0x1640e288691542) (w 0x7c015824300fe 0x1a1c02d8079026a 0x19cc6f280510002 0x1fe002843d0082))) (q (q (w 0x22e1ce8b551259 0x1e4002802b0ce6 0xfc4a580510d0e 0x1fe000805b00fe) (w 0x137404ac1650885 0x1ebc3ef8497098e 0x2cc030847110e6 0x68c49681c5015e)) (q (w 0x45c02c8c89009a 0x16342d1894b12ae 0xac121807900fe 0x144343803f000a) (w 0xfc021800100b6 0x220444d890c80b7 0x24940d5808880ff 0x20cc36885e70b0a)))) (q (q (q (w 0x13dc56c87d7060e 0x1a1c4418d33055e 0x2d54121804100fe 0x144000805b0ce6) (w 0x1e41ce802b000a 0x19cc2948b5500fe 0xac00280410486 0x16c02880010d0e)) (q (w 0x1ac033877080f3 0xaa415688190e96 0x3040318e79111a 0x1a1c12186e109ce) (w 0x82c2b8894280cf 0x38f4368824d0fe2 0x1bf438c883300b2 0x1d7c3eb830f0612))) (q (q (w 0xabc27b8ad90eba 0x15ac03388871a66 0xfc002802b0102 0x16c02880010d0e) (w 0x19e01f804300f2 0x263c55184c70129 0x1d643af8873015e 0x68c49681d71296)) (q (w 0x34cc15784f70756 0x255c08b80590182 0x16342d1891b1122 0x90c000805b00ce) (w 0xfc00280410056 0xe2c781400180a2 0x10ec21a83b706b2 0x11c4263815d02ca))))))) (q (q (q (q (q (q (w 0x21cc4ab80010082 0x90c0028051038a 0x1b6a02dc03f0056 0xaec6ba851f0c12) (w 0x19e07b88910092 0x21cc3ef805b1296 0x71405780b300c2 0x322402681a3125a)) (q (w 0x259c4ab811700b2 0xac121858d0b46 0x140008051007e 0x21cc4b3806680b7) (w 0x4ac4968001008a 0xfc02880050056 0x21aa030c03f12ae 0x1234097886f0092))) (q (q (w 0xecc78b82011b22 0xb1c31c8b690c6a 0x11dc5f482bb0586 0x27f42fe88a1053e) (w 0x14a402280610d46 0x10400f802b0ce6 0xcdc028803f087a 0x16c002856b0002)) (q (w 0xff4100803a808b 0x2da431a85430766 0x2b0469d82c70c72 0x111c1838ab30436) (w 0x13744ea875f1546 0x196c1978d99054a 0xac35189fd0bfa 0x419b8041003e)))) (q (q (q (w 0x602d80050ad6 0x44b3808b1295 0x14339805b008a 0xfc021802b007e) (w 0x16ec78c83be8003 0x51c575400588ea 0x14240c689f30276 0xee1d384fa803f)) (q (w 0x116a01fc4b70f89 0x26fa020c41701aa 0x34cc15787d71066 0x20641e980f4808b) (w 0x17042c78b5113ca 0x12634385550bd2 0x129c29581ef01c1 0x155433e83730092))) (q (q (w 0x17a42e086870b1e 0x249c08a80988093 0x2e0a028c00112c6 0x19e4111405b8cea) (w 0x12f410e843480c3 0xcc464b40678d2a 0x352a035c61500de 0x3c9a037c675081e)) (q (w 0x140c111407986d6 0x25a03fc0010ce2 0x2a7c33e408b82c2 0x277c24940958dc6) (w 0x12637286650092 0x3be45168ed1084d 0x149415287131ac2 0x1e204cc169135a))))) (q (q (q (q (w 0x52461140d5897a 0x3d6796853e81c3 0x40e0c0823d0295 0x39a04dc0b30135) (w 0x33d2027c04f017e 0x144c05a41058a0e 0x449340b586e2 0x4661218da0821f)) (q (w 0xef2091c19d04a9 0x15ba092c4bf09a2 0xaa094c4230c96 0x449b81b30e6a) (w 0x4ac1ed89348257 0x449b802b0486 0x32606482628257 0x4be0d98243041d))) (q (q (w 0x296209cc0bf1e29 0x45449b413d8d0e 0xc6d34147821e 0xd9c00f850904ce) (w 0x11a40c683bb07ba 0x14d2001c35713e6 0x3724030401f87ba 0x14242a78d6f003e)) (q (w 0x103c2328c2680c3 0xbe420786428293 0x4410e80128297 0x30ac06889e108b2) (w 0x103c23486531af6 0xde422e414f8296 0x352c12880d919e2 0x53c15140d988d2)))) (q (q (q (w 0x2744f080130a02 0x2760a584690016 0x11a404e8d7b01a1 0xfcc1bb409d881e) (w 0x19d412880d9058a 0x11a404e8d95019a 0x27666b814b081e 0x130c25b806f0779)) (q (w 0xaa037c55f013a 0x4493809d81e6 0x98c4d58c3e819b 0x24920a5c16901b3) (w 0x45400d40cd819a 0x53e18585608037 0x223a0aeca3101c9 0x38a43ae80870fce))) (q (q (w 0x179441440878366 0x9640ce81a10c9a 0x8a4745416184aa 0x59624d82be82c7) (w 0x25a09ec6e10279 0x277450a409782de 0x30ec59c41759342 0x2dbc220417781ca)) (q (w 0x17ac18989a1148a 0x1d1450b417b89ca 0x26842738a148313 0x17a40ba418b93ba) (w 0x7c2a3417589ce 0x63e1e58622831b 0x11ac02d82530659 0x156c6e6405b8cea)))))) (q (q (q (q (q (w 0x64632e84570a8e 0x16e000837100b5 0x5b20cbc8fd10b5 0x5b62f486471baa) (w 0x11a428483450319 0x132430483bc831b 0x1bc0c689f30006 0x6ae076802a831b)) (q (w 0x6ae0d5800112c9 0x11a46e78bd5031a 0x13144d38a50831b 0xd14015801f01e2) (w 0xcc402184750c2a 0x6c608a812a835b 0x6360c681ab035a 0x194c32e854108ad))) (q (q (w 0x1ca0d5c6bb0d82 0x254c435884d1a32 0x1d7c51688150e52 0x20415782610eb2) (w 0x7444440738486 0x1ce70880731116 0x1462c6859700a1 0x402880730055)) (q (w 0x6140c3804309ba 0x9ec2648ba70a8e 0xcc4350837b07ce 0x16fc234806f031a) (w 0x11a46e7848e80a3 0x2c02f835480e7 0xc7417a81f5060a 0x1bc234807307ba)))) (q (q (q (w 0xf744f081950d72 0x634361805100e6 0xb2c0d5400b88d2 0x2c234831d1b52) (w 0x132406d8ba680a3 0x11a4005805100e6 0x3c2005c18d0d86 0x2c095800b022a)) (q (w 0x149c2a840518056 0x11bc26280d5003e 0x34cc4b4883a80e7 0x68c40a87590e62) (w 0xabc77f895081ab 0x24d42448889005a 0x17c1ad858d01aa 0x6140c38e1b0432))) (q (q (w 0x3bb405784dd0772 0x23bc60283dd1172 0xcc41b6804300e6 0x1314005818d0d86) (w 0x2e015805108de 0x2c2e5865d0ca1 0x11c426288b906ce 0x10042258422805b)) (q (w 0x152c1d884950b22 0x11ac283817f032a 0xc82028c0c30cde 0x1440df88890376) (w 0x19d423586830b56 0x15ac23e89251226 0x2542028c02d0016 0x146028805f8002))))) (q (q (q (q (w 0x1ce06980f3021d 0x4486832b1229 0xb4005805100e6 0x1462c68d30805b) (w 0x1ce000806b071d 0x243408a8051121d 0x24d2039c00b00e6 0x1cc028859f0676)) (q (w 0x5ac08740518016 0x454078c90d00e7 0xbe005812b005e 0xfb41f080d310bd) (w 0x217c0698c52831b 0x36c2a84195805a 0x6340ca84c90bae 0x10c235821700d6))) (q (q (w 0xbe30a802d005e 0x131447984710dcd 0x11c416581d880d7 0x1ae017800b00d6) (w 0xf1c5d183471b2d 0xd242a884dd05c6 0x12e405782cb007e 0x1af41418f6508e2)) (q (w 0x1ac1de869500ee 0x144016800b0256 0x2c11784c5005e 0x19d42d58682805b) (w 0x2c235803f8002 0x1ae0d88051805e 0x14403580f11241 0x2e015800b005a)))) (q (q (q (w 0x2a6a028c2a713a9 0xab44d489dd1d66 0x960128b3e80d7 0x37ea06dc6fb0d5d) (w 0x91c0d08161036a 0x96412a864d048a 0x18f443a40f18b32 0x4544a0416183d6)) (q (w 0x30246a241159262 0x5720c6c22d1312 0x5c20aec66f0186 0x36c2454171966a) (w 0x36e3348a2d1366 0x103c0a680671931 0x8e410140678646 0x6864c582ce832b))) (q (q (w 0xd3c5ab8197137d 0x1fe44d98a4513ba 0x188c25384990ff6 0x19a42e085551a72) (w 0x17a41ea86df0d0e 0x129c69c41978b2a 0x3d444ea41ab8b8e 0x144c28c83bc835b)) (q (w 0x6d6269837e8363 0x43fa809d0f65 0x7e1f9801e813b 0x2820e3c0230255) (w 0x19a40f240a18cf2 0x73623787608397 0x40a05ac6790169 0x11a4030410387e2)))))))) (q (q (q (q (q (q (q (w 0x74e000841880c3 0x17920ebc59f040d 0x119c09941d98b2e 0x46633781188267) (w 0x58a0eec5af07d5 0x28c03a41638b2e 0x28e2d88a6e80eb 0xf220efc5af0fdd)) (q (w 0x60c04241e589ca 0x5d63718174810b 0x16b200bc593002d 0x194c0c841838dca) (w 0x54e0a982888323 0x1eca0abc66502ad 0x43fa41e78656 0x6a43df41e783ce))) (q (q (w 0x6cc04441e783ce 0x79c2d487b503d3 0xb1400087f50f66 0x39c00c825a83cf) (w 0xa846db4019817e 0x1f3463e40e78d2a 0xa2c581864713ba 0x2d0c17787110e36)) (q (w 0x2f9c292815d135e 0x5bc05e866b0486 0x193c325890a817b 0x68c33783870846) (w 0x3c004809c82bb 0x35bc02d80098026 0x3e235856d176a 0x63a009c46b0209)))) (q (q (q (w 0x17040a941058bd6 0x2514058802a82a7 0x292c4a1418f8002 0x5462aa815083d7) (w 0x4058c0b11289 0x400e894483df 0x351c6aa41f58b82 0x1d1c01d85728403)) (q (w 0x17a44a388f1148a 0xe8c46e403b8b2e 0x3b1435487350c46 0x1d2c3fc8b57133a) (w 0x12b424e803b1032 0x1140d9894711e2 0x21c15486871ba2 0x201a01dc5970bd2))) (q (q (w 0x5b652289dd02da 0x36f479480cf0139 0x8062078200819f 0x9201bc0371aa9) (w 0xcc01b4025804e 0xde1438f4e804f 0xb3206fc67901bd 0x224c13189ab026a)) (q (w 0x80e2db892e826b 0x38ba103c16b12c5 0x2454445884f00aa 0x146028807c80ab) (w 0x2208cc28f0231 0x2ed4004420b96f2 0x118c0bf831f0692 0x2ed42bb820a842f))))) (q (q (q (q (w 0x4e46ad420b88c6 0x86e4bc864f0812 0x8761a4850f0011 0x153c2a584b7003d) (w 0x140c004421f88de 0x7360e6821f0a1a 0x19743908d2b08ad 0x87e33c86d90db6)) (q (w 0x38ea111c2bb0a3a 0x89e24c84a70d52 0x2222116c3ed0011 0x129c61c422f983e) (w 0x8e61c082d4846b 0xe820bbc1770305 0xa1c62541838486 0x6c403384568477))) (q (q (w 0x542078679029a 0x1ffc113401588ca 0x89e25e800880cf 0x44003800d0139) (w 0xe40198abc800f 0x4635c8c5e801b 0x246c5f781710c51 0xe6069884c8067)) (q (w 0x2761d080a903b9 0x2a612c8ee504b5 0x69a086c10d11f1 0x163c4ad417185e2) (w 0x33ec03a41a792ca 0x37140a680758012 0x30ac10c80d10402 0x119c66b8d7b081e)))) (q (q (q (w 0x53633a8001081e 0x8b402dc19b00b5 0x4ec0c881d28337 0x1fc2848547003e) (w 0xf8c1f7800880ff 0x11ac000807e8277 0x371417c807480ff 0x86461580d10402)) (q (w 0xed42338cd71af6 0x1d633a8001081e 0x66a068cbd50241 0x142403f854719ea) (w 0x74492407f88d6 0x203c2df810f0243 0x6465ea84951b4a 0x12540c8807510c9))) (q (q (w 0x66e0dd88888323 0x21ac0cd8859023d 0x1854021819101a6 0x2ec12181f6823f) (w 0x6ee491892502de 0x1d40dd84a50379 0x1254021811f0222 0x292c4ac411f8c2a)) (q (w 0xf5c14b41d392c6 0x306414b41dd909a 0x19d400081dd07d2 0x7cc4a841dd8662) (w 0xdc0c18e0d0d92 0x1e1c3be870313ba 0x90c0ee85330672 0x163404080010dc2)))))) (q (q (q (q (q (w 0x25120f9c6870cd2 0xc1c0e981f303d6 0x40c0d280d71aaa 0x10c19881a90602) (w 0xb8c05781e7004e 0x335c6bd807509fe 0x424a840f076a 0x137430a86c30cea)) (q (w 0x19a4080892481af 0x35c0d2c92f021e 0x6f206bc11f0c2a 0x7ae10181d38946) (w 0x47c06b841b0086 0x129414a40d78c2a 0x69630a81a483e7 0x128c101420188ce))) (q (q (w 0x185402184670402 0x6f60de89228403 0x47c30a80430402 0x64206bc0d708ce) (w 0x47e30a80430376 0x240418b4f0449 0x369442c80e70c5a 0x34544f588130466)) (q (w 0x7cc4a14083800e 0x47c069819b0106 0x18545ea8dd90086 0x1c24a80d70492) (w 0x35c12481a50107 0x80c0e98007092a 0x92430a80830086 0x20e003849501ae)))) (q (q (q (w 0x1854087813f1249 0x5e44f58f34823f 0x66a0c8c0071a2a 0x3420c8c19101a6) (w 0x10c08f819103e6 0x125406b82490c2a 0x20e003808308da 0x692068c1b302f9)) (q (w 0x20c30a804303d6 0x1c24a80d70492 0x2dd46c088328107 0x3544a840d78dc6) (w 0x23c0af849501ae 0xb040fe81ff0086 0xecc1e0833103de 0x203c6f785590a36))) (q (q (w 0x39c342858d0012 0x3cbc03b81db0352 0x33c26e80af004e 0xed42338cd7029a) (w 0x19d400084950492 0x23e00380830d86 0x33e277816919d5 0x19b400e8a43002d)) (q (w 0x35e0878925002f 0x28a44268e99109d 0x634004831113d6 0x1b0432e85bf19e6) (w 0x415081790d7a 0x19d4341858d0186 0x21b2073c0070dc6 0x301a08fc86b1d32))))) (q (q (q (q (w 0x27e3608def013e 0x27c0c080d51099 0x10c37180e7031a 0x1a0c2c685ab0662) (w 0x1af434b80790cea 0x47c15086c10b7e 0x10a03cc0010186 0xa94043409f822e)) (q (w 0xe44a88a290bd2 0x244a01cc00701a6 0xe206ac9151d32 0x63406a80cf1882) (w 0x11b41c7809f0dc6 0xa8436085bf00f2 0x35c25280c3023e 0x20c0478001092a))) (q (q (w 0x67454385bc8073 0x6cc0438b030456 0x250a04fc5e90b2e 0x39dc00089451d32) (w 0x23c01c80cf9246 0x6cc46e8d828073 0x258c060888a811f 0x28f402186e3011e)) (q (w 0x19d400085ab0662 0x92426e8467081e 0x125403a8cd7024e 0xe40d480070b1a) (w 0x3c144a140d78106 0x35c4a282211296 0x92426e80390002 0x35e00384950106)))) (q (q (q (w 0x39e4b984a31259 0x45e4b184a3124d 0x129c71a8929013d 0x21c15682a90946) (w 0x27e2f485970dc6 0x25ac33780c30151 0x1b8c047411f925e 0x3a646bb408f8b2e)) (q (w 0x128406187510ffe 0x13ac04f892f023e 0xab404784e10a56 0x4440408243010e) (w 0x165c2f486e302c2 0x2892047c001022e 0x19a42458037051a 0x23e04780e6813f))) (q (q (w 0xea08fc28d0245 0x3ae40008945087a 0x23c49182211296 0xe6041803901ae) (w 0x355c79785bf17e1 0x48201dc001029a 0x24c408789d70b7e 0x256c779886a8107)) (q (w 0x2594779886c811f 0x1294061808f01de 0x424a803b0106 0x25940a8895a8077) (w 0x77429887068107 0x6540d0824102be 0x18143698b8b0cc6 0x40c04186310c6e))))))) (q (q (q (q (q (q (w 0x34841808f4d072e 0x6a419a80590b1a 0x18540218cfb0326 0x9c1da82e30002) (w 0x13fc6bd81e70cea 0x92466b80af00ea 0x1c2078467092a 0x25d40d38082804f)) (q (w 0x6a417c85aa811f 0x2bc013808f0362 0x9241da8cd705c6 0x9e0038001092a) (w 0x4d2047ca331261 0x6cc06f80cd0946 0x185402183310486 0x23c000811702c2))) (q (q (w 0x3bdc492408f800e 0x256206fc92f01af 0x37c06184a301de 0x9c08b808f01ce) (w 0x19c38b40278002 0x1b9403880e5050e 0xe401d802680cf 0x8417b4027831e)) (q (w 0x343c0e789808043 0x1f044d989dd16ae 0x96a01cc6870f86 0x8617b8021017e) (w 0x26b414382ab1449 0xee1b28b3900e2 0xec59c828d00e1 0x3a4404f403b86ca)))) (q (q (q (w 0x1d643eb8a2d1066 0x38c69982af09f2 0x1872038c6df0d0e 0xc2c01d408f85d6) (w 0x90c0b38047165e 0x4145ae8ec48077 0x47c01b80f10d52 0x20bc38187e10ffe)) (q (w 0x19a45ba8833105a 0x27e2cb86df0d0e 0x38e42b84af1105 0x24c408780451259) (w 0x21dc4378070808b 0x12bc24e84ad10e6 0x38c0408e11008a 0x11ac2a5817f00e3))) (q (q (w 0x2c2c0807500fe 0x1c2071c027092a 0x1fc03a80e30a16 0x9c24a800b0b02) (w 0x2f1c5f68b7a80e3 0x27a071c931125a 0x22544458881111a 0x214204fc89110fa)) (q (w 0x10c4b089670076 0x12741c78081016e 0xec42a40b78186 0x2dc4b2896f123e) (w 0x12741c780c3013e 0x2e1c1da80e30102 0x7c1c5837b071e 0x13742858009078e))))) (q (q (q (q (w 0xf7c45c8551176e 0x160403881850286 0x1fc23580010016 0x33201dc027092a) (w 0xfb42a8818500ea 0x11ac009805b0012 0x1c624a80270076 0x160403884af0529)) (q (w 0x10c0c283310016 0x241f685510c2a 0x11ac24a801300b6 0x662009c0270076) (w 0x2d0a013c6e309de 0x2ec0b780bd080a 0x1014085403b8cde 0x2974245405b880e))) (q (q (w 0xa3439f40718cd2 0xf3c669407f850e 0x1bbc03f8ac5151a 0x90c3348dd1008e) (w 0x3832023c6870dc2 0x19bc5168a0b1572 0x2de2e0815c813f 0x1aac40883cd01e9)) (q (w 0x193c32384050272 0x282c4d984230842 0x5a4061866f145a 0x28940eb81de817b) (w 0x47c01b86ab15aa 0x28b44d986fd0f9a 0x13ac38987170e36 0x1642ef80eb09c2)))) (q (q (q (w 0x74201bc6870cd2 0x26cc37e823b18ae 0x37442cc87590eba 0x7ec33481b31b06) (w 0xd02066c6870486 0x1cfc1eb86ef0062 0x15c458f8ca918ae 0x1bf459581cb03ae)) (q (w 0x1643898717145a 0x23a018c59f0346 0x8c2047c2eb0412 0x282c09c8423080e) (w 0x90c0618713145a 0xa341438669130e 0x2e2a072c0c315fa 0x1c58540e7800e))) (q (q (w 0x3d6003814081e3 0x28a2036c00700d9 0x1c02b4103800e 0x1e003823e80af) (w 0x3272082c0d10231 0x16842f481b30afe 0x37e4706410b8dc6 0x383208bc8b5021f)) (q (w 0x27dc0f041198486 0xa1c71a411f86e6 0x55c4e181188243 0x15f2091c1a30cd2) (w 0x49e708886502de 0xa84085870f010d 0x31146c387cc8217 0x4d40af810a826b)))))) (q (q (q (q (q (w 0x45e38927071e 0x24b4371890d00b2 0x8a40d7857e8217 0x842a4413582c6) (w 0x209440f870314ea 0x4d471a823b048a 0x47c2708cd30ede 0x65c04a81ab1a72)) (q (w 0x42c49786690d0e 0x16437183d5024e 0x23a4494892d121a 0x86000838f124e) (w 0x90c06880a9010d 0xb9427085d48153 0x78429b87790c46 0x1dfc3e187fb0a92))) (q (q (w 0x2012085c3d50dc6 0x101408f8d7712fe 0x108421182e50c8e 0x17c2f4810b1416) (w 0x434337838f0d42 0x1b8c00080d307aa 0x17e23380210186 0x44ae80e512c5)) (q (w 0x19bc4b580a881cb 0x4d42f4857d02de 0xf5437180c301ca 0x138409040a980b2) (w 0x25469c8afd023e 0x39409a80a90d0e 0xe3c061805900be 0x1b8c23380210cde)))) (q (q (q (w 0x17e00083d5021a 0x84061800101a9 0x289202fc05f08ce 0x17c056409583b2) (w 0x1082010c4670042 0x119c067405f96fe 0x31ea010c02108d6 0x282c595842300b6)) (q (w 0x16402f87130e2e 0x1e8c0a78c7a80b7 0x16c4a48d870f0e 0x24c406183d50cde) (w 0x253c4b78975123e 0x4c1c7802112ca 0x8623584670002 0x16e0b481e31105))) (q (q (w 0x16c12181b301b1 0x26a46c1405b924e 0x8ba054c71100bf 0x254405480eb02d2) (w 0x16402d80c301a6 0x16e23386930002 0x449380df1259 0x23c06540a988ce)) (q (w 0x25744b0896307aa 0x2a4000812f0186 0x16e02d8001071e 0x78c627869b01e1) (w 0x2f4389869e811f 0x211404788810153 0x46c0fc88630506 0x104c48e86e5018e))))) (q (q (q (q (w 0x16c486891b0186 0x6f4488405b88ce 0x119c235802100b6 0x2ec06440218026) (w 0x5cc02c80cc80b7 0x41114037806e 0x86010803e811f 0x6cc3d187eb0251)) (q (w 0x30c01fc66f1b0e 0x24c40248924815b 0x5b440c40499252 0x1a1c2c785550926) (w 0x2f40608888817b 0x12205ec6690486 0x8dc03a404991d2 0x19d451e8cf30266))) (q (q (w 0x3562065c40f08da 0x1634137868d1cc2 0x17bc2f8875912a2 0xabc341879d035a) (w 0x13bc0b480e11a66 0x90c00089651116 0x43c2c440cd8102 0x225408b8888819f)) (q (w 0x9c07640d58486 0x215a066c0cd01aa 0x36f443b886d004e 0x32c06680af0176) (w 0x11b419880430002 0xe7c63540cb8cea 0x1e44a48a3f026e 0x5c4389875310da)))) (q (q (q (w 0x254404f8e0d0076 0x44ae8965124e 0x249201dc0810486 0x90c2f480cf007e) (w 0x256c0778930807f 0x1634021803b007e 0x249407989268077 0x1a0c065803b0186)) (q (w 0xcc423686750002 0x256412180ce8077 0xfe00089630bd2 0x2ec66b812510e9) (w 0x103c679803f015e 0x9c449846d0cea 0x24ba013c00112c6 0x17a42cb8027015a))) (q (q (w 0x401d897712c6 0x8400983310086 0x88400580b0804f 0x9a2013c001004e) (w 0x222c6798a3d024a 0x259409e80c110da 0x237201dc40f0486 0x1d0c2e38735199e)) (q (w 0x20641548c490d56 0x17c04381fb1ba2 0x20412185e90d0e 0x256c2cb81b30cd2) (w 0x401d803f948e 0x2da02fc46d0cea 0x449389510b3a 0xcc4021805f007e))))))))) (q (q (q (q (q (q (q (w 0x2f46798124807f 0xec523895b10d6 0x19d4000840f19ae 0x124493403b88da) (w 0x2bc06180bb0076 0x4009843d007e 0x9c01083310086 0x251452389428077)) (q (w 0x48a01fc00100de 0x30c4a8859d0b82 0x2b2024c001124e 0x37c4ad85970bd2) (w 0x10c01f8049148e 0x9c01d86a10662 0x2592013c0210026 0x17d44a1403b8d8a))) (q (q (w 0x1b7c110800b128a 0x4013803b0dc6 0x9e01083310086 0x68c563874d0d3d) (w 0xfe4a889271116 0x249406180991111 0xfe000803f01e6 0x5433a869303c6)) (q (w 0x17e07989588093 0x21e000807992c6 0x190c26684d110d5 0x243ac82f9145a) (w 0x90c0d980a104c6 0x103c0a4800112a2 0x48c09287648133 0x170455d8a4710da)))) (q (q (q (w 0x21c37280990b3a 0x11b40008149081e 0x23204cc3310086 0x39ac032805d0696) (w 0x115c6ce886b109a 0x1b6c06381f903ce 0x30c66c80410cba 0x147422f81e30576)) (q (w 0x19d40008889124a 0xcc402186e508da 0x249c06181228083 0x1b942ce85c1148e) (w 0x2494054804080bb 0x2640aa86e500ba 0x12419880430002 0x54001818e8083))) (q (q (w 0x1bc0c740038002 0x614082886a802b 0x25444a1892500c2 0x1d5413e886c8093) (w 0x249c03080c3030a 0x16740d1801d128a 0xc11080490b82 0x5419880430002)) (q (w 0x8400980270082 0x21b405d81f68007 0x1bf41ba4015818a 0x1d440b9828700d6) (w 0x4640fb8a5f0e96 0x1a1c0fd866d0346 0x213a00ec6e10486 0x9401484d9069a))))) (q (q (q (q (w 0x33140dc8cd70062 0x2bc05f80b3025a 0x258c07b888b003a 0x25944a88015101e) (w 0x1854021800112ba 0x204121858d0a52 0x21aa00ac467081e 0x256402c880f00b6)) (q (w 0x90c00186150086 0x18540448042803b 0x6cc001801d0366 0x1b840408036803b) (w 0x5cc26c884c8043 0x335c02380250052 0x2cc0968cc50372 0x4e44358021015e))) (q (q (w 0x2abc068813d1112 0x14a430a895312b6 0x119c20780810486 0x7a433486a10366) (w 0x10c0098015003a 0x249a009c0030c2a 0x56000895101a6 0x6cc121820f1249)) (q (w 0x34c0808930803b 0x7600a801d0cda 0xc30a80430026 0x185400e80428027) (w 0xc00981a9003b 0x250c09f894e8027 0x150400888968043 0x85c105818500ea)))) (q (q (q (w 0x2512008c467081e 0x185400080110042 0x4e0018013003a 0x760df8d110011) (w 0x25744a880f71115 0x7a40a588888043 0x21c01082430366 0x2d4047801d0002)) (q (w 0x10c009800108ce 0x249200ec0030c2a 0x6cc07980c90186 0x185402180590486) (w 0x7430a8043002a 0x4405840158006 0xb1c10f40118002 0x42358509001e))) (q (q (w 0x3c00881bc801f 0xc30a8043002a 0xc30a83530026 0x17241d68b028007) (w 0x133401e8ad30e96 0x19a405d849f0962 0xa3c12186870dbe 0x12642538264801f)) (q (w 0x4634386df09ce 0xab43d3878f00fd 0x19a412181ad0226 0x4e20484f10d0e) (w 0x3fa00ac2431d95 0x28b438c8aa30032 0x5200cc7590ebe 0xf5425380190c4e)))))) (q (q (q (q (q (w 0x7614682430cd2 0x1f343e0870300f9 0x19a012c2870043 0x14b429583651672) (w 0xc54253849909ca 0xa61438e54804f 0x3ea018c9a900a1 0x1fcc2fb81d50426)) (q (w 0x70c36883ff0e3a 0x2a8c419804f1bb6 0x1d7c3eb87110e52 0xabc699830919fa) (w 0x13dc3438ad90116 0x70c347857a806f 0xf64d089dd149a 0x12ac32a89b51255))) (q (q (w 0x36306800c8083 0x26cc4d08d410d5d 0x11e49587c30f82 0x1265ab89e30c31) (w 0x358c5ce81c90409 0x12458185ef0612 0x4740238131094e 0xf5433484e70d0e)) (q (w 0xe0404e404f8b42 0x20643a587c10d5a 0x129c0fd40518cd2 0x111c1d480a30712) (w 0x1444d0818b0172 0x1a1c08e82ad0552 0x18043e140518486 0x16e1ea85370ba2)))) (q (q (q (w 0x7c2008c6a90021 0x4ea02ec21114fe 0x1862a585510a06 0x19a414784ab1519) (w 0x21dc10a886280cb 0x2112033c87310da 0x213c42a884b042a 0x102035c84910a2)) (q (w 0x2504433890f0dc6 0xbb402d4041927a 0x92c4b28975123e 0x104033828f0956) (w 0x16e33480010006 0x219c48783d500c9 0x1b8c2738687127a 0x24f44a0893f0082))) (q (q (w 0x16c28b89728083 0xc020800109ce 0x16c04b897680b7 0x4001804100ce) (w 0x1f3438d8d8880b7 0x139c0e383d50a7a 0x264a032c0030256 0x1944b08bc90176)) (q (w 0xc09584e70002 0xc095806702de 0x1c446c440658002 0x245448d816f02ea) (w 0xc095806700ca 0x5ac48f40658002 0x4ac000806512ca 0x2dc46c440658006))))) (q (q (q (q (w 0x1d60b5894480df 0xc09580651222 0x5bc02040658002 0x19402d404190ce) (w 0xc020806702de 0x1c2020c0650002 0x1a1c14780bb001e 0x24cc43482211d72)) (q (w 0x24444a788f1128e 0xc03280411296 0x1f3408488b0801f 0x2ec4d6871b054a) (w 0x1061ea86931b12 0x26b44c982a51849 0x1044b08bc90176 0x1a4c0e3812b0002))) (q (q (w 0x1060b7800f0006 0x10402dc16b10d9 0x106001812b0002 0x1d8c26e8f491725) (w 0x98c14d8d61036e 0x26b44d487cd054a 0x1c4438d83e51d4a 0x5bc05d82431b12)) (q (w 0x245c48a891b10c6 0x71c000804111ca 0x106001812b001e 0x2444032c00100e9) (w 0x106001812b0082 0x181c14784ab00a5 0x9dc49f86e507aa 0x258a029c003127a)))) (q (q (q (w 0xd44d64067812e 0xc3405d806f1326 0x5bc00080670b2a 0x3e0208053001e) (w 0x104007809712e5 0x219c000805a801f 0x218a007c00f0006 0x3c020891d012e)) (q (w 0x24440328932801f 0x4aa007c003001e 0x1c344b240358006 0x622020c4e70002) (w 0x8344ee87cd118e 0xebc4d687110e36 0x2e4c6c482850516 0xd402080810176))) (q (q (w 0x3e00783310086 0x10601182ed12e5 0xd4020816f001d 0x98c0d98962801f) (w 0x1c4415289a91ac2 0x41218d89135a 0x592020c4dd0176 0x12541e689ef12d6)) (q (w 0x8343e6853b0a7a 0xa2c1d789ad0e36 0x2e4c6c48283050a 0x29404080410176) (w 0x401180788083 0x8c0b780408047 0x3e04b8035001e 0x443680f310d5))))))) (q (q (q (q (q (q (w 0x1063e481768047 0x3e0f7800f0045 0x2e294800b0441 0x38f448a4023801e) (w 0x1d4c4d487191b06 0x2ec029c48b0e96 0x16e011828f0002 0x25a40e68187109d)) (q (w 0x2aec0d184510076 0x1bf441289510b3a 0x424587510e06 0x122a01dc0bb051e) (w 0x19612181b30e6e 0xee14780bb0076 0x194493824305a1 0xec000828f0176))) (q (q (w 0x16c01a83310086 0x9fa011c023001e 0x3bdc435402d805a 0xee43a800110da) (w 0xea02dcef70849 0x8c4398003005a 0x40c035400f801e 0x5e40d686bf054a)) (q (w 0x1a144b2888b09ce 0x134c03b8d570c4e 0x258c1ea81c70542 0x3c0008945122a) (w 0x247a011c0030256 0x355c0b58911014e 0xb4103891c805b 0x4001812b001e)))) (q (q (q (w 0xf43a540238046 0x90c08c804d03da 0x25442ac80af09ce 0x289c37388eb12ca) (w 0x71c15084d31aae 0x23e44ae894512c6 0xc095800f0002 0x5c4a1402d88e6)) (q (w 0xb8c0578083014e 0x134c6ab86e711d6 0x11cc00780010542 0x8c016805f0b2e) (w 0x51a00bc0030256 0xfa011c001014e 0x3bcc0da8ef90576 0x248c01181150ce2))) (q (q (w 0x6c0078017125e 0x10a00bc0030256 0x400b896102d6 0x2e00580030256) (w 0x1c6c22487cd0469 0x24c21f87130e22 0x1a141e880e90486 0x137c27389651d5a)) (q (w 0x257447c866909ba 0x41ea86271116 0x37dc02c86e503ca 0x39a00bc3d50dca) (w 0x313c07e80dd001a 0x3674078815902b6 0xaec75686db0d36 0x5e426e84e712ca))))) (q (q (q (q (w 0x1b94027400d8002 0x6e000895d11f2 0x266a011c6e51511 0x6c14380110042) (w 0x1b943438d630092 0xf54000895d11f2 0x30bc377401180b2 0x2fc05980190f1a)) (q (w 0x4c40238053094e 0x257447c86e50cd2 0x66121891507aa 0x9449584990039) (w 0x34008819f0032 0xc00b8173109e 0x257447c838f001e 0xf54313888b00b2))) (q (q (w 0x400586e5122a 0x38d416d86aa801b 0x19a40bb852d0476 0x4604084df0dca) (w 0x2ac49584a70435 0x200c3e38a090022 0x1c0c4d989a102f6 0x1df45748b2b0e36)) (q (w 0x2bec09a87870efe 0x19a418683d500b2 0x46000838f0dca 0x1abc0788283189d) (w 0x2d5c3ff80270066 0x6cc6c187ad0eba 0x1a1434d86db0bce 0x1b943348ead0576)))) (q (q (q (w 0x239448b8001071e 0x247c274888109ba 0x8e200bc01109ce 0x20643e086470812) (w 0x293456f80bf0166 0x19a412181b300ca 0xe3c5e289170dca 0x6600b80110002)) (q (w 0x10243f383810129 0x20643e086470c96 0x360c5268adf0eba 0x19a418982430366) (w 0x4447289170dca 0x641468287002e 0x34000838f178a 0x3601a800b001e))) (q (q (w 0x54c14687590029 0x36c42c689511086 0x44b2895d08e6 0x1b9427484e70023) (w 0x44218950802b 0x1c4c3e18176802f 0x25442ce81528033 0x23e423986e50032)) (q (w 0x51200cc00112ba 0x2c0c72e85ef0d52 0x19a45fe80230072 0x6e343828d0dca) (w 0x4c05c81530f4d 0x1d1434381ad0036 0xa3414386e500ba 0x4c2ce89508027)))))) (q (q (q (q (q (w 0x5c00c81690022 0x257447c84730dca 0x102008c0150002 0x1d7c6c140138e32) (w 0x4e04080110026 0x1c7c37a80f90135 0x4e411d81630e86 0x28b44d98d930ffe)) (q (w 0x10fc3ac875d0ebe 0x90c5e283151b06 0x14bc29685970cd2 0x44372811109be) (w 0x2c01a801302d2 0xe040144013801e 0x1f9c06d856f16ae 0x192c20488190f82))) (q (q (w 0x1d643ae86470802 0x6cc6c18adf149a 0x165c37286690486 0x3400884730026) (w 0x254a009c00b006a 0x4404080131dee 0x360058035001a 0x2c00681f51285)) (q (w 0x25841c78bc4801b 0x44b08bc90002 0xd4c0018011927a 0x11c40a1400d801a) (w 0x4e007800d098e 0x257448a809312a1 0x5601a800b0002 0x2145c38bef03a1)))) (q (q (q (w 0x1bf4419867d123e 0x360c0b5875d0fae 0x137401a80150366 0x131c238800b0026) (w 0x41c7800d001e 0x213c1e3825c8027 0x73414e855117e2 0x6142e081a30b3a)) (q (w 0x11c4263800112a2 0x137433e895a802b 0x20cc0c28497039a 0x546c18ef70fae) (w 0x3423880130016 0xc008800d801e 0x249a006c00d06a6 0x2c1cd800101ae))) (q (q (w 0x16a008c035001a 0x23c44a389231cee 0x401a8011128a 0x24f2008c00d0016) (w 0x252c49680030736 0x38a008c011001a 0x154426e83c707ea 0x4e23a80010a96)) (q (w 0xefc69b80451105 0x243423a80050026 0x249c0c280730b2e 0x3c00080031242) (w 0x16008800d0016 0x14a44ae839d1229 0x5ac0e0400b8002 0x4400280350016))))) (q (q (q (q (w 0x153c25d801e8017 0x61478084dd0a96 0x2c002800f08ea 0x1092002c0350022) (w 0x25844b3890105a6 0x24b402180c30002 0xc002893d001a 0x1c3018226800b)) (q (w 0x1e68886711bfa 0x30fc05f835d0e21 0x1854000895d0ee2 0xd42738081000a) (w 0x81c0e3800b82d6 0x3601a80010006 0xd400686e10015 0x31402b888a8017))) (q (q (w 0x360b4816b028e 0x18c028823d1dc1 0x139c0408615109e 0x81c370817302be) (w 0xc002800b001a 0xd40b58001006a 0x2e00286150086 0x14000802f1289)) (q (w 0x125a006c03502d6 0x21b42388b79043a 0x7144938aa11116 0x2514121839d006e) (w 0x164002861512ba 0xd4005800d040e 0x10c01a816b0002 0x27ba005c0050c2a)))) (q (q (q (w 0x1b477c804b1b22 0x407a8d11000e 0x1c2c30d8950800f 0x28b44d481830062) (w 0xd44ae87130e22 0x3e00082430016 0x1ec03483f10121 0xaec20f80e70012)) (q (w 0x8f44458c4f175a 0x30fc427815f02d2 0x19c436800f069a 0xe6c4938007040e) (w 0x400189651c02 0x14a401a800b000a 0x152001c03502d6 0x131c0c2810700c2))) (q (q (w 0x249c436800f08e2 0x2514121839d038a 0xcc4005895d12ca 0xc006820700b2) (w 0xd40b58001006a 0xac00286150086 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h20 h27 h44 h59 h92 h96 h114 h122 h124 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569906 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),Z2064,Z2839⟩,⟨⟨Z344,Z3969,Z344,Z344⟩,Z1496,(R u37 Z2291 37),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z648,Z4095,Z648,Z648⟩,(R Z1761 u114 114),Z2409,Z3337⟩,⟨(R u96 Z817 96),(R u37 Z1908 37),Z2641,Z3654⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),(R Z2139 u44 44),Z2875⟩,⟨⟨(R u65 Z440 65),Z3993,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1542 96),Z2340,Z3158⟩,⟨⟨Z707,Z4114,Z707,Z707⟩,Z1799,Z2429,Z3454⟩,⟨(R u20 Z897 20),(R u37 Z1959 37),(R u20 Z2666 20),Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3904,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,(R (R Z2191 u44 44) u59 59),(R u57 Z2917 57)⟩,⟨⟨(R u12 Z474 12),Z4010,(R u12 Z474 12),(R u12 Z474 12)⟩,(R Z1605 u91 91),Z2365,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z750 u11 11),Z4132,(R Z750 u11 11),(R Z750 u11 11)⟩,(R Z1843 u44 44),Z2465,Z3522⟩,⟨(R u20 Z992 20),(R u101 Z1999 101),Z2764,Z3758⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3948,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2222,(R u121 Z2943 121)⟩,⟨⟨(R u12 Z576 12),(R Z4048 u90 90),(R u12 Z576 12),(R u12 Z576 12)⟩,(R u101 (R u65 Z1704 65) 101),Z2385,Z3267⟩,⟨⟨(R u12 Z778 12),Z4150,(R u12 Z778 12),(R u12 Z778 12)⟩,(R u37 Z1879 37),Z2562,Z3579⟩,⟨(R u85 Z1065 85),Z2045,(R Z2801 u114 114),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),(R u57 Z2076 57),Z2849⟩,⟨⟨Z379,(R Z3973 u114 114),Z379,Z379⟩,Z1510,(R u101 Z2311 101),(R u57 Z3111 57)⟩,⟨⟨(R Z666 u69 69),Z4101,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1770,Z2414,Z3395⟩,⟨Z830,Z1931,Z2645,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u20 Z1189 20),(R Z2143 u44 44),Z2884⟩,⟨⟨(R u65 Z449 65),Z3997,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u27 Z1566 27),Z2344,Z3178⟩,⟨⟨Z718,Z4118,Z718,Z718⟩,Z1811,Z2435,Z3465⟩,⟨(R (R (R Z933 u84 84) u90 90) u114 114),(R u37 Z1970 37),(R u124 Z2690 124),Z3719⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3908,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2196 u11 11) u59 59),(R u57 Z2925 57)⟩,⟨⟨Z479,Z4016,Z479,Z479⟩,(R u96 (R u92 Z1643 92) 96),Z2369,(R Z3232 u59 59)⟩,⟨⟨Z759,Z4136,Z759,Z759⟩,Z1849,Z2483,Z3550⟩,⟨(R u20 Z1001 20),Z2016,Z2768,Z3762⟩⟩,⟨⟨⟨Z288,Z3952,Z288,Z288⟩,Z1447,Z2254,(R u57 Z2953 57)⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),Z4081,(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44)⟩,Z1726,Z2389,Z3317⟩,⟨⟨(R u12 Z784 12),Z4155,(R u12 Z784 12),(R u12 Z784 12)⟩,(R u101 Z1890 101),Z2567,Z3610⟩,⟨(R u85 Z1073 85),Z2049,Z2811,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1144 21),(R u121 Z2096 121),Z2856⟩,⟨⟨Z403,Z3977,Z403,Z403⟩,Z1520,(R u101 Z2322 101),(R u57 Z3124 57)⟩,⟨⟨Z671,Z4105,Z671,Z671⟩,Z1775,Z2418,Z3432⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1935 101),Z2650,Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1216 96),Z2161,Z2892⟩,⟨⟨(R u12 Z460 12),(R Z4001 u114 114),(R u12 Z460 12),(R u12 Z460 12)⟩,(R Z1577 u32 32),Z2349,Z3182⟩,⟨⟨Z722,Z4123,Z722,Z722⟩,Z1818,Z2449,Z3509⟩,⟨(R u27 (R u20 Z944 20) 27),(R u101 Z1985 101),(R u37 (R u21 Z2716 21) 37),Z3735⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3914,(R u20 Z157 20),(R u20 Z157 20)⟩,(R (R Z1282 u90 90) u91 91),Z2205,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4039 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,Z1659,Z2373,(R Z3237 u59 59)⟩,⟨⟨Z768,(R Z4141 u114 114),Z768,Z768⟩,Z1856,(R Z2487 u128 128),Z3568⟩,⟨(R (R u20 Z1014 20) u28 28),Z2023,Z2776,Z3773⟩⟩,⟨⟨⟨Z300,Z3956,Z300,Z300⟩,Z1470,(R u124 Z2261 124),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z621,Z4085,Z621,Z621⟩,Z1732,Z2394,Z3322⟩,⟨⟨Z792,Z4161,Z792,Z792⟩,(R u101 Z1895 101),(R Z2618 u59 59),Z3639⟩,⟨(R u21 Z1078 21),Z2053,Z2815,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1159 85),(R u121 Z2109 121),Z2863⟩,⟨⟨(R u1 Z411 1),(R Z3984 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 Z1530 96),Z2332,(R u121 Z3143 121)⟩,⟨⟨Z701,Z4109,Z701,Z701⟩,Z1788,Z2425,Z3437⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1939 101),(R u20 Z2657 20),Z3707⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3896,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1223 96),(R Z2168 u122 122),(R Z2910 u128 128)⟩,⟨⟨(R u12 Z470 12),Z4006,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u96 Z1588 96),Z2358,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z740,Z4127,Z740,Z740⟩,(R Z1839 u44 44),(R Z2457 u44 44),Z3515⟩,⟨(R u27 Z956 27),(R u101 Z1995 101),(R u101 (R u85 Z2742 85) 101),Z3745⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3941,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,(R Z1311 u28 28),Z2218,(R u121 Z2938 121)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4043 u90 90),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,(R u37 (R u1 Z1678 1) 37),Z2379,(R Z3260 u128 128)⟩,⟨⟨Z774,(R Z4146 u114 114),Z774,Z774⟩,Z1868,(R Z2537 u114 114),Z3574⟩,⟨(R u85 Z1060 85),Z2030,Z2794,Z3778⟩⟩,⟨⟨⟨Z331,Z3962,Z331,Z331⟩,(R u85 Z1482 85),Z2276,(R u121 Z3037 121)⟩,⟨⟨(R Z642 u5 5),Z4089,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1749,Z2402,Z3328⟩,⟨(R u96 Z806 96),(R u101 (R Z1904 u69 69) 101),Z2626,Z3649⟩,⟨(R u21 Z1085 21),Z2057,Z2830,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,(R u57 Z2067 57),Z2840⟩,⟨⟨Z346,Z3970,Z346,Z346⟩,Z1500,Z2299,(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨Z651,Z4096,Z651,Z651⟩,(R Z1762 u114 114),Z2411,Z3339⟩,⟨Z818,(R u37 Z1910 37),Z2642,Z3656⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1171 85),(R Z2140 u44 44),Z2880⟩,⟨⟨(R u65 Z441 65),Z3994,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1546,Z2341,Z3167⟩,⟨⟨Z714,Z4115,Z714,Z714⟩,Z1800,Z2430,Z3456⟩,⟨(R u20 Z898 20),(R u37 Z1960 37),(R u124 Z2678 124),Z3715⟩⟩,⟨⟨⟨Z141,Z3905,Z141,Z141⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u57 Z2918 57)⟩,⟨⟨(R u12 Z475 12),Z4013,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u96 (R u92 Z1633 92) 96),Z2366,Z3211⟩,⟨⟨Z751,(R Z4133 u114 114),Z751,Z751⟩,(R Z1844 u44 44),Z2466,Z3524⟩,⟨(R u20 Z993 20),(R u101 Z2000 101),Z2765,Z3759⟩⟩,⟨⟨⟨Z247,Z3949,Z247,Z247⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2250,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u28 28),(R Z4049 u90 90),(R (R u12 (R Z586 u11 11) 12) u28 28),(R (R u12 (R Z586 u11 11) 12) u28 28)⟩,Z1712,Z2386,Z3272⟩,⟨⟨Z779,Z4152,Z779,Z779⟩,(R u37 Z1885 37),Z2563,Z3593⟩,⟨(R u85 Z1066 85),Z2046,(R Z2802 u114 114),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),(R u57 Z2080 57),Z2850⟩,⟨⟨Z400,Z3974,Z400,Z400⟩,Z1517,(R u101 Z2316 101),(R u57 Z3112 57)⟩,⟨⟨(R Z668 u69 69),Z4102,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1771,Z2415,Z3401⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),Z2646,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z1195 20),Z2148,Z2885⟩,⟨⟨(R u65 Z450 65),Z3998,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1570 27),Z2345,Z3179⟩,⟨⟨Z719,Z4119,Z719,Z719⟩,Z1813,Z2437,Z3467⟩,⟨Z936,(R u37 Z1971 37),(R (R Z2696 u84 84) u114 114),Z3721⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3909,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u57 (R u27 Z1251 27) 57),Z2198,(R u57 Z2926 57)⟩,⟨⟨Z484,(R Z4036 u90 90),Z484,Z484⟩,(R u96 (R u92 Z1644 92) 96),Z2370,(R Z3233 u59 59)⟩,⟨⟨Z762,Z4137,Z762,Z762⟩,Z1850,(R Z2484 u128 128),Z3563⟩,⟨(R (R u20 Z1010 20) u28 28),Z2017,Z2769,Z3763⟩⟩,⟨⟨⟨Z293,(R Z3953 u114 114),Z293,Z293⟩,(R u21 Z1449 21),(R u124 Z2255 124),(R u57 Z2954 57)⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z4082,(R (R (R u12 Z591 12) u28 28) u44 44),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,Z1727,Z2390,Z3318⟩,⟨⟨Z786,Z4158,Z786,Z786⟩,(R u101 Z1891 101),Z2594,Z3620⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2050,Z2812,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1145 21),(R u121 Z2100 121),Z2858⟩,⟨⟨Z404,Z3979,Z404,Z404⟩,(R Z1521 u32 32),Z2325,(R u121 Z3132 121)⟩,⟨⟨Z676,(R Z4106 u114 114),Z676,Z676⟩,Z1782,Z2420,Z3433⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),(R u20 Z2651 20),Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1217 96),(R Z2164 u122 122),(R Z2906 u128 128)⟩,⟨⟨(R u12 Z462 12),(R Z4002 u114 114),(R u12 Z462 12),(R u12 Z462 12)⟩,(R u96 Z1582 96),Z2351,Z3183⟩,⟨⟨Z723,Z4124,Z723,Z723⟩,Z1819,Z2450,Z3510⟩,⟨(R u27 (R u20 Z945 20) 27),(R u101 Z1986 101),(R u37 (R u21 Z2719 21) 37),Z3737⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3916,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,Z1305,Z2211,(R u121 Z2935 121)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4040 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R u37 (R u1 Z1666 1) 37),Z2374,Z3251⟩,⟨⟨Z771,(R Z4142 u114 114),Z771,Z771⟩,Z1865,Z2488,Z3569⟩,⟨(R (R u20 Z1015 20) u28 28),Z2025,Z2777,Z3774⟩⟩,⟨⟨⟨Z308,Z3957,Z308,Z308⟩,(R u85 Z1475 85),(R u124 Z2263 124),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z622,Z4086,Z622,Z622⟩,Z1734,Z2395,Z3323⟩,⟨⟨(R u12 Z795 12),Z4163,(R u12 Z795 12),(R u12 Z795 12)⟩,(R u101 Z1896 101),(R Z2619 u59 59),Z3641⟩,⟨(R u21 Z1080 21),Z2054,Z2823,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1166 85),Z2117,Z2868⟩,⟨⟨(R Z429 u11 11),Z3990,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1536,Z2333,(R u121 Z3144 121)⟩,⟨⟨Z702,Z4110,Z702,Z702⟩,Z1791,Z2426,Z3439⟩,⟨Z883,(R u101 Z1941 101),Z2659,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3897,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,(R Z2169 u122 122),(R Z2911 u128 128)⟩,⟨⟨(R u12 Z471 12),Z4007,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u96 Z1589 96),Z2359,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z746 u11 11),Z4128,(R Z746 u11 11),(R Z746 u11 11)⟩,(R Z1840 u44 44),(R Z2458 u44 44),Z3517⟩,⟨Z981,(R u101 Z1996 101),(R u101 (R u85 Z2745 85) 101),Z3746⟩⟩,⟨⟨⟨Z174,Z3942,Z174,Z174⟩,(R Z1312 u28 28),Z2219,(R u121 Z2939 121)⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z4044 u90 90),(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,(R u101 (R u65 Z1692 65) 101),Z2380,(R Z3261 u128 128)⟩,⟨⟨Z775,(R Z4147 u114 114),Z775,Z775⟩,Z1869,Z2551,Z3575⟩,⟨(R u85 Z1061 85),Z2031,Z2795,Z3780⟩⟩,⟨⟨⟨Z334,(R Z3964 u90 90),Z334,Z334⟩,(R u85 Z1487 85),(R u37 Z2278 37),(R u121 Z3039 121)⟩,⟨⟨(R Z643 u5 5),Z4090,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1751,Z2404,Z3331⟩,⟨Z807,Z1905,Z2630,Z3651⟩,⟨(R u85 Z1104 85),Z2058,Z2832,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,(R u57 Z2070 57),Z2841⟩,⟨⟨(R Z352 u69 69),Z3971,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1506,(R u101 Z2304 101),Z3105⟩,⟨⟨Z657,Z4099,Z657,Z657⟩,(R Z1763 u114 114),Z2412,Z3341⟩,⟨(R u96 Z819 96),(R u37 Z1911 37),Z2643,Z3658⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1180,(R Z2141 u44 44),Z2881⟩,⟨⟨(R u65 Z443 65),Z3995,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1553,Z2342,Z3172⟩,⟨⟨Z716,(R Z4116 u114 114),Z716,Z716⟩,Z1801,Z2432,Z3462⟩,⟨(R u20 Z899 20),(R u37 Z1961 37),Z2679,Z3716⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z3906,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,(R u57 Z1242 57),(R (R (R Z2194 u11 11) u44 44) u59 59),(R u57 Z2923 57)⟩,⟨⟨Z476,Z4014,Z476,Z476⟩,(R u96 (R u92 Z1637 92) 96),Z2367,Z3227⟩,⟨⟨Z753,Z4134,Z753,Z753⟩,Z1847,Z2479,Z3525⟩,⟨(R u20 Z995 20),Z2009,Z2766,Z3760⟩⟩,⟨⟨⟨Z284,Z3950,Z284,Z284⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2251,(R u57 Z2951 57)⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),Z4079,(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44)⟩,Z1723,Z2387,Z3278⟩,⟨⟨Z781,Z4153,Z781,Z781⟩,(R u37 (R Z1888 u5 5) 37),Z2565,Z3598⟩,⟨(R u85 Z1068 85),Z2047,(R Z2804 u114 114),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1140 21),(R u57 Z2083 57),Z2852⟩,⟨⟨Z401,Z3975,Z401,Z401⟩,Z1518,(R u101 Z2317 101),(R u57 Z3117 57)⟩,⟨⟨(R Z669 u69 69),Z4103,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1773,Z2416,Z3408⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),Z2647,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u20 Z1201 20),Z2154,Z2886⟩,⟨⟨Z455,Z3999,Z455,Z455⟩,(R u27 Z1571 27),Z2346,Z3180⟩,⟨⟨Z720,Z4120,Z720,Z720⟩,Z1814,Z2439,Z3470⟩,⟨(R u27 (R u20 Z941 20) 27),(R u37 Z1974 37),Z2700,Z3722⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z3910 u114 114),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,(R u57 Z1254 57),Z2201,(R u57 Z2927 57)⟩,⟨⟨Z492,(R Z4037 u90 90),Z492,Z492⟩,(R u96 (R u92 Z1649 92) 96),Z2371,(R Z3234 u59 59)⟩,⟨⟨Z763,Z4139,Z763,Z763⟩,Z1853,(R Z2485 u128 128),Z3564⟩,⟨(R (R u20 Z1011 20) u28 28),Z2019,Z2770,Z3764⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3954,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1452 21),(R u124 Z2257 124),(R u57 Z2955 57)⟩,⟨⟨Z618,Z4083,Z618,Z618⟩,Z1728,Z2391,Z3319⟩,⟨⟨(R u12 Z788 12),Z4159,(R u12 Z788 12),(R u12 Z788 12)⟩,(R u101 Z1892 101),(R Z2615 u59 59),Z3632⟩,⟨Z1076,Z2051,Z2813,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1156 85),(R u121 Z2102 121),Z2859⟩,⟨⟨Z405,Z3980,Z405,Z405⟩,(R Z1524 u32 32),Z2329,(R u121 Z3137 121)⟩,⟨⟨Z677,Z4107,Z677,Z677⟩,Z1785,Z2421,Z3434⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),Z2653,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3888,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1218,(R Z2166 u122 122),(R Z2907 u128 128)⟩,⟨⟨(R u12 Z463 12),Z4003,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u96 Z1583 96),Z2354,Z3184⟩,⟨⟨Z724,(R Z4125 u114 114),Z724,Z724⟩,Z1822,Z2451,Z3512⟩,⟨(R u20 Z946 20),(R u101 Z1987 101),(R u37 (R u21 Z2720 21) 37),Z3739⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3917,(R u12 Z159 12),(R u12 Z159 12)⟩,(R Z1309 u28 28),Z2214,(R u121 Z2936 121)⟩,⟨⟨Z551,(R Z4041 u90 90),Z551,Z551⟩,(R u37 (R u1 Z1672 1) 37),Z2375,(R Z3258 u128 128)⟩,⟨⟨Z772,(R Z4143 u114 114),Z772,Z772⟩,Z1866,(R u57 Z2490 57),Z3570⟩,⟨(R u21 Z1050 21),Z2028,Z2778,Z3775⟩⟩,⟨⟨⟨Z309,Z3959,Z309,Z309⟩,(R u85 Z1478 85),(R u124 Z2266 124),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R Z639 u5 5),(R Z4087 u114 114),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1735,Z2399,Z3325⟩,⟨⟨(R Z801 u32 32),Z4164,(R Z801 u32 32),(R Z801 u32 32)⟩,(R u101 Z1898 101),(R Z2620 u59 59),Z3644⟩,⟨(R u21 Z1081 21),Z2055,Z2824,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1167 85),Z2135,Z2869⟩,⟨⟨(R u65 Z434 65),Z3991,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1540 96),Z2335,(R u121 Z3150 121)⟩,⟨⟨Z703,Z4112,Z703,Z703⟩,Z1796,Z2427,Z3445⟩,⟨(R u20 Z894 20),Z1957,(R u20 Z2660 20),Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3899,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1228 96),Z2170,(R u57 Z2915 57)⟩,⟨⟨(R u12 Z472 12),Z4008,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1595,Z2361,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z747 u11 11),Z4129,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1841,(R Z2460 u44 44),Z3519⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1997 101),(R u101 (R u85 Z2746 85) 101),Z3752⟩⟩,⟨⟨⟨Z180,(R Z3944 u90 90),Z180,Z180⟩,(R Z1314 u28 28),Z2220,(R u121 Z2940 121)⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4045 u90 90),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,(R u101 (R u65 Z1698 65) 101),Z2382,(R Z3262 u128 128)⟩,⟨⟨Z776,Z4148,Z776,Z776⟩,Z1870,Z2557,Z3577⟩,⟨(R u85 Z1062 85),Z2042,Z2799,Z3782⟩⟩,⟨⟨⟨Z335,Z3967,Z335,Z335⟩,(R u85 Z1490 85),(R u37 Z2281 37),(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z645,Z4092,Z645,Z645⟩,Z1753,Z2406,Z3333⟩,⟨(R u96 Z811 96),(R u37 Z1906 37),Z2636,Z3652⟩,⟨(R u85 Z1106 85),Z2059,Z2837,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1130 21),(R u57 Z2074 57),Z2842⟩,⟨⟨Z360,Z3972,Z360,Z360⟩,Z1507,(R u101 Z2310 101),(R u57 Z3106 57)⟩,⟨⟨(R Z665 u69 69),Z4100,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1765,Z2413,Z3384⟩,⟨(R u96 Z823 96),(R u37 Z1913 37),Z2644,Z3660⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,Z2142,Z2882⟩,⟨⟨(R u65 Z446 65),Z3996,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u27 Z1565 27),Z2343,Z3173⟩,⟨⟨Z717,Z4117,Z717,Z717⟩,Z1808,Z2434,Z3463⟩,⟨Z903,(R u37 Z1969 37),(R u124 Z2681 124),Z3718⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3907,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u57 Z1245 57),(R (R (R Z2195 u11 11) u44 44) u59 59),(R u57 Z2924 57)⟩,⟨⟨Z478,Z4015,Z478,Z478⟩,(R u96 (R u92 Z1638 92) 96),Z2368,Z3231⟩,⟨⟨Z756,Z4135,Z756,Z756⟩,Z1848,(R Z2482 u128 128),Z3545⟩,⟨(R u20 Z999 20),Z2011,Z2767,Z3761⟩⟩,⟨⟨⟨Z287,Z3951,Z287,Z287⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u124 Z2252 124),(R u57 Z2952 57)⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z4080,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,Z1724,Z2388,(R (R Z3286 u32 32) u60 60)⟩,⟨⟨(R u12 Z782 12),Z4154,(R u12 Z782 12),(R u12 Z782 12)⟩,(R u101 Z1889 101),Z2566,Z3602⟩,⟨(R u85 Z1069 85),Z2048,Z2806,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1142 21),(R u121 Z2093 121),Z2855⟩,⟨⟨Z402,Z3976,Z402,Z402⟩,Z1519,(R u101 Z2320 101),(R u57 Z3118 57)⟩,⟨⟨(R Z670 u69 69),Z4104,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1774,Z2417,Z3417⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),Z2648,Z3666⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3884,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1206 u32 32),Z2158,Z2889⟩,⟨⟨Z459,Z4000,Z459,Z459⟩,(R u27 Z1572 27),Z2348,Z3181⟩,⟨⟨Z721,Z4122,Z721,Z721⟩,Z1817,Z2444,Z3508⟩,⟨(R u20 Z943 20),Z1983,(R u37 (R u21 Z2710 21) 37),Z3724⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3911,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u121 Z1280 121),Z2203,(R u57 Z2928 57)⟩,⟨⟨Z503,(R Z4038 u90 90),Z503,Z503⟩,(R (R u96 Z1656 96) u128 128),Z2372,(R Z3236 u59 59)⟩,⟨⟨Z764,Z4140,Z764,Z764⟩,Z1854,(R Z2486 u128 128),Z3566⟩,⟨(R (R u20 Z1013 20) u28 28),Z2022,Z2771,Z3769⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3955,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1467 21),Z2260,(R u57 Z2956 57)⟩,⟨⟨Z619,Z4084,Z619,Z619⟩,Z1729,Z2392,Z3321⟩,⟨⟨(R u12 Z790 12),Z4160,(R u12 Z790 12),(R u12 Z790 12)⟩,(R u101 Z1894 101),(R Z2616 u59 59),Z3635⟩,⟨(R u21 Z1077 21),Z2052,Z2814,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1157 85),(R u121 Z2106 121),Z2861⟩,⟨⟨Z406,(R Z3983 u90 90),Z406,Z406⟩,(R u96 Z1529 96),Z2330,(R u121 Z3138 121)⟩,⟨⟨Z694,Z4108,Z694,Z694⟩,Z1787,Z2424,Z3436⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1938 101),(R u20 Z2654 20),Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3892,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1222 96),(R Z2167 u122 122),(R Z2909 u128 128)⟩,⟨⟨Z469,Z4004,Z469,Z469⟩,(R u96 Z1587 96),Z2356,Z3204⟩,⟨⟨Z734,Z4126,Z734,Z734⟩,Z1825,(R Z2456 u44 44),Z3514⟩,⟨(R u27 Z954 27),(R u101 Z1988 101),(R u101 (R u85 Z2736 85) 101),Z3742⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3940,(R u20 Z160 20),(R u20 Z160 20)⟩,(R Z1310 u28 28),Z2217,(R u121 Z2937 121)⟩,⟨⟨Z556,(R (R Z4042 u90 90) u114 114),Z556,Z556⟩,(R u37 (R u1 Z1677 1) 37),Z2376,(R Z3259 u128 128)⟩,⟨⟨Z773,(R Z4144 u114 114),Z773,Z773⟩,Z1867,Z2511,Z3572⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2029,Z2793,Z3776⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3960,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1481 85),(R Z2271 u76 76),(R u121 Z3036 121)⟩,⟨⟨(R Z640 u5 5),(R Z4088 u114 114),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1737,Z2401,Z3327⟩,⟨⟨Z805,Z4167,Z805,Z805⟩,(R u101 Z1901 101),Z2623,Z3645⟩,⟨(R u21 Z1083 21),Z2056,Z2829,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1168 85),(R Z2138 u44 44),Z2874⟩,⟨⟨(R u65 Z437 65),Z3992,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1541 96),Z2339,Z3155⟩,⟨⟨Z705,Z4113,Z705,Z705⟩,Z1797,Z2428,Z3447⟩,⟨(R u20 Z896 20),Z1958,(R u20 Z2663 20),Z3712⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3901 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1231 u84 84),Z2181,(R u57 Z2916 57)⟩,⟨⟨(R u12 Z473 12),Z4009,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1599,Z2362,(R Z3209 u122 122)⟩,⟨⟨(R Z749 u11 11),Z4131,(R Z749 u11 11),(R Z749 u11 11)⟩,(R Z1842 u44 44),(R Z2461 u44 44),Z3521⟩,⟨(R u20 Z990 20),(R u101 Z1998 101),Z2753,Z3756⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3947,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2221,(R u121 Z2942 121)⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R Z4046 u90 90),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,(R u101 (R u65 Z1703 65) 101),Z2383,Z3266⟩,⟨⟨Z777,Z4149,Z777,Z777⟩,(R u37 Z1876 37),Z2560,Z3578⟩,⟨(R u85 Z1064 85),Z2043,(R Z2800 u114 114),Z3783⟩⟩,⟨⟨⟨Z343,Z3968,Z343,Z343⟩,(R u85 Z1493 85),(R u37 Z2287 37),(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨Z647,Z4093,Z647,Z647⟩,Z1756,Z2408,Z3335⟩,⟨(R u96 Z813 96),(R u37 Z1907 37),Z2639,Z3653⟩,⟨(R u85 Z1111 85),Z2060,Z2838,Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
