import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s1562868 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107724912) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707719) (lf 6375989319) (lf 3547567)) (node (lf 87420906365063) (lf 1450033) (lf 12765696389844703002650) (lf 3539273)) (node (lf 118208171532435) (lf 31339772813337) (lf 15637995687) (lf 3441023)) (node (lf 8191210140627843104910) (lf 140200551833775) (lf 1007699) (lf 426019))) (node (node (node (lf 11074084997) (lf 139654083887216) (lf 11074084997) (lf 11074084997)) (lf 89464347826477860678582280) (lf 6510223437) (lf 3522845)) (node (lf 10134659219) (lf 132504104607919) (lf 69825364451415) (lf 3490135)) (node (lf 10330320810210796666888) (lf 1548349) (lf 16175145129) (lf 15771762704)) (node (lf 53328528777233) (lf 106115691421873) (lf 1007675) (lf 17046683683))) (node (node (lf 11208417415) (lf 1433763) (lf 679955) (lf 3178801)) (node (lf 83417800140907063963435012) (lf 3959857203) (lf 140202699612319) (lf 3506533)) (node (lf 10404224882845128286226) (lf 106115557187741) (lf 69826572574799) (lf 15771828248)) (node (lf 88521223381137) (lf 5839052807) (lf 141304358887615) (lf 1597492))) (node (node (lf 92919001325703) (lf 3288719399) (lf 122610110881991) (lf 3326265)) (node (lf 30238650327047) (lf 1499191) (lf 9445746397716005191888) (lf 3506547)) (node (lf 8117414157133615890572) (lf 69823216672799) (lf 13577312605488242360368) (lf 139648446742556)) (node (lf 1368227) (lf 1794253) (lf 141303419248833) (lf 12885450816)))) (node (node (node (node (lf 1597573) (lf 14362173526) (lf 1597573) (lf 1597573)) (lf 12282290311) (lf 14027448519) (lf 3326221)) (node (lf 1187857) (lf 35737416605737) (lf 123709890977949) (lf 3342667)) (node (lf 118209782210711) (lf 35737953542185) (lf 130857454583974) (lf 85771570872336)) (node (lf 35736342749213) (lf 9371810785588483047582) (lf 679987) (lf 12885426211))) (node (node (lf 1543577607) (lf 128104984289447) (lf 6510223377) (lf 3375401)) (node (lf 1220629) (lf 132503030833321) (lf 69825364418591) (lf 3318163)) (node (lf 10330428900450345582600) (lf 4094124085) (lf 1007723) (lf 86871619387416)) (node (lf 53330676293657) (lf 1153027620231151792) (lf 25502367804) (lf 105564391079976))) (node (node (lf 1122313) (lf 1417261) (lf 22817685524) (lf 3391797)) (node (lf 1237015) (lf 92484965266054652776169490) (lf 9371954918371161129118) (lf 3285391)) (node (lf 981886983818403986) (lf 1564735) (lf 16175194319) (lf 10469269532)) (node (lf 123705863938193) (lf 5436399625) (lf 140754602934462) (lf 1925172))) (node (node (lf 92919001391241) (lf 7449468967) (lf 122060287959238) (lf 3350935)) (node (lf 84023517438318590189256710) (lf 93696104730989123407855638) (lf 9445746396616225063072) (lf 3187075)) (node (lf 52231030431767) (lf 106115691405471) (lf 141303419363505) (lf 10603626526)) (node (lf 3557105701) (lf 1925327) (lf 3195139) (lf 12885778496)))) (node (node (node (node (lf 1335443) (lf 15033262176) (lf 1335443) (lf 1335443)) (lf 31339370061861) (lf 14966972615) (lf 3375385)) (node (lf 6493974569610265067656) (lf 62126769446953) (lf 53332690034775) (lf 3424597)) (node (lf 7896026205551489900690) (lf 11511056563710617518104) (lf 1908841) (lf 92368640737296)) (node (lf 53328528793625) (lf 35738356260897) (lf 7986667575) (lf 14362001443))) (node (node (lf 4764917767) (lf 1044928033423917192) (lf 123709085573265) (lf 3506473)) (node (lf 15944596496389) (lf 106114751733905) (lf 123710025195679) (lf 3473761)) (node (lf 720660063086346376) (lf 4362575925) (lf 925805) (lf 10200973336)) (node (lf 106113677910173) (lf 1153027620096835744) (lf 69826438225983) (lf 123156577386536))) (node (node (lf 22541666164741) (lf 11879686309) (lf 2785300) (lf 3522869)) (node (lf 17044108140551) (lf 33538930286613) (lf 1585320401457250336) (lf 3408241)) (node (lf 10478020867438799962132) (lf 35738356211759) (lf 9372026984762365821102) (lf 100066027552796)) (node (lf 123708011454617) (lf 180325276237832) (lf 17249067233) (lf 12214362166))) (node (node (lf 9887652997286160605188) (lf 11879702695) (lf 122060220711062) (lf 3506497)) (node (lf 118207768879251) (lf 105015642742935) (lf 7315726373) (lf 3416479)) (node (lf 122608365609119) (lf 140200686117047) (lf 9445818464107209818288) (lf 13087522846)) (node (lf 95119098552453) (lf 1679437) (lf 3260675) (lf 14362001475)))) (node (node (node (node (lf 1409359877) (lf 16107044971) (lf 1409359877) (lf 1409359877)) (lf 89462576903014139050622984) (lf 16040714383) (lf 3490073)) (node (lf 7674638256168252850312) (lf 91882494649641645491191824) (lf 69825498701911) (lf 3359063)) (node (lf 1253401) (lf 12819341499) (lf 7584161833) (lf 9664225296)) (node (lf 18143888220177) (lf 11806208975238779568160) (lf 17248887001) (lf 1925155))) (node (node (lf 11208302727) (lf 10994736881380318609442) (lf 132506252353681) (lf 3244331)) (node (lf 1677893637) (lf 7084346957107568115856) (lf 140202833862863) (lf 3375461)) (node (lf 972865490711134344) (lf 4094074925) (lf 893005) (lf 13087473688)) (node (lf 123705863954585) (lf 811075) (lf 14093884496544365527102) (lf 139649252048936))) (node (node (lf 2751602697) (lf 12684992677) (lf 12617996332616565440534) (lf 3506487)) (node (lf 47830433718279) (lf 11363464596172608782356) (lf 123710025179345) (lf 3506545)) (node (lf 121508719730837) (lf 69823350956079) (lf 13577312605488510992464) (lf 117658213859356)) (node (lf 319523) (lf 180326886932488) (lf 141304358772929) (lf 12214689846))) (node (node (lf 95118293082253) (lf 11745419407) (lf 15101272217) (lf 3408201)) (node (lf 100615582834823) (lf 12282282134) (lf 195720318304292) (lf 3539325)) (node (lf 122606218043535) (lf 105015911309471) (lf 974947) (lf 131951999451166)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 3416479) (lf 876611))))) (node (node (node (node (node (lf 1106053) (lf 17046683715) (lf 1106053) (lf 1106053)) (lf 12282306727) (lf 7449731143) (lf 3358983)) (node (lf 96217938927759) (lf 35737416622121) (lf 14967087323) (lf 3195211)) (node (lf 118209782145171) (lf 35737953558569) (lf 16040648871) (lf 3506559)) (node (lf 8191210140627843072142) (lf 140200551833759) (lf 1007667) (lf 1335348))) (node (node (lf 10000375941) (lf 89464347826477860678565896) (lf 7583965261) (lf 3522847)) (node (lf 10403094675) (lf 132503030849681) (lf 52232909938719) (lf 3539287)) (node (lf 10330428900450345598996) (lf 35738222026805) (lf 893035) (lf 131951059927056)) (node (lf 53330676293661) (lf 141300197744817) (lf 8523833435) (lf 17046986878))) (node (node (lf 13355901063) (lf 1532079) (lf 6107619411) (lf 3244337)) (node (lf 86321931657363) (lf 3557187603) (lf 140202699579599) (lf 3539301)) (node (lf 87421711769747) (lf 106115557073053) (lf 69826572574767) (lf 131951596797976)) (node (lf 106113677893785) (lf 14430101703) (lf 140203773386943) (lf 14362001460))) (node (node (lf 84122371432581) (lf 4228259887) (lf 122610110881943) (lf 3359035)) (node (lf 47832447049751) (lf 34638441930775) (lf 9445746397716005191840) (lf 3539315)) (node (lf 1302559) (lf 69823216607263) (lf 13577312604388730732592) (lf 10603487262)) (node (lf 1351717) (lf 1925325) (lf 1157564758318907584) (lf 13087801408)))) (node (node (node (node (lf 1204359) (lf 15772336214) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 14966989007) (lf 3178773)) (node (lf 97316511015049) (lf 62125695672361) (lf 123709890863261) (lf 3457357)) (node (lf 118209782145159) (lf 35737953542169) (lf 15570878630) (lf 86871082516496)) (node (lf 53328528793629) (lf 9371806279240076607646) (lf 13651140118577370775602) (lf 12886237248))) (node (node (lf 2617319431) (lf 792726454291169416) (lf 7583965201) (lf 3408169)) (node (lf 15944596496403) (lf 106114751766673) (lf 105785658228184424664121374) (lf 3375457)) (node (lf 119307817394327) (lf 4094124061) (lf 1941739) (lf 10200834072)) (node (lf 53330676293649) (lf 1153027620231151776) (lf 208915397443644) (lf 11274838056))) (node (node (lf 22541666164743) (lf 4094042157) (lf 22817685524) (lf 3424565)) (node (lf 17044108140563) (lf 33538661834789) (lf 1843297) (lf 3309935)) (node (lf 981886983952621714) (lf 35738356244535) (lf 16175194287) (lf 10940022812)) (node (lf 123708011454621) (lf 7047012361) (lf 1153061708313116862) (lf 16107044916))) (node (node (lf 756683911430455428) (lf 4228243471) (lf 999917878962077846) (lf 3375425)) (node (lf 84023517546408279781031942) (lf 93696104703966975552176150) (lf 7315726435) (lf 3219847)) (node (lf 86441664369572614550765582) (lf 140200686117051) (lf 9445818464107210014928) (lf 100066161770526)) (node (lf 2751766533) (lf 1794243) (lf 3219847) (lf 15772155968)))) (node (node (node (node (lf 1597587) (lf 15772418144) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 16040714439) (lf 3408153)) (node (lf 7674566190327676371080) (lf 62125695639569) (lf 69825498701915) (lf 3473749)) (node (lf 7896026202252887867526) (lf 1531963) (lf 925801) (lf 9664102416)) (node (lf 35736342749201) (lf 35738356228129) (lf 2105577) (lf 14362632278))) (node (node (lf 4765048839) (lf 1044931881915957384) (lf 132506252353741) (lf 3522857)) (node (lf 29139004497941) (lf 132504104607913) (lf 123710025162959) (lf 3490145)) (node (lf 7969714099905612644488) (lf 35738221912093) (lf 7584194637) (lf 100065759117336)) (node (lf 123705863954589) (lf 1597507) (lf 14093884496544902529118) (lf 11275165736))) (node (node (lf 1677795333) (lf 12685025453) (lf 1761367) (lf 3359031)) (node (lf 30238650343447) (lf 31339638464533) (lf 1585320401457250336) (lf 3441009)) (node (lf 10478020867438799912972) (lf 35738356211743) (lf 1974385) (lf 105563585773596)) (node (lf 123708011454609) (lf 1477237857751449608) (lf 17249067201) (lf 13087719478))) (node (node (lf 9887797121270329483268) (lf 12819243183) (lf 15101272279) (lf 3522881)) (node (lf 87421443301511) (lf 104465886920854) (lf 195720318353506) (lf 3441021)) (node (lf 105014032031895) (lf 106115691307167) (lf 9445818464106941382832) (lf 117658348077086)) (node (lf 94569074278532) (lf 1495254455284244492) (lf 3293443) (lf 14362894422)))) (node (node (node (node (lf 2483200005) (lf 16108052592) (lf 2483200005) (lf 2483200005)) (lf 89464347826477860678582308) (lf 1712209) (lf 3522841)) (node (lf 7674638256168252833928) (lf 106114751783081) (lf 53332690001951) (lf 3408215)) (node (lf 18143619768341) (lf 12685107355) (lf 1974505) (lf 13087408144)) (node (lf 35736342732825) (lf 11806208975238779502624) (lf 17181769944) (lf 1335403))) (node (node (lf 13355786375) (lf 1433773) (lf 1080978823360118928) (lf 3260715)) (node (lf 3556974613) (lf 8855301943827497320616) (lf 140202833862815) (lf 3391845)) (node (lf 972865490711117960) (lf 4094074909) (lf 892973) (lf 117657945423896)) (node (lf 106113677910161) (lf 1630403) (lf 14093884494345342271550) (lf 12214255668))) (node (node (lf 2751668233) (lf 11611185293) (lf 12618104422856248672278) (lf 3522871)) (node (lf 47832447000599) (lf 11363446580124630417428) (lf 141302345490593) (lf 3539313)) (node (lf 6936696433977169445004) (lf 69823350956063) (lf 13577312605488510992432) (lf 123155772080156)) (node (lf 417827) (lf 12175328519692063703106) (lf 17248952545) (lf 15772074038))) (node (node (lf 112710479126669) (lf 16040452263) (lf 123159866687640) (lf 3424585)) (node (lf 118207768879239) (lf 104465886920854) (lf 195720318353444) (lf 3359103)) (node (lf 7010483411371519295630) (lf 140200551866551) (lf 974931) (lf 139648580960286)) (node (lf 30239724199943) (lf 5436465223) (lf 3449251) (lf 1597547))))) (node (node (node (node (node (lf 1204357) (lf 17047249022) (lf 1204357) (lf 1204357)) (lf 11342766215) (lf 7449862223) (lf 3383707)) (node (lf 927837190414786694) (lf 62125695688745) (lf 14967070875) (lf 3244363)) (node (lf 100615985488007) (lf 35737953558553) (lf 15973810374) (lf 3539327)) (node (lf 1318945) (lf 9371810785588751548590) (lf 811091) (lf 12214255651))) (node (node (lf 11074183301) (lf 97318121824421) (lf 62128917192781) (lf 3211559)) (node (lf 10403111059) (lf 106114751766697) (lf 69825364418639) (lf 3359067)) (node (lf 10330428896601853558792) (lf 35738222026781) (lf 909419) (lf 139647641436176)) (node (lf 35736342700049) (lf 141300197744801) (lf 25502367852) (lf 11274715176))) (node (node (lf 13356032135) (lf 1925295) (lf 5839151123) (lf 3309875)) (node (lf 86321931657349) (lf 3959873587) (lf 140202699579551) (lf 3211631)) (node (lf 102815008792731) (lf 105565801365676) (lf 13503521126143666798638) (lf 139648178307096)) (node (lf 123705863938201) (lf 14430036103) (lf 140754603065566) (lf 15033172020))) (node (node (lf 92918464454789) (lf 7449485359) (lf 119311441649815) (lf 3178813)) (node (lf 47832446984199) (lf 93694038668630720082395158) (lf 9445746397716005126304) (lf 3252619)) (node (lf 34636831121431) (lf 96114251527134608856825886) (lf 132507192107185) (lf 10940039198)) (node (lf 29140078370853) (lf 1695939) (lf 3162371) (lf 117660629778496)))) (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 16040730831) (lf 3211543)) (node (lf 97316510998665) (lf 62126769446957) (lf 123160135155916) (lf 3375445)) (node (lf 6715326495144419672198) (lf 31339638497305) (lf 130857454583974) (lf 9663963152)) (node (lf 18144022437905) (lf 1581121) (lf 8523800663) (lf 548899))) (node (node (lf 4764803079) (lf 1044931881915957412) (lf 62128917192721) (lf 3424553)) (node (lf 1677893651) (lf 132504104607917) (lf 123710025195735) (lf 3408225)) (node (lf 119307280507017) (lf 35738221977645) (lf 1958123) (lf 10939990040)) (node (lf 88521357631641) (lf 9445602264933595480224) (lf 25502253116) (lf 13087604776))) (node (node (lf 1677795335) (lf 7315267629) (lf 22817685524) (lf 3473717)) (node (lf 30238247673875) (lf 33538661834773) (lf 193520556818512) (lf 3342703)) (node (lf 1286173) (lf 35738356244511) (lf 17114718415) (lf 92369446043676)) (node (lf 106113677861009) (lf 7047094281) (lf 140203706269886) (lf 17046683700))) (node (node (lf 756688309476966532) (lf 7449600047) (lf 122060287959190) (lf 3408193)) (node (lf 87421443301523) (lf 93696104730989123407757334) (lf 7047241765) (lf 3375485)) (node (lf 105014166282391) (lf 106115691372719) (lf 9445818464107210014896) (lf 105563719991326)) (node (lf 3557138469) (lf 1925339) (lf 3227907) (lf 131954281152576)))) (node (node (node (node (lf 873787397950718084) (lf 131956428636256) (lf 873787397950718084) (lf 873787397950718084)) (lf 31338833158153) (lf 13893165199) (lf 3424537)) (node (lf 7674638247921714299016) (lf 62126769446929) (lf 53332690034719) (lf 3490133)) (node (lf 7896026205551489900678) (lf 4228358203) (lf 7584161833) (lf 100065222246416)) (node (lf 53328528793617) (lf 96716463925156082222497824) (lf 2105561) (lf 15033172003))) (node (node (lf 79187223900077411688054791) (lf 1044931881915941000) (lf 123709085556881) (lf 3162411)) (node (lf 1946361877) (lf 132503030800529) (lf 140202833862871) (lf 3514795)) (node (lf 972865490711134356) (lf 4362575917) (lf 7584194605) (lf 105563317338136)) (node (lf 88521357598865) (lf 581699) (lf 14093884496544902529086) (lf 15771959336))) (node (node (lf 22541666230281) (lf 11879686285) (lf 52232641372183) (lf 3408183)) (node (lf 47830836387863) (lf 33538661720085) (lf 193520556703776) (lf 3457393)) (node (lf 103914386186389) (lf 69823350956087) (lf 62129856946257) (lf 10469531676)) (node (lf 1335331) (lf 180326886850568) (lf 141304358904033) (lf 117659958689846))) (node (node (lf 86321394720901) (lf 16040468655) (lf 123709622509721) (lf 3547567)) (node (lf 100615985504407) (lf 12752183462) (lf 1603340847951921188) (lf 3473789)) (node (lf 122606218076311) (lf 140200686117039) (lf 9445818463007429755056) (lf 123155906297886)) (node (lf 1368103) (lf 14832771277) (lf 3326211) (lf 15033172035)))) (node (node (node (node (lf 9463472261) (lf 17046683755) (lf 9463472261) (lf 9463472261)) (lf 89464347790445215167578120) (lf 6510223439) (lf 3195163)) (node (lf 1543675923) (lf 132503030849705) (lf 69825498701903) (lf 3424599)) (node (lf 31338296188949) (lf 12819325083) (lf 16175145129) (lf 117657408552976)) (node (lf 53328528777241) (lf 11806208975238511067168) (lf 1040507) (lf 16107044899))) (node (node (lf 11208351879) (lf 1532077) (lf 712787) (lf 3309867)) (node (lf 3557007381) (lf 8855234388183685070992) (lf 140202699612375) (lf 3424613)) (node (lf 1269787) (lf 4094009373) (lf 130307833036972) (lf 123155503644696)) (node (lf 123705863954577) (lf 1630279) (lf 115457101795695841518534718) (lf 12885426228))) (node (node (lf 84122371432583) (lf 15906349229) (lf 12618104419007622332438) (lf 3227961)) (node (lf 30238650327059) (lf 11363464594523139899412) (lf 123709890961617) (lf 3359091)) (node (lf 8117288054694580748428) (lf 69823216705591) (lf 111225344864161882050265136) (lf 15771861020)) (node (lf 811043) (lf 1695949) (lf 17248952513) (lf 131953610063926))) (node (node (lf 95118293049477) (lf 16040583343) (lf 1794139) (lf 3457353)) (node (lf 118209782161559) (lf 35737953558581) (lf 16040927431) (lf 3383707)) (node (lf 8191075032088930599054) (lf 140200551866527) (lf 974899) (lf 11274616867)) (node (lf 10846892702916925472774) (lf 6376005711) (lf 3482023) (lf 1925315))))) (node (node (node (node (node (lf 1335429) (lf 123159664394326) (lf 1335429) (lf 1335429)) (lf 12282355879) (lf 7449731087) (lf 3293453)) (node (lf 927837191354310790) (lf 62126769446959) (lf 122060556427418) (lf 3293515)) (node (lf 118208171532423) (lf 31339772715033) (lf 15973810342) (lf 83572547584016)) (node (lf 18144022470681) (lf 9371810785588751548574) (lf 811059) (lf 12215148598))) (node (node (lf 13221666949) (lf 97318121824393) (lf 7584096337) (lf 3309863)) (node (lf 84672462880915) (lf 97318390276241) (lf 52232641437727) (lf 3211615)) (node (lf 10330428900450345598984) (lf 4362575931) (lf 876643) (lf 85772107743256)) (node (lf 53328528744465) (lf 869299194305052832) (lf 208915397443644) (lf 100066832859176))) (node (node (lf 7305658333200028598407) (lf 1053944579064430754) (lf 2785362) (lf 3375413)) (node (lf 85771907383428) (lf 3691405331) (lf 9371954918371161194702) (lf 3244399)) (node (lf 120407194837147) (lf 103916332482716) (lf 17114734831) (lf 86871887822876)) (node (lf 106113677893777) (lf 963883583311200390) (lf 140754603065534) (lf 876596))) (node (node (lf 92919001325701) (lf 4228243495) (lf 122609976533143) (lf 3277119)) (node (lf 84022336846697872777953286) (lf 93696104730989123407855654) (lf 9445746397715736690848) (lf 3449251)) (node (lf 52231030448159) (lf 106115691405495) (lf 132507192074417) (lf 92369580261406)) (node (lf 3020234789) (lf 1794255) (lf 3187075) (lf 123158187999296)))) (node (node (node (node (lf 1597575) (lf 139652339056726) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 14027448463) (lf 3277079)) (node (lf 114910844559497) (lf 35737416572945) (lf 1826911) (lf 3391829)) (node (lf 7895918115861830975622) (lf 35737953443865) (lf 15973531814) (lf 10939924496)) (node (lf 35736342749209) (lf 35738356260913) (lf 8523800631) (lf 1335363))) (node (node (lf 2617434119) (lf 8560081976655523119240) (lf 132506252353743) (lf 3457321)) (node (lf 3556941843) (lf 132503030833297) (lf 140202833862875) (lf 3440993)) (node (lf 119307280490633) (lf 35738221977629) (lf 1941613) (lf 92369177608216)) (node (lf 88521357631633) (lf 1153027620231053472) (lf 2089087) (lf 117659019165736))) (node (node (lf 2751537159) (lf 7315365933) (lf 22817685524) (lf 3506485)) (node (lf 47830433718291) (lf 33538930286629) (lf 193520556818464) (lf 3375473)) (node (lf 33537319477269) (lf 69823350956091) (lf 17114718383) (lf 10469408796)) (node (lf 123705863905425) (lf 180326886932550) (lf 17249067249) (lf 105565330604086))) (node (node (lf 1155085) (lf 7449468943) (lf 118761685827734) (lf 3440961)) (node (lf 100615582834835) (lf 93696104730988573316399126) (lf 7315677221) (lf 3391869)) (node (lf 122606352326807) (lf 106115691372703) (lf 8892402629997261095088) (lf 10603749406)) (node (lf 3557072901) (lf 1053962173398220994) (lf 3252619) (lf 139650862661696)))) (node (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (lf 57728186064937) (lf 16040845519) (lf 3473689)) (node (lf 7674638256168252850316) (lf 91882494582086001678942224) (lf 53332690001999) (lf 3539285)) (node (lf 7896026205551422750854) (lf 94905178124558541550665754) (lf 860201) (lf 105562780467216)) (node (lf 53330676293663) (lf 11806208975238779568176) (lf 1908953) (lf 15033720928))) (node (node (lf 10134560903) (lf 876603) (lf 132505178579089) (lf 3195179)) (node (lf 29138736029701) (lf 132504104607889) (lf 123710025162911) (lf 3539297)) (node (lf 972861642219094152) (lf 4362575901) (lf 7584194637) (lf 10201096216)) (node (lf 106113677910169) (lf 680003) (lf 14093884496544902398014) (lf 131952670539816))) (node (node (lf 1677860873) (lf 15906250925) (lf 12618104422856248672326) (lf 3424567)) (node (lf 30238247673863) (lf 11363464596172608782372) (lf 141302345490653) (lf 3482023)) (node (lf 88521223348365) (lf 35738356146207) (lf 62129856946225) (lf 13087506460)) (node (lf 303139) (lf 1477237857751449608) (lf 141304358904001) (lf 123157516910646))) (node (node (lf 95117487743109) (lf 12819226791) (lf 14564384921) (lf 3375433)) (node (lf 118208171548823) (lf 12752183446) (lf 195720049868836) (lf 3506557)) (node (lf 122606218076303) (lf 140200686117023) (lf 1007735) (lf 15771877406)) (node (lf 30239724216359) (lf 15906513101) (lf 3350935) (lf 15033983072)))) (node (node (node (node (lf 10000343173) (lf 17047576702) (lf 10000343173) (lf 10000343173)) (lf 89464347826474012186542088) (lf 62128917192783) (lf 3440925)) (node (lf 1812111379) (lf 106114751783057) (lf 69825498701855) (lf 3473751)) (node (lf 31338296188937) (lf 104466222637210) (lf 1908905) (lf 123154966773776)) (node (lf 35736342732817) (lf 11806208974138999439392) (lf 1007707) (lf 16107462768))) (node (node (lf 13355835527) (lf 1925293) (lf 745555) (lf 3326251)) (node (lf 3556941829) (lf 3691421747) (lf 122610245099679) (lf 3457381)) (node (lf 50029859676187) (lf 95507501207548606221221916) (lf 1957999) (lf 10201423896)) (node (lf 123708011454623) (lf 5839118407) (lf 141304358887647) (lf 548916))) (node (node (lf 92918464454791) (lf 8707709976289488437388) (lf 12618104422856248573974) (lf 3309881)) (node (lf 47832446984211) (lf 11363464596172608667668) (lf 123709622460577) (lf 3391859)) (node (lf 8117414157133615939732) (lf 69823216672815) (lf 13577312605488510795824) (lf 131951865233436)) (node (lf 1351843) (lf 1679555) (lf 17248821441) (lf 139650191573046))) (node (node (lf 112710479093893) (lf 16040452239) (lf 6376087579) (lf 3490121)) (node (lf 100615985488019) (lf 31339772813353) (lf 16040927399) (lf 3408255)) (node (lf 8191210140627843104918) (lf 105015642808479) (lf 1007715) (lf 11275624488)) (node (lf 11745435815) (lf 7449747535) (lf 3514795) (lf 16107044931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208e02e80630029 0x209630a86e70d5d 0x209e05d8123099e 0xd84414c59d0b6d) (w 0x10f422d482b8b1e 0x16942c08446905b 0x17f43798693105f 0x13ec35e86bf0bf6)) (q (w 0x91a418c5310a26 0x16da419c36b06ea 0x13a241ac57b0b02 0x1bc435d48378bb2) (w 0x117c2bd84589073 0xb6222fc49b08b3 0x11a241dc2bf0176 0x1bf434c483d8986))) (q (q (w 0x194a420c677107f 0x211630888438dfa 0x2ec15f812305d2 0x212624f882a908f) (w 0x1ab4425c6f10ddd 0x133c427c5a5109b 0x214e13f808490a3 0x52a42ac0db0245)) (q (w 0x215e0ae81610636 0xba242cc83f0c21 0x196442dc5b70b06 0x1a842fd85ff0e02) (w 0x162422d485d8d3a 0x12bc1f7485f8afa 0x10f422548618972 0x219607b846c90c7)))) (q (q (q (w 0x1bb4433c6fd0df5 0x12a42d485b710d3 0x52435c59d0b1a 0x1d4436c0ed01e6) (w 0x1644071845c90df 0x212c3684871887a 0x21d62ac88738b4a 0x117a43bc0b305b1)) (q (w 0xdcc123445f81aa 0x6dc09c437386d2 0x1a6437e868c90f3 0x19b243ec44910f7) (w 0x1bac341487f8de2 0x7440db87749103 0x5ea442c1391107 0x1bf4355488786ee))) (q (q (w 0x162a445c6fb1113 0x192a446c6050dba 0x22143f3488f8dce 0x7440dc876c910b) (w 0x1722442c139110a 0x224e262889186ee 0x13da179c38305e5 0xe0c17b48958b0a)) (q (w 0x2266378868e912f 0x1126224889b8d5a 0x115c444c8890d31 0x227e101850a913b) (w 0x19c4450c6b50d65 0x229643f86489147 0x1f3a453c8a109a1 0x1a42454c7ef112e))))) (q (q (q (q (w 0x12dc23648ab8dce 0x22be2c085b2915b 0x16da443c1b7110d 0x81402348b186aa) (w 0x22ce37e866a808f 0x39a45ac1c30e8d 0x210c33540e78c1a 0x22de15282468c1b)) (q (w 0xb9a45cc1ad02f9 0xacc2b648bb8ca6 0x22fe37886d0917b 0xf6c31e86a90d0d) (w 0x80417c48c18472 0x6dc1bb83ae8403 0x8e42fb863e9187 0x231641a84568c7f))) (q (q (w 0x2192463c58709ed 0x1bc432448c9898a 0x1a5435a864e9197 0x233e22682db119b) (w 0x234635f86d70d25 0x235627b88d3889a 0x91a46bc89b09a9 0x22cc37d48d986f6)) (q (w 0xe7a46dc39d1167 0x162422748dd914a 0x1142470c2dd11bf 0x1ad434a48e391ae) (w 0x1f140e887bc91cb 0x23a6159823491cf 0x23ae0e281c30fcd 0x23b60e281ad0ee9)))) (q (q (q (w 0x8e2477c5a30b6d 0x122c430463d8c7a 0x6e425d84e691e3 0x23d6102823291e7) (w 0x5247bc2b3075d 0x5247cc0fb01e2 0x3c43b2c7650ee2 0x1dca3b8c0f701f6)) (q (w 0x1dc43c987f310da 0x78417c87868ee3 0x3e4077801491f7 0x23fe40287df11fb) (w 0x1bca480c60d0731 0x16a416c888f911e 0x241637386f29207 0x14c440685cf101d))) (q (q (w 0x241e2d485ad0b3a 0x169a484c6d10ac5 0x210c376490b90d2 0xd542c785a905ce) (w 0x173c3a1490d8b3a 0xd54173490f8e8a 0x181433583989223 0x30c00a4913830a)) (q (w 0x245e09a8915818a 0x163c1aa890105cd 0x21fe43f86ee9203 0xcc448649198732) (w 0x2476378862a9237 0x145416b821b0c92 0x4ea48fc1e90522 0x12142634921818a)))))) (q (q (q (q (q (w 0x12160c1817b0822 0x15141ed88810d89 0x1c0435088c4898f 0x195c32c85fb0bfe) (w 0x16441aa849905ce 0x1c04373869c9103 0x16244588457118b 0x163c24c88810b06)) (q (w 0x248e373867a9103 0x1b9c32b49258d5e 0xb9c493c7010caf 0x16438349298b6e) (w 0x24b637285ec9257 0x18b2497c0010c72 0x24b4342462d8dce 0x1512496c3db0002))) (q (q (w 0x167441485b306b2 0x213e42784cc9263 0x24ce2fc86ef0b51 0x1354426c84d0b51) (w 0x24de15f82d6926b 0x16b42ce8531121d 0x126422b490f8b52 0x1d1449dc58d1273)) (q (w 0x243c19887350ba6 0x18142fd86990de6 0x1cc4223868d0d22 0x1bc433c493d887a) (w 0x25061e7893f8d1e 0xe7249ec3bd1279 0xafc173494386aa 0x163c4a3c2fd128b)))) (q (q (q (w 0x252e0f484f69293 0xe124a6c88b0b6d 0xe160c1817d063a 0x24322fac5f70be9) (w 0x1cd43a2833105fa 0x17de15f85dd0b9e 0x1cc42fb85130e85 0x13ca4a7c73303ea)) (q (w 0x254e22389518b0a 0x25562fc868f0d76 0x1d0c1e785310cf2 0xef44a787310bee) (w 0x1cc24a7c73303ea 0x253c21387430bee 0x253e0fa82030e66 0x127c38188a10999))) (q (q (w 0x1ab426749579092 0x1bbc0cb849f0bf2 0xcc4084890f0e52 0x17dc39a87450e66) (w 0x20c43a185dd0b9e 0x1654236873103d2 0x24f439d894f0e5e 0x20fc37645f783ea)) (q (w 0x16ca49ec5a5121f 0x1c0426685a50aaa 0x18142fd86ab0dda 0x167422b86990d3a) (w 0x1a824acc58d0932 0x257632c895b8d6a 0x14544afc1e90435 0x16a41c8882892c3))))) (q (q (q (q (w 0x1aac3768701099e 0x1a6434e86050bf6 0x167421e858d08ae 0x16a4198873092c7) (w 0x5024b3c6ed12cb 0x10fc240844b013e 0x1874341869107b6 0x1b1437985eb0bf6)) (q (w 0x68c1c889310b52 0x167426684cf083a 0x27e414835b069e 0x1ab42fc86ef12c9) (w 0x12fc1f783f1013e 0x1d04414835b0e52 0x167424787370e7e 0x17ec3798964813f))) (q (q (w 0x27c2bd84470d22 0x259c30286a50df6 0x1d142ce89630e76 0x154c2ee85cf0e6a) (w 0x104424783bd0776 0x7a4418409f8bee 0x253c398872f0283 0x252204fc09f0e86)) (q (w 0xd54494439186aa 0x17ae05e844a8903 0x111a2fbc56b0e85 0x1a64302861d8d1a) (w 0x12642c684570d4b 0x24a2498c43d077a 0x16742c7849f06c2 0x253e21384d29293)))) (q (q (q (w 0x259639982030e5d 0x7d416b890d03d2 0x16a437985fb0c96 0x25924b3c59d0662) (w 0x16244b382fd0612 0x1bcc2fd8691088e 0x25962ce83310b52 0x7a44b3c51709ed)) (q (w 0x1d0c29788bc92d3 0x2124b5c83109f2 0xd241d781830562 0x1ca44b582d305ce) (w 0x1ccc23284611092 0x1cbc10181ff0b36 0x111c2bd858512d2 0x1bec34886bd08a2))) (q (q (w 0x1bcc30285fb0ca6 0x140402281f50dda 0x1cd41e1809f0a06 0x1cc4498873b12ca) (w 0xd9c1d549318e8a 0xab4105824712d7 0x1d0c2b682710566 0x1694190852f0a62)) (q (w 0x25b63a081e10b52 0x17ec2c48691088d 0x25b4379893112df 0x27c2818501008a) (w 0x1cc44b287350b3a 0x14bc2fb49318e8a 0x13542d2841b084e 0x17e42fd86ad0de6))))))) (q (q (q (q (q (q (w 0x1cba2fbc68f0d22 0x17e410186bb12d2 0x134c4ab86ad0e66 0x1ca4383849f0852) (w 0x161439381b1038e 0x17dc2288447017a 0x259439a8931030a 0x14043a287310b3a)) (q (w 0x166a2fbc09f0a06 0x24c62e2846188c2 0x1cea4abc6ed0b51 0x25b621e89659262) (w 0x1cd407183770e51 0x17fc32c894705de 0xd242c884570d42 0x80c3998965057e))) (q (q (w 0x1cc44b681f5077a 0x17dc2e285c7091e 0x25962808503013e 0x25b626788a30731) (w 0x1ca41988309032e 0x82c1b883830e6a 0xd2413b89650e5e 0x17142e38731091e)) (q (w 0x27c281804503c2 0x1404230409f8bee 0x17de1dd83c688c3 0x118602284610822) (w 0x1f724b2c59108ad 0x10f44b249718a62 0x25ce48c85a892cb 0xb644bac8a50731)))) (q (q (q (w 0x112c2bd82e692ef 0x181432980bb057e 0x1bcc2fd86910dda 0x25ee21384d492f3) (w 0x25e43de897d8352 0x25fe37785f90d5a 0x118628184610b89 0x15aa426c84d099d)) (q (w 0x133a12bc57304ae 0x64422f89819112 0x15ac12b853c88bf 0x260e43f85a684af) (w 0x19fa4c2c95d05d5 0x262631889878d6a 0x1464213822107ae 0x155c2d3498b8522))) (q (q (w 0x186e300861a931b 0xec41d7834306e5 0xd041d5498f8362 0x2646152824706e6) (w 0x25c24c9c1b1131e 0x16942978995917a 0x114434885fb0de6 0xc2c3ef87cf0b3a)) (q (w 0x1f2a4cbc0bb0602 0x26662978531117a 0x1d3a4c8c1b11321 0x1da422880b51326) (w 0x17ec37d86911092 0x169437686f30c0a 0xc142ce87bd1332 0x265c3dd87c90f9a))))) (q (q (q (q (w 0x80c281850103c2 0x6a44a1499383fe 0x1da44c887bd1287 0x17e437d866d1092) (w 0x1f2437686ef0c0a 0x15c1e849978502 0x15ac15a841b0e26 0x169429785310f96)) (q (w 0x265e2ce83bd132e 0x14bc298856d0f95 0x106c2b987ca9337 0x6a41aa84d512fe) (w 0x21243b4898f0f7a 0x18142fc86fb0d5a 0x266c2d286ed0dde 0x14040fa81e1132e))) (q (q (w 0x80c3dd81ff0a06 0x25fe33d859d0f92 0x266c3de82811285 0x19bc37985a51332) (w 0x2d43a749438b3a 0x1a444bf8451132f 0x1eec3e689430bf6 0x264c10185030a02)) (q (w 0x25fe20d84d49287 0x11444ccc8ab0de5 0x267e2c0844a933b 0x1bcc34a89a18b52) (w 0x192c32785fb0bfe 0x1fbc198883b1347 0x269e4728450934b 0xcc44d4c99d0b51)))) (q (q (q (w 0x26b62ce89ab8176 0xeaa4d7c0bb1339 0x2ec22849b18362 0x17bc2f680009367) (w 0x162c31c83b7136b 0x75c27781ef0472 0xb6c1af80cd01ae 0x1b7432782e705d6)) (q (w 0x1a5430285ff0ca6 0xafc2c789b30d1a 0x16a419483390176 0x7d44d785a50a46) (w 0x26543e749b78b3a 0x26bc2d2852f136e 0x140c280859d135a 0x22f441049958406))) (q (q (w 0x20ea45ec52f0a62 0xd2432583a90642 0x25e637989790bf6 0x1a341a486051175) (w 0x1604190844b0752 0x25e42d285ad0aee 0x22ee45e82bf0176 0x20840d3842d11c5)) (q (w 0x22ec15882b30e4a 0x1f7c05d850303ea 0x14044a189950406 0x26543ef89a51326) (w 0x80c4c989430176 0x268c0f482de9177 0x1a4422548bd8662 0x1bcc2c489438bf6)))))) (q (q (q (q (q (w 0x25e64d185a905b2 0xadc10c80550e49 0x14c4410856d0502 0x18ac37985a50a5e) (w 0x1a3c34885f90bf6 0x25e42c482cb0896 0x193a10cc0bb061a 0x7a416d82cb934e)) (q (w 0x86618680bb0432 0x193c4c9c1e905b5 0x160c22586950bfe 0x22f43f782190b02) (w 0x14040fa87b9061a 0x2ec23088bb0a06 0x14c42d24219813e 0x1a442fd86f3132b))) (q (q (w 0x24e24d6c44b134b 0x10f42c6844b10f6 0x26de23d859a9273 0x247434749b98996) (w 0x145c228821f123b 0xec24ddc1f500b6 0x26fe15b89bd838e 0x270620d818511c5)) (q (w 0x27c05d830d1375 0x106c2b549bb83d2 0x14c427887b7079e 0x19e437985a50a5e) (w 0x1a3c34885f90bf6 0x69c26a49c388a2 0x15ac15b841b0e22 0xcc429787a90ada)))) (q (q (q (w 0x1ab437985a90b4a 0x1a3c34885f90bf6 0x2ec41884510f6e 0x8642ce89bb1386) (w 0x140c28083bd0176 0x86604f84611176 0x145c228893f07a9 0x26ee1de87a500b6)) (q (w 0x15b42b983f70a79 0x118445d89ba8a7b 0xf524ddc219013e 0x5140bf49c38a2e) (w 0x15ac08e897e82ff 0x14c414087cb0442 0x18c42d2852f1336 0x17ec2ff86ef0d5e))) (q (q (w 0x19e433d867f0bf2 0x16c28b859d07aa 0xef44dd87a50f9a 0x22ec281850103ea) (w 0x86610c809f08c2 0x11b233fc055024d 0x266e06488bb891e 0x184c3568127099e)) (q (w 0x270a4ddc6ef0bf2 0x1abc4bf49c380b6 0x19ec29785fb0ade 0x145c4dd83d50b4a) (w 0x1b324ddc3bd00b6 0x14bc2b749c58c7e 0x15be26a85a50836 0x17e42fd86ad0de6))))) (q (q (q (q (w 0x15ba4e3c68f0d22 0xe722b7c6ab0dda 0x15be335856f0502 0x1c4a4e4c0a908a1) (w 0x180431949cb8852 0xa0434082210c67 0xc3c02d89bb07aa 0x6a41de87a50a2e)) (q (w 0x2736300865a9377 0x14040fa85951375 0x16bc1c685e30a06 0x26ee2ce89ab0996) (w 0x17e4140866d0739 0x1624223868f138e 0x15bc302865305ce 0x80c3dd858f06aa))) (q (q (w 0x140c28081f51376 0x16bc1c685e30352 0x15be2ce89ab0996 0xc143d282030f75) (w 0x16744d5856f061e 0x26ee0ff82468adf 0x1e92488c3051221 0x273e27989c78a2e)) (q (w 0x15be10c856f013d 0x1af422880bb139d 0x169437985fb0d22 0x14c42ee87ca939f) (w 0x25a43db49d18f7a 0x17744b487a893a7 0x17f435f853113a6 0x274405d84510d26)))) (q (q (q (w 0x16742c285fd939e 0x14c43db49d58406 0xb6a4ebc7a90bba 0x2ec4eb830d09de) (w 0x16942fe89d10b0e 0x17ec2ff86f30c9e 0x275422386910d2a 0x16d22fec2030b3a)) (q (w 0x14641eb49d58692 0x276602d83d7884e 0x2ec18082bf05b5 0x2776300865093b7) (w 0x25c42fd86f30b49 0x1f3c22885dd0d22 0xedc1dc858a93bf 0x27840f7800093c3))) (q (q (w 0x8e431c85ef0bda 0x35c066852303ae 0xbac2d289db06be 0x1b74379864f05ce) (w 0x18142fd85ff0ca6 0x163c34686910d2a 0x25e41948339057e 0x17b605d859d0602)) (q (w 0x17be29889af0b49 0x2ec0fa85ed08a1 0x17ee49782388bdb 0x167405d85ed13bd) (w 0x17e433c83ce8bdb 0x1bbc36ec513084e 0x27442ee85a50f96 0x17f42f6892f8f7a)))))))) (q (q (q (q (q (q (q (w 0x86404f859d077a 0x249426a456f8ade 0x17f64d182d88bdb 0xcc405d89e18b06) (w 0x1e944d5c9ab0616 0x173c3f749e38f52 0x109c4a0845093cb 0x279e41089418a26)) (q (w 0x144c4f4c427079d 0x174c4a087ec93d7 0x17744f2494193ce 0x26ac2b789419282) (w 0x86404f83bd0176 0x18e631c823893cb 0x27b62d289990895 0x16924f7c5770af6))) (q (q (w 0x1a34376844b0b02 0x160c2c489ec93e3 0x1ee410187de93e7 0x27de2bf84f293eb) (w 0xf6a4fcc1850251 0x212c33c46858d0a 0x14c44fdc3cf0b4a 0x1d7c4fec513084e)) (q (w 0x280643f85ac93ff 0x280e22385810b51 0x28162fc868f0dde 0x1ac4503c6d70da9) (w 0x135449283ce9413 0x6a4505c4270a26 0x174c2e787bd0f96 0x8644f2856f0f9a)))) (q (q (q (w 0xf3a2b7c09f077a 0xa444b049e58a26 0x283641c862a92c3 0x19cc2b186010db5) (w 0x1b6010806c8c03 0x283e18583050f75 0x283c3e783010f79 0x284e05d82da9423)) (q (w 0x163c0698361108d 0x285e36b867c942b 0x2ec4cb4a198c2e 0x16c02b8710932f) (w 0x24442c185b69437 0x287644c86129223 0x17962f385e50001 0x18ba2f3c83f0c8d))) (q (q (w 0x117250fc6170dae 0x36c15f8985930a 0xdc42e34a218b22 0x7a44f98a129447) (w 0x174c2ee88210a62 0x14c44f94a258176 0x7a42e78a130fda 0x26ac05d8a250fde)) (q (w 0x278c2e987b8944b 0x1a542ff864f144a 0x10f405d844b1272 0x1f342ce892e944b) (w 0x289e1de838d0ba6 0x11624b1c49912c5 0x181444b86990192 0x133c22f86ab0ed2))))) (q (q (q (q (w 0x17341c1876888bf 0x1f3422f848f0936 0x289c3de81a912c6 0x80c28183bd144a) (w 0x284e4ee8a1288bf 0x14c42d289f30df2 0x1774407880d0b3a 0x26ac0f487e50ba6)) (q (w 0x117c3e187af0176 0x16742f7445f8406 0x174c2ee880f101a 0x17be3e189ab0fca) (w 0x24e43e785d30fbd 0x10f405d89ab1442 0x1f2c2e787cc944b 0x16944e885311102))) (q (q (w 0x1bb432c82eb0b06 0x1a6435086050bfe 0x1eec2c880db08ba 0x117c2f7843d144a) (w 0x48a22fc1f5077a 0x1dca2f7c44b143a 0x1bbc48346059292 0x15bc22f809e920f)) (q (w 0xc043e1445f8432 0xc343e14a258faa 0x117c51282030f5e 0x26022b7c09f0ade) (w 0x126449c893b023a 0xc043e6411d887a 0x28442e987df144b 0x28a618687cc944f)))) (q (q (q (w 0x289c10185d30f72 0x117c2b783bd023a 0x1ef2515c09f0432 0x28ac4f1830f061a) (w 0x15bc08e8a270406 0x27c1de821908be 0x4763738614813f 0x8663a888810ec1)) (q (w 0x117e2c8835305d9 0x15be24c89811275 0x208430ac43d1275 0x15f4172493b901a) (w 0xd3c4e242e585da 0x16cc2db826d0a8a 0x15f6213880c85db 0x26062ce835512e5))) (q (q (w 0x169a2ffc5ff0ded 0x145c10f4a278a62 0x3242424a2b83d2 0x121617382eb0692) (w 0xb64516c5830b51 0x17e432486ef145f 0x28c633683988bf3 0x134a2bec3c30af9)) (q (w 0x28d622c8a339112 0x28de3d784990f71 0x16c4e189891455 0x28e61be85cc9313) (w 0x80c3d44a3b848e 0x193c5174a3d8f9e 0x228c26a4a2f8dee 0x18542138a329147)))))) (q (q (q (q (q (w 0x1f92519c4990fba 0x13ea51fc7af0612 0x24a520c6b50d82 0x1644c54a4380c6) (w 0xafc2c78480948b 0x1f7417e88808903 0x21bc0494a47901a 0x1c54437c38500d2)) (q (w 0x6ac3b582191493 0x28cc0c281970346 0xef40f081f51102 0x8661c685af0776) (w 0x1dcc3ac886f0e39 0xe340cb81a30356 0x1c74034809890df 0x21bc1ce8281052a))) (q (q (w 0x1d640e0871c90df 0x24041ce832f052a 0x1bf4335886f030a 0xafc1aa83910ca6) (w 0x10440f082190faa 0xeec1e384150812 0xef452385af008a 0x29243a8421983ea)) (q (w 0x65c0d181ab0ed6 0xbf43ea8a33030a 0x10441de81e10432 0xeec1e384150812) (w 0x8661c685af008a 0x251c24283530ef5 0x203c2c882fd057e 0x3241c2877a890b)))) (q (q (q (w 0x1ad4350845d10e2 0x16441de84850cb2 0x1216407843d0fbe 0x17aa437c5911309) (w 0x4ea440c43d11ae 0x2a409a48d7830a 0x1dec2ee81b713ce 0x185406480e30fde)) (q (w 0x187437e869908ba 0xbf421e85910b2a 0x1fbc2ee88208c3b 0x28ce0d68134930b) (w 0x2f42fe4a47922a 0x291c3b04a498676 0x61409a4a4b8ef6 0x24e42b78a4d8152))) (q (q (w 0x3240718a491496 0xef40f081f510de 0x10f415f80450776 0x18762ca83bd0c3a) (w 0x1f942ee89fd1019 0x293e2ce83bd05fa 0x1ebc37e86291455 0x12417580670ca6)) (q (w 0x291c09d80c90ee2 0x1d643b98915035a 0x163c5278a491292 0x7840fa861d101e) (w 0x165404f80450776 0x1a4105461d857e 0xd240bd8279010a 0x28c37886ff0b6e))))) (q (q (q (q (w 0x250400a86ef0b1e 0xcec05e801f0b52 0x6dc43c89ff026a 0x291c1de838d0bba) (w 0x7841dd80450b2a 0xcec05e89a88c53 0x29243b049a98ea6 0x18a44d482fd0902)) (q (w 0x165452382bf03ea 0x12060f083bb008a 0x2f452482fd1281 0x123c240859d0ec2) (w 0x78407b846d148e 0x165402283bb077a 0xd4c4a34481857e 0x17744f588208c53))) (q (q (w 0x195433c86290fde 0x1dec223868f0de2 0x293e2bb85810b3a 0x4ec39280690f71) (w 0x20c40e1819503d2 0x2f441089ff1416 0x1fbc4a085dd0152 0x1c22528c5950ef6)) (q (w 0x4e409a8069122a 0x275c0c281950192 0x169426782ef0676 0x1bb4355865b0b52) (w 0x1c1417f86fd0cea 0x21241b089490df6 0xeec0f081f5093e 0x163c15f8595008a)))) (q (q (q (w 0x17744fe87788cb7 0x293c528865b0eda 0x28c232dc1f5077a 0x1dec3788353032e) (w 0xbf42d4890d0dde 0x1204527865b0662 0x7d415f861d0786 0x2132240c09f077a)) (q (w 0x133230ec331032e 0x1bbc37886ad084e 0x25c43ee865b8b4a 0x127c30e87cf0bba) (w 0x1a6c30a49498b3a 0x3dc37787d50de2 0x2a44b881350b4a 0x1f3c4ef85dd036e))) (q (q (w 0x277e2ce8595077a 0x1a443a880bd08a1 0x1bcc07b86e7148e 0xcc44b185a90faa) (w 0x16744a4876b13be 0xef40f084810fbe 0x165404f80450776 0x4d4054844a8903)) (q (w 0xd242478171106a 0x28fc05e897882e3 0x1a440b8846d0eb2 0x1bcc37886e70dfe) (w 0xcc44b185a90dde 0x2f418488bc82e3 0x58c0b88a4b0f72 0x291c1de89a9148e))))))) (q (q (q (q (q (q (w 0x29220b8c3bb0b2a 0x292c3f787b90612 0xdbc0b885830b3a 0xeec0b180f505ee) (w 0x25d416b41718b2a 0xcc40cb8309117b 0x2a446984f49293 0x208409a85310a2a)) (q (w 0x25243f785dd074a 0x16542c1857f0b02 0x29424a4c34903d2 0x11b440749a9877a) (w 0x26a430e848f0936 0x1dec2ca82f71292 0x126c35284589293 0x32407e880f087a))) (q (q (w 0xef43bd87b91292 0x8e40ee89689293 0x151436286eb0c6e 0xca41b183ff0aaa) (w 0x16dc2d98523049e 0x1c042d285a9099a 0x1b9c37686ab0d72 0x116434c869d0dfa)) (q (w 0xd8e24f859d0b1a 0x7a44d4c8311019 0x18741b187e50bba 0x32424f859d077a) (w 0x62c426436381fa 0x20d422349df8676 0x1ad437887030d1e 0x27f626786b30d5a)))) (q (q (q (w 0xd2448a8135030a 0x1d4c2ee89fe9463 0xbdc30e89df1462 0x16742ca83bb077a) (w 0x275c49e49ff893e 0xd8c3d7896308b2 0x127c4ff80c901fa 0xd8e4a4859d077a)) (q (w 0x1bf43bc86ed1329 0x11643b686990bba 0x3f43b989630932 0xb7249ec59d0192) (w 0x2f429889a313e6 0x17743a387790676 0x25e24f9c76d1462 0xcc4184884d149a))) (q (q (w 0x27ce0f4859d13e6 0x123c24c846d0ee5 0x1d9c49e82f713e6 0x80c0b8894906c6) (w 0xef40f085950902 0x5c604f80450776 0x162c2a281dd1389 0xca416683ff04da)) (q (w 0x20a4291824f0aaa 0x16942d484cd0b66 0x1bb435587010dc2 0x1a8437e86e70d6a) (w 0x185449c86990d3a 0xb362ce858d087a 0xb321b1c2bf1235 0x222426642cd8932))))) (q (q (q (q (w 0x4c21ffc49b10e2 0xf5c05480c90092 0x1a6433d886308b2 0x1bc437e86e70d1e) (w 0x133435686ab0d5e 0x15dc44e43d7884e 0x126c0cb861d099e 0x16942bb84568903)) (q (w 0x1bf429886f70d32 0x133c35986ab0d6a 0xf5c3d4461d887a 0x1a862ca813b00d2) (w 0x1a82438c2bf10dd 0x62c38b8753122a 0x1fb430e8185032a 0x78421e849b0902))) (q (q (w 0x27c02283bb077a 0x12060b885d30b9e 0x1bc4350c6ad12f5 0x1f941988197120e) (w 0x174c2e78481101a 0x1d4521448182e2 0xcc436e8906913b 0x1b761de880d0fca)) (q (w 0x574129831b0689 0x4ea483c09702c2 0x1732046c08d0b2a 0x784121820b06f6) (w 0x50c0a0876686f7 0x1a41bd834502be 0x241c03c808d0132 0x78448a889d002a)))) (q (q (q (w 0xc244c5408d8ba6 0xd1602480690e9a 0x24c13882551475 0xd163a383450132) (w 0x6140f081f5011a 0x19c00a437b8346 0x5f4483c1310286 0xafc17e886f0192)) (q (w 0x9dc1c1820b0e2a 0x11448a83bd03ea 0x21ba48dc1e10776 0x3d438a82bf05fa) (w 0x1c2448d81830192 0x1054246837b0e16 0xf741f384110812 0xef40fa83c707d2))) (q (q (w 0x10f426580450776 0x6142e785d30dba 0x16b21bdc1ab0346 0x1b9c379891b8a62) (w 0x50c0be493d8d22 0x105444e801510da 0xdea436c4110812 0x27c0b884810a06)) (q (w 0x21b61dd886c86f7 0x1de4391889d878e 0x68c0d5837b0ebe 0x1141dd81e1030a) (w 0x12040b885cf013e 0x24f649e85ea86f7 0x1de43a384271101 0x1eda4a4c1b50382)))))) (q (q (q (q (q (w 0x1bc049842700d2 0x187c51781530612 0x1a4434a86e70d6a 0x10f42f580bd1102) (w 0x21b43bc406f8662 0xeec046461f8ebe 0x10542048411008a 0x2524037861f068a)) (q (w 0x10442048415091a 0xf1c1f483dd07ce 0xeec1de81e103ea 0x1b742658503008a) (w 0x5c42e785d30902 0x282a037c37b013e 0x1a3c223408d877a 0x187e35683458de2))) (q (q (w 0x1c8c214886d89aa 0xa3c1cf408d811a 0xdec037808c9293 0x173c2e986dd087a) (w 0x10f4436406f82e2 0x21c2046c7ed084e 0x1ea43e780c905fe 0x9dc0ff82070306)) (q (w 0x257422e437b83ea 0x241a436c59105de 0x165409a4871922a 0x5f443881490146) (w 0x82c15f886d0192 0x17341a483830f9e 0xf1c1f3841506f6 0x7d451c808d030a)))) (q (q (q (w 0x1141dd83bd03c2 0x27c36e843d0a06 0x174c03784810eda 0xf1a037c1710b9e) (w 0xeec037808d8822 0x10541e3406f808a 0x225a0a4c0450776 0x1b5c37a417d81ea)) (q (w 0x25842c1862f0b4e 0xdee2988331123e 0x282a240c0fd08d9 0x3f43b586dd832e) (w 0x21b623b846d1192 0x1f72483c4770901 0x244c09d486d90da 0xb9410580670ca6))) (q (q (w 0xd2413b80c911f2 0x17f405485cd08da 0x241c43682bf05fa 0xcc423b81e103ea) (w 0x65c21387788bfb 0x280a436c4cd099e 0x1ad437886f70d1e 0x131443686b30d5a)) (q (w 0xeec1de85fd091e 0x1a3e19885cf008a 0x282c054806711ad 0x82c236894111f2) (w 0x17f43f685cd04ee 0x173c2d781e1120e 0x27922fec4770ba6 0x133435786e70cf6))))) (q (q (q (q (w 0x1a3c24787ed084e 0x173c2e9806f0bfa 0x1141dd83bd02e2 0x1da2037c09f0a06) (w 0x1ef423b88c90dba 0x5c62e785d30f96 0x17f619b81a31099 0x11b4523848f0e9e)) (q (w 0x65c4fe468f81ee 0x1a3c3b4849f06b6 0x167402283bb03c2 0x167449784770f9a) (w 0x27c1de81710f9a 0x6d404c417180de 0xffc38980490ed2 0x10242138a451316))) (q (q (w 0x1f0c1dd83bd078e 0x81c3d287bb0606 0x7d4138827903fe 0x1f342e787cb008a) (w 0x5c43e1809f12c6 0x1c4a1ffc06f077a 0x6ac3b4874f113a 0x7840c281970346)) (q (w 0x2652347c0450776 0x1acc35a86dd8dee 0x258c2e687cc90db 0xef4347861d091e) (w 0x6b4438489d8f86 0x3243a788719172 0x1a641cd845d066e 0x1aac35a86fd0ce2)))) (q (q (q (w 0xa5421684d50d66 0x8d412d80908d33 0x1c4c0da82a700d2 0x82c0a485910d32) (w 0xd241c182470f76 0x126c3b4889d1472 0xffc347861d091e 0x258c3e685cf0f96)) (q (w 0x1141dd83bd03c2 0x27c21e87c90a06 0x1bc0b887c30a02 0x1f344ac87ca8293) (w 0x5243de85d30bba 0x1bc1de87c3087a 0x8643e1406f82e2 0x78410583bd12c6))) (q (q (w 0x6145054149808a 0x5243e68821090a 0x104426583bd03ea 0x1141dd83c7082a) (w 0x1fbc16687e48293 0x5261de81490f7a 0x24ec30a857d13c9 0x1bbc37886790d36)) (q (w 0x5c61de859d0b52 0x1f343b080bd13cd 0xef41a0817182e2 0xef40b842198642) (w 0x864123834302e3 0xe2a10cc3e90642 0xec41d5831d1322 0x57e48a81c302be))))))))) (q (q (q (q (q (q (q (q (w 0x10f449c814f0add 0x53e19d87c30f9a 0x1d3c3b082cd0eb1 0x8640af8171029e) (w 0x12342e282570292 0xf741f384110812 0x166c23b83c707d2 0xeec1de81e10416)) (q (w 0x132c2818501008a 0xf5a0a4c06f013e 0x15bc3e587a5030a 0x53e21e8499059a) (w 0x26a40afc1e90f5d 0xef40a787c302e3 0x5043dc414f88ee 0x53c3e682199042))) (q (q (w 0x10242e28257029f 0xf1c1f483dd0822 0xeec101859b08ee 0x27c2818501008a) (w 0x258c3de425b80de 0x15cc0a742cd859a 0xeec23b83c70812 0x11413b85c70b36)) (q (w 0x96c0a4827103fe 0x1404281809f00de 0x27e23c859a80df 0x2342e24149902e) (w 0x1140a483bb1262 0x52621e8a20811b 0x53e1ce860d05c9 0x166c2398149101d)))) (q (q (q (w 0x205c3ef87cd077a 0x23423081f50e8a 0x2894280850300de 0x23423087450fbe) (w 0x526280850300de 0x1ee43e68a291311 0x11843a281490406 0x14041de81f5011a)) (q (w 0x1ee2046c06f0a06 0x176c41081f506f6 0x1bc40b85df0fde 0x267c2d34149811a) (w 0x1ad4379869504b7 0x20ec325864f0dce 0x80c3ef85310176 0xcc42ed88210292))) (q (q (w 0x1bc40b85df0fde 0x1bcc2d64149811a 0xc76198864b0dce 0x23e4407843d10dd) (w 0x4ec09a80670192 0x2a405e8761038a 0x1f7c15f831d05b2 0xdec29887b90406)) (q (w 0xcc40a4874508f2 0xeec1de81e103ea 0x176c41085df0fde 0x1f34046806f102e) (w 0xbf418489f48293 0x177c3f781490f9a 0x526046806f102e 0x16b418ec999088d))))) (q (q (q (q (w 0x1f5c17e87c487af 0x1bc2e987e70406 0xf9e04681490ba2 0xf9c3d883090f89) (w 0x174403785d30fce 0x1f121f3c08d0292 0x20541f381f506f6 0x1bc2e987e70b9e)) (q (w 0xdee04681490ba2 0x1dd44388a490eb5 0xafc43780c901c6 0xffe21e81e103ea) (w 0x1af4314857909e5 0x1bcc37886e70caa 0x1bf435c44618dde 0x251c2798653090b))) (q (q (w 0x11842d385770afe 0x23243ba851306a6 0xffa230c3310a62 0x201c1e38411082a) (w 0xeec1de81f508c2 0x80c3eb83e7008a 0x20542ca837b0f62 0x174c3f387c50b9e)) (q (w 0x1bc04681490ba2 0x17342628806878f 0xbac3ba834901b6 0x169c2bb8629128e) (w 0x1bc437386550de6 0x1cf441d86490c96 0x14c419882bf078e 0x1ec410187d70f8a)))) (q (q (q (w 0x20543f383e706f6 0x5242e785d10ba6 0x1bc28181f5011a 0x12a41ad85b6811b) (w 0xdee07a82f68293 0x13d21e3c33b12f1 0xffe16d83e78b0e 0x19d437386510d7a)) (q (w 0x16a220ac6f90de6 0x2f443184619332 0xfdc2b6448d8676 0xb3c2d343f78ae6) (w 0x1aec37784fb0afb 0x3f447589168c1b 0x9e613c80868c3b 0x882314c3c308f5))) (q (q (w 0xc343dd464980b6 0x11a43e1464b860e 0x194e05a88628ca3 0xeac1d882ab1065) (w 0x121624286fa8d1f 0x16f234cca1d0241 0x167429f882d118a 0x12a42c680c90a1e)) (q (w 0x1ace17a87ba8b7b 0xc1c18685bd0692 0x1eec1b887cc8b7b 0xc342de86b30f7a) (w 0x24fc1ec45bd860e 0x1ef41b787ba8d73 0xc342de87690d66 0xbe43dd45bd860e)))))) (q (q (q (q (q (w 0x1a6634c844c8ddf 0x1bba438c187016a 0x16f6183830d0b7a 0x169c377c9050d79) (w 0x12cc234489d89f6 0x146c2cb85511173 0x1ef43e1837106da 0x1acc285850f0f92)) (q (w 0xc1c18685bd0f76 0x21c42c289ce8b7b 0x94c1a0824691af 0x1d3c0e583af0756) (w 0x1f2c298805b11ae 0x78410682070a36 0x235e2ce85df0f92 0x23e61d781cb068d))) (q (q (w 0x12d43b488d70f99 0x11a406482f10212 0x177c239846f0b36 0x16f418687bd0f86) (w 0xdc425a85c891af 0x241e43e882c920b 0x10f422d899710f9 0x1634254834310fb)) (q (w 0x1da43e6824701aa 0x1f241b7837106ce 0xd041a182469227 0x12a42e487cc922f) (w 0x151c3e5491f891e 0x1f342d585c70a62 0x1b9c2bb858d0de6 0x112c48f869110fa)))) (q (q (q (w 0xc842ef843d132e 0x3240f087c9122e 0x24be25d85c8923f 0x265c230c4610895) (w 0x24bc3e6859d087a 0x177c17b891f0ed2 0x1f2448b89130642 0x23e2489c30d03c2)) (q (w 0x8ec121827104ee 0x52a47cc5df1226 0x9540ad81610912 0x20a20a5c1cb0762) (w 0x20b434e86e70e02 0x1f3406a84a90b1a 0xd241b783710ed2 0x10f44cb869884ab))) (q (q (w 0x1da438980d500aa 0x6140e581bf03a6 0x177c47c82550756 0x22a43b6469d861a) (w 0x23e62ce84609153 0x22a606480d51151 0xc3446b869d0f79 0x2d447c45bd8b7a)) (q (w 0x244e0e583b091af 0xc1c18685bd0f75 0x177c48287c28b7b 0x247c34e82f4923f) (w 0xc3432587cd06e2 0x10c02282f8923f 0x24e620985509263 0x166c28d89950f95))))) (q (q (q (q (w 0x1acc12a87c308e6 0x166a12ac59d0bbe 0x14043e1893b88e6 0x177c2de864b0d3a) (w 0x1bcc12a469d861a 0x145c1ea867b0dce 0x192c34e83bd00b6 0x16f4183830d123e)) (q (w 0x16f637386d284ab 0x95618682550f79 0x192e3e782ff0f79 0x20aa34ec0fd08dd) (w 0xcec470491f8952 0xdb448b48e1817a 0x25aa49fc3af0762 0xab41508247122e))) (q (q (w 0x26642d54941927e 0x1af24aec44f12b3 0x1bbc27a49618dce 0x234646884f292d7) (w 0xeac1d882ad06e5 0x262e25b84e69313 0x139a4c8c0fd11f5 0x138a4cfc42f0966)) (q (w 0x1f324d4c4ad0912 0x21aa4e2c7df05fe 0x1a9441649cf8676 0x14fc1de850e8d4b) (w 0x15741e989e783ea 0x27ce02c842b043a 0x13a24fac59d0b49 0x1712478c4e711e2)))) (q (q (q (w 0x10d42ae88610a7e 0x27d44e288f10836 0x23843a889f30e2a 0x1b4437986930c9a) (w 0x1b9c36b862b0cf2 0x1aec35e86bf0de2 0x1f4c3ed897109f6 0x218617f81e90fba)) (q (w 0x10f4478c693088d 0x11a436a87c30dae 0x171429f84fd0aba 0x164435246d58a22) (w 0x1f0c3b4843d01c6 0x123c25a84bb13fb 0x21cc2b146d58daa 0x2714501c59d13ff))) (q (q (w 0x1b563dd85110daa 0x1b9c34886bd12a5 0x14c42ce85a50de6 0x23cc25a89fc8d23) (w 0x139c2478691138a 0x1eec29886d50836 0x14440e888610f96 0x11e42ef859b0a36)) (q (w 0x171c27f82f48d23 0x23e236ac37109ff 0x208c21e813b0152 0xc843e087c30f9a) (w 0x254e298889c90c3 0x27f6190859d03d2 0x2a436b869310c5 0x208c27d813b0d7e))))))) (q (q (q (q (q (q (w 0x201440781e90a62 0x163435249fd93fa 0x27f44068821087a 0x12a4246874693fb) (w 0x22fc2b14a0b8b3a 0x282c40685310c1a 0x290434a460d8b3a 0x218c0f488bf8a62)) (q (w 0x5643068821101e 0x106c047813b0152 0x27f424784e709c6 0x3bc07e82bd10c2) (w 0x94c0f082070192 0xeac1bd82f505ee 0x14440e8820d075e 0x166c34886d50a36))) (q (q (w 0x24fa047c5df08f2 0x1c943b081598556 0x1a4c32689f311c2 0x1b5c31586790da2) (w 0x13ec35d86bf0de2 0x207c0f48531048e 0x27d2306c8210f46 0x13ec35e86e70de6)) (q (w 0x21860f486bd8a62 0x206a0acc159048d 0x193447049fd90c2 0x233422748e18d26) (w 0x161c2c282dd1417 0x238436b86bf13a6 0x7a4430875f017a 0x140417c49d3841a)))) (q (q (q (w 0x274a280c0fd08de 0x5644e9c75f0676 0x1e7a510c9fd10c2 0x1bb44fa4a2590c2) (w 0x12a441486fb0dfa 0x7c03546fb8b1a 0x4e409a82f90072 0x274e43089d293eb)) (q (w 0xf941dd85510a1d 0x245c0a547fd8ffa 0x27f44e98915048e 0x3bc07c82f10ffa) (w 0x18345128a2113ea 0xd9c1b781d1041a 0x1b5428d851106da 0x177c2cd8691011e))) (q (q (w 0x14c437d460d88f2 0x1f2c3e187cd0ed2 0xd241b785010c1a 0x146c34886d5011e) (w 0x23e23c85df0b36 0x4ec09a80ef1045 0x1d4c38b80a9038a 0x1a4c47089f3089a)) (q (w 0x1b5c31586790da2 0x10f435d86bf0de2 0x7a43f2853109f6 0x166c28885010f7a) (w 0x18363c587e308f2 0x3bc411842b0e2d 0x1e2c3f1813b026a 0x1bee24687528d23))))) (q (q (q (q (w 0x14144988691122a 0x1f8c2b1855b0a7e 0x14c443985310f16 0x1a440e286fa8d23) (w 0x17443f7859d08f2 0x164e047860d0b26 0x2384306c6d70d7d 0x18743a984fb0d23)) (q (w 0x1f9407e846f1262 0x1e2c3f184790b26 0x23c265853103d2 0x4e400f81348b27) (w 0x1bee28d859a8c3b 0x164c3de47fd8bb6 0x11e43fe87ed0a2a 0x23e047864b011e))) (q (q (w 0x158c2c9c5bd0cf5 0x16f602c842b07b2 0x19ec27d821507b1 0x1b4c37886e70d76) (w 0xdca10ac5630da2 0x192e1d583b10556 0x1b543a188610e89 0x1ccc2ef85110a36)) (q (w 0x23c233dc73105fe 0x13ec35dc6bf0dae 0x145c0f486e78a62 0xdb4156824690c3) (w 0x21ce1d583b106ce 0x23c60fa83bd0a15 0x18bc33e821d07aa 0x1c1c47080590dae)))) (q (q (q (w 0x21cc0e581d30e4e 0x145c21e88610e86 0x19ec2cd84730e76 0x177c3a0872d03d2) (w 0x18be39882ff0e66 0x1ad42c3864f05b9 0x111c35f869512d2 0x7a447080bd0dae)) (q (w 0x218610382f48cfb 0x72c49f89170742 0x1cec21e867d0e4e 0x1cb433d859b08e6) (w 0xbfc39985df0e82 0x1cd431783210e62 0x91a317c255011e 0x51418f467b86ce))) (q (q (w 0xc7e462882c828b 0x247a4e9c37105e9 0x164407184a9063e 0x247e01d850a863f) (w 0xf624f9c6ff0b69 0x9d42e349f58856 0x288641983af13fb 0xf622fac5f50001)) (q (w 0xd241d54a2580b2 0xbe2517c3211453 0x38c3bc4a318412 0x20c0c14a398fba) (w 0x60e2c681488107 0x21aa51dc5470b8d 0xe0446c4a4186b6 0x291629f85c691b3)))))) (q (q (q (q (q (w 0x45a523c4b508d9 0x1c8a525c0050006 0x2902526c291051e 0x19d43394a4f866e) (w 0x2946382839b0ce7 0x116a529c42b0ac5 0x16742548149118a 0x16742d448c58b1a)) (q (w 0x1c1c149874294ab 0x454005811094af 0x6fc1b983ae8223 0x22fe45f844c822b) (w 0x524c8c2e11321 0x296609c861d0072 0xd1e11d8243068d 0xe6a483c43d120d))) (q (q (w 0x1f2a52dc5311402 0x13fc1a48a5b0ffa 0xcdc1478a410f9a 0x1ef43b4874f0e26) (w 0x1ff43f64a5d8b36 0xc2404787170526 0x7140dc818514ba 0x297623c81d1039e)) (q (w 0x1c5c52fc2930fd9 0x522530c309011e 0x16341ad859d14a2 0x1f34526833714a3) (w 0x29843de87690e9e 0x74452e85d10bb6 0x6140dc81c5039e 0x12e40438a4294bb)))) (q (q (q (w 0x13fc46c838100ee 0x106c3e6871309ce 0x14c410a88c50b7a 0x1da43fe87cb0522) (w 0x32407a80f911fa 0x1f042cd851114ba 0x1de23c843d0f92 0x21e34a85ff0b59)) (q (w 0x1d3c2988863066e 0xe43fe89150f96 0x4d409c82f90152 0x29743de87c100ee) (w 0xcec33e407788f2 0x31427fc7530703 0x17fe21e80630276 0xbe401c891509fd))) (q (q (w 0x17fc47e81350272 0x1ff43f682930e2e 0xc2404787e3087a 0x1de23c8a5d00ee) (w 0xd243e6886b0ed1 0xc841d7836f06e2 0xe3404782810762 0x1ff227fca5d00ee)) (q (w 0x19f43af45ff88f2 0xec4190881b127e 0x16744a94695887a 0x207a46cc76110d7) (w 0x19f446c893f10d6 0x144421e85ff0d2a 0xdc410884790b36 0xa041d88321075e))))) (q (q (q (q (w 0x297403b838d011e 0x19d4311407789fe 0x188e485882889ff 0x2a43b480f50269) (w 0x10f419b88f91482 0x3d446287688cfb 0x14c410a46958192 0x208c389842b0a32)) (q (w 0x1a5409a81390186 0x1f2c148867d0e9e 0x11e43de87c10f9a 0x176c2e885df14ba) (w 0x20c210ac43d00ee 0xc2404787ed0422 0x1dc2ed85df042a 0x856280859a80ef))) (q (q (w 0x11e4236467d88f2 0xcdc52d469581fa 0x2964061874f0312 0x1da409a835b05f2) (w 0x1a5414884b709b6 0x17442ed87cd0f96 0x1f043e180fd0cfa 0x236603b84790f7a)) (q (w 0x30c3a9833b12a5 0x167414987171046 0x1fbc3f681350272 0x85c2e885db09b6) (w 0x3f433e86950422 0xc2451f808f0fc6 0x1dc23c820d11b2 0x203c435880c8d2b)))) (q (q (q (w 0xec41b883210bfe 0xa041088217075e 0x7442ef808f0cfa 0x1de03b8695071a) (w 0x1f2c108843d0dcd 0x23c23c82170ffa 0x19f603b87bb0606 0x11a434ac4fd0b89)) (q (w 0x21ac4e284b50dcf 0x19f43e185ff0f96 0x177c1d8859b0642 0x1ef41408211042e) (w 0x1eec181808f11ce 0x19f603b84790996 0x20cc47083430ea1 0x21ac35f89c50dae))) (q (q (w 0x17fc3ee897109f6 0x177c1d783b10642 0xa04108821703a2 0xbfc04787cf0fb6) (w 0x1de03b867d0612 0x1dc398830f04a9 0x72c1c08726811f 0xc341848735087a)) (q (w 0x1ca212ac077011e 0xdbc3938745139e 0xebc49f834906e2 0x18bc140874104aa) (w 0x1cd42ef82ff0e66 0x23c03b830d0612 0x74c3fe8a5684ab 0x1ff443587428cfb)))))))) (q (q (q (q (q (q (q (w 0x1d1433e83b10642 0x95439d8473120a 0x177c1408211042e 0xbfc39a862f0e66) (w 0x1dc0478309061a 0x17fc435879e80ef 0x274c1d887a30642 0x177c1408211042e)) (q (w 0x18bc396878703a2 0xc2418682ff0f16 0x1de03b81e10f06 0x1722047c59d0291) (w 0x160c17481498692 0x23c1ad88da842f 0x18be254882884ab 0x9e220cc41910a5))) (q (q (w 0x784105403d807a 0x9e629685508417 0x24e20f9c1df03e5 0x7640fe45518a5a) (w 0xb260ed82c883fb 0x20ea2a2c5250a89 0x1e8c47f467d8602 0x208e2c788b08d7f)) (q (w 0x23a22fc0e308bd 0x1634317408f8b1a 0x20ee2c7885c8c5f 0x22a2429c3011429) (w 0x2f41e3485d81b6 0x192e0dd864a878f 0x211a435c51310d5 0x163c49448478602)))) (q (q (q (w 0x16f614985bc9153 0x952458c51312a5 0x15dc10b42558b1a 0x52e11e814a842f) (w 0x20acc1c702b1 0x17a4000423d8be6 0x62f880008bd3 0x8e201ac6030069)) (q (w 0x18dc11c45f18c6a 0x8e631d82388be7 0xc5a164c6450591 0x1a0c1ed43178cc6) (w 0x18d634383da8c07 0xfca1edc68907b5 0x1b7c2c543f38d16 0x18ee371858a8c6f))) (q (q (w 0xd22c5c6e10b15 0x1bf418b40358dfa 0x18de3788636862f 0x18621f9c6d707e5) (w 0x19d431046198d6a 0x17c637485f08c43 0x17ca2f4c6eb0bd1 0x1bac30145f38dd6)) (q (w 0x1916372865c8c07 0x8e2000c6c90001 0x1aa430342398d92 0x8f6354823c8c0f) (w 0x182231ac6a90c69 0x19a433046098cd2 0xf961f280148cbb 0x52330c7fb0029))))) (q (q (q (q (w 0xeec00a43b38766 0xf7e1ef80148777 0x521f5c3eb0029 0x1f8c00a46638f5a) (w 0x19d640280148cd3 0x52341c8010029 0x1f4c00a46878fe6 0x1a2e39c80148d13)) (q (w 0x52354c7f70029 0x1c6c00a46b58f82 0x563ab80148d93 0xfba009c01307dd) (w 0x3c1f740098012 0xfbe3cd8660801f 0x198a1d9c78f0765 0x1e2c33446618efe))) (q (q (w 0x19a63d186748cc7 0x1a1a33ac79f0d05 0x1e1c34446838f26 0x1a26396868a8d0f) (w 0x1ad2345c7970d51 0x1c3c36446a98f06 0x563a580148d6b 0x52a2dec5190b79)) (q (w 0x7a41ff414b8686 0x3e4077866287ff 0x1b5e0f484fa8d93 0x1b7e0f488c705ad) (w 0xb0e16182c10bf5 0x17ee46588390dbd 0x27744b083e705ad 0x14c42d386f90de6)))) (q (q (q (w 0xba21f3c1e90a2a 0x1b8638286df939a 0x1b8e25784b9001d 0x1b9614a853114a5) (w 0x116422283c11369 0xcdc3a7444588b6 0x3bc33046e98662 0x3bc35446eb81f2)) (q (w 0x80c28346f181f2 0x193430684f48dfb 0xf9c16b870f8afe 0x1c6e29881e90a2a) (w 0xb5a39cc375075d 0xaac33d475791ba 0x19ee1d883ab053e 0xf9e1f385830e35))) (q (q (w 0xe7a38dc84b0b59 0x15fc2d247ad9402 0x1f0641c884b09ea 0x1f4e220843f1259) (w 0xf623f1c0b508a1 0x2d447147f3884e 0x1fee50e84508fef 0x201605a88018252)) (q (w 0x25e22f6c5ed07b1 0xa7c12348c793c2 0xd241d342ab8556 0x236e24988ee91b3) (w 0x107e20f842507b5 0xe7a24ac495099d 0x186c36d48dd8522 0x23f608080a691df)))))) (q (q (q (q (q (w 0x3ae07580010c1d 0x133a47fc41f09a9 0x124c46d89059116 0xb1e16382e891b7) (w 0xdbc17b490b819a 0x24a624984ce922b 0x24b63ef83770ed5 0x24b41b783710ef5)) (q (w 0x2b40658122925b 0x219c41a844a8197 0x24e635686ab1132 0x24a447f4953899e) (w 0x1c5c0d787529253 0x273e2c983d892f3 0x1572055c0ab0479 0x4c331455d91de))) (q (q (w 0x26a477c009001e 0x160c17349e180ea 0x285602d83d89403 0x49a51fc42509a9) (w 0x13d2521c04b01a2 0x49a529c1d703ba 0x6c43854a5980b6 0x219c42d470b838e)) (q (w 0x216e35b86ab139a 0xee452dc53109e5 0x29862ce8a2694bb 0x199a19fc665067d) (w 0x8e618a83650472 0x16a21b2c5290b49 0xcae19586658b42 0x199e13182650b69)))) (q (q (q (w 0x199a531c3b7088d 0x280613182611402 0xa64320c5f10c81 0x13d629384f48533) (w 0xd92131c26305cd 0x75c10f43658a46 0x92c2d64a6583b2 0x299e29c89548497)) (q (w 0x4a2332c3270cc9 0x1842028c0510172 0x26d43214035806a 0x29a62a385728c87) (w 0x29ae29485250b65 0xe6227ac52309e9 0x27dc2d34a6d869e 0xc9c1a6839893ef))) (q (q (w 0x92e126824a94df 0x9360948a1f0445 0x1512477c7eb11dd 0xd5c1ce46c78d8e) (w 0x148c29384f294e3 0x275629f89d494e7 0x29b253ac6cd0a89 0xa2431e4a6d864e)) (q (w 0x3c3414a778506 0x29e640580130012 0x111a492c92507b1 0x15dc2dc443f887e) (w 0xe7445985b98b76 0x29ee30d80508b77 0x219c17485831045 0x20cc2e44a7d9086))))) (q (q (q (q (w 0x285c1ec4a7f8bae 0x20cc2e346178c2e 0x13ca2ebc5d7055a 0x249c42446ef8dde) (w 0x246648c8a549503 0x2a0e2e785470b89 0x290c06580511369 0xcd429d889c9487)) (q (w 0x16744264a8583ce 0x25ce19b8972950f 0x18d24c1c9830731 0xb92544c49d0926) (w 0x1a12422c127108a 0x13da545c49d0926 0x75c0ee8a65141a 0x2a362c785b494cb))) (q (q (w 0x163c42188671221 0x200c262876e9223 0x88450f8126951f 0xab41508246943f) (w 0x4a441284d29523 0x249649284cc9527 0x13ca54ac53112a9 0x3c33a4a979072)) (q (w 0xba254cc81b0026 0x29f254dc66b1086 0x28242684a7d8b1e 0x163c42d4a098ac6) (w 0x29f61aa8a7c90b7 0x142c282827b0415 0x226e44d8450953b 0xb9252fc28f14bd)))) (q (q (q (w 0x11242674a9f9086 0x2a8643385b48893 0x16ca551c8a1099d 0x16ca445c4cf1116) (w 0xdf42e34aa58b3a 0x15cc15782a3048e 0x2a9e069877286fb 0x13ca1e4c3c9024d)) (q (w 0xef42344aa98a72 0x226429c882e9557 0x190414b482f9096 0x7d414082328c83) (w 0x184c0914aad8092 0x2ac625e8468955f 0x2ace069835305c9 0x16bc282808d0a0d))) (q (q (w 0x2ade19885a6956b 0x10c20884670bed 0x1a9621e86a49573 0x1bfa55dc5471445) (w 0x212c5134abd8c6e 0x174452787b8957f 0xe1c12183889583 0x31c005806a870f)) (q (w 0x2e30e81350272 0xe2634f8a070ab1 0x146c50386e50f6d 0x2f428888630d26) (w 0x2b0c28087ae9587 0x166c3d282fd0f4e 0x1c440e2874d08f2 0x2b0e0e887a9039e))))))) (q (q (q (q (w 0xa541cd8abf0cd9 0x1ee43db859d06b6 0x2b0c562c5d10bb6 0x1d3438887a9066e) (w 0x7140e781d10ece 0x113a561c1850372 0x22ac4b0895192a2 0x14c4563c5ad0de6)) (q (w 0x2a43fe87b70a26 0xcc423c86eb026a 0x273c3724ac98f4a 0x1ff43db49cf8856) (w 0x2b142cd8511139e 0x12403187110326 0x14c44fb4ac588f2 0x1ff430686f70f6e))) (q (q (w 0x166c34988e50a22 0x3143a68ac110c6 0x1d9c562813b0152 0x187407e80f50f5e) (w 0xbf419887a71592 0x2b0656184790f4a 0x13cc27d857f0af9 0x1a4c472860d0dee)) (q (w 0x10f4562c44d0afb 0x15fc2c2895c9593 0x239437a825a92bb 0x96e27986c10c1a) (w 0x3143a6833b158d 0x2b243d780fb0cc2 0x4e405480a10f4a 0x14c456184790276)))) (w 0x23942274acb8f6e 0x13cc2c088d2959b 0x469c95d0b56 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(5,65288193085860454398607504),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(26,84929621543246900267909127),(30,113260906135695),(35,7305671843998910709895),(40,10330428905398617710597),(54,756695457309204614),(55,13356032097),(59,15099961385),(65,67102393539577835217404049),(67,22885007420),(70,13356032126),(71,1720444882482896927),(79,140753059455129),(85,1002751380351690879196421210116),(101,10330428900450748276755),(115,118476722705714804257079302),(117,1744450650320982405170890815881220),(136,963870386419859607),(138,633896030576466281221019943071),(142,3449113),(160,7583735849),(162,855787295844065437),(164,140754602934335),(165,633893309312690445698806743186),(167,160950945523586523114898718742),(172,5192876272810746995954826945470609),(175,963862685005815845),(184,1080981569588084789),(190,140200014766233),(191,67102393593621030745907350),(193,14093884496542821785631),(249,11544076420),(254,1324083581899038726),(256,100616656568455),(261,819750800968704134),(266,1153040266292551833),(267,767600205018230451037509443606),(268,1144046258022760501),(284,2555846072693576652367855465283614),(286,14942159955973048942596),(293,25501769773),(294,2109509262572796317218077564633096),(298,38386604798998067085049887),(299,77380144857965164930662604),(301,486445940937818132),(305,767558489734897463724165423142),(316,1144046262788145326),(332,2271892338242268744948661323317264),(341,8633945523490613641361),(353,2150098842092411620113824656441348),(355,93696104730989123407626259),(356,14905230450026009223186),(357,2531348),(358,864760953953771590),(370,11437260579666835849238),(374,519972560624373217060127971893758233247778),(377,1148518521434792086),(395,124826092160020613624643610),(398,3121234),(399,69824827285535),(405,25501851677),(415,117268165960611931365933084),(418,3416146),(419,12685009052),(433,4685765759488022192166),(434,3113067),(441,8633945526239057166495),(445,104465886863513),(446,42540468476325277764821471385024192657),(448,45083533844509),(450,5152281742740121736583994464714894),(451,1144019871287656606),(452,12654975401803033411664),(456,11437553318590417379366),(473,80273342496835),(477,896305396087570564),(483,67073967824925),(484,84627796065350345193365526),(491,7248429116),(493,15053020595190753755202),(495,923326993851793540),(498,932334193106534532),(499,508939747000229929),(501,986377388634980484),(503,80273342496875),(505,1914089220629700620),(507,9445818464106941358256),(511,881506399244266207247021187092),(522,115154169283418501283086356),(524,131401304367238),(527,123314603042287727034376258),(543,2785371),(546,8052963399303364416781961557884932),(548,436900846404632596),(556,1540282755446259734),(559,93694961046367352297668639),(560,67075712712724),(576,999917878961954969),(578,3137893),(582,67076048199709),(586,1585320401255530527),(611,277332120402534598015944507438),(634,195720251244580),(639,3547423),(640,1049457474863030425),(670,77380144857965164930400428),(674,1648379043718479918),(680,1144046262788087982),(686,84931208287543697500405808),(695,4685909891720340357152),(702,1535786853541027893),(709,15790962431127678763058),(713,3023177),(732,1720444884026638398),(733,314470018906806646048475709472),(734,62129655062545),(747,77077913403061505019486370),(754,14351864145614343290884),(755,2810165),(756,14499438098204019703812),(757,186922480082973),(758,468427692929449992),(759,3025518247261363159060),(760,14352044302795457003554),(761,14499618255385133416482),(762,15089733908562725355524),(763,117661570228358),(764,1878034033720860692),(765,15385052964824119943209),(766,549492487161913373),(767,16175079577),(768,11843318661460032880688),(769,14499618272979467206722),(770,4340826882620845479346713819234342),(771,3318029),(772,3350797),(774,3481957),(778,1540300898059345990),(779,154488363679752),(780,3514649),(781,3547417),(782,972865490711134341),(783,2891858),(784,3547421),(785,38387896309802597393875004),(788,1008925627435770008),(790,3449129),(791,1720444882482872351),(793,3547433),(794,14942340130748496445506),(795,15385134061506068627506),(796,14610298719827390726178),(797,15938536383717355175986),(798,14905446625006743552034),(799,15089914065743839068194),(800,2271892336428547960621492127154192),(801,11252811141231138619396),(802,3252537),(804,89464347826477860678582297),(805,77379886400860856299806865),(808,999917877820309556),(809,186922815430681),(811,3449143),(813,549501284194721886),(814,3350841),(816,756685010740740136),(817,864771401797632064),(818,25501900859),(819,14093884496544902029359),(820,1143994578694602878),(825,3547457),(826,1080944183911415920),(829,633896029395852146353091379345),(830,1387141674270367769),(831,84626873593025476285349905),(833,963850593599782998),(834,14610298737421724516418),(835,819735405523927094),(836,684627416702812184),(837,1008886589873487968),(839,633902377769060657947357741201),(840,196266382622749),(842,1153061707977572551),(844,3025410157021814226952),(846,972895730301067417),(848,228706002673696),(850,64877494984726),(852,80273342496820),(857,104464745152564),(858,657604719426961424),(860,187473712513032),(861,2924626),(862,69826572517412),(863,9371635123209427206198),(867,1783487032539594798),(868,7084373967159050666048),(874,1153061707977334967),(875,1603340847951552553),(878,28723593329),(879,130870573684138970530070550),(880,115759000938956105846243350),(881,9408893443614701092999),(882,1657386792259166225),(883,9445881511752274477271),(884,10469515325),(885,6752265019837868179496),(887,209464213700706),(888,824242854582845492),(893,17181843672),(894,130857454461097),(901,869283249304879120),(903,1391679912071200804),(909,27985281084),(924,9445881489758954578080),(939,160950341060667709701239373856),(946,711649014467035166),(952,689133764974657566),(982,3984789486886149554208),(992,229255423000612),(1001,262468376417292007190525165572),(1009,22817251353),(1017,1477242807164608520),(1019,436893146467770393),(1021,2301972),(1022,16175079640),(1024,252219172996677640),(1026,252219173265154056),(1041,14093884496543291547703),(1042,2892057),(1043,29319919365771333220900886),(1044,1720444884563509310),(1045,1720444882952577055),(1046,1540295950055694358),(1047,3416141),(1048,925732),(1049,9408893426020367302818),(1050,1720444882952806462),(1051,77077323026176458423279776),(1052,3416421),(1053,103670074928321627548999702),(1054,1148536666665377990),(1055,3383639),(1056,2810185),(1057,3383607),(1058,153521491862174761383691993096),(1059,35665599322623819349434390),(1060,1720444883153903647),(1061,3416445),(1062,549492487161872416),(1063,549498534677430352),(1064,549498534677430304),(1065,4685720721840937361433),(1066,84628017358724685541613588),(1067,544759509646406076895413289100),(1068,2810137),(1069,106692389477358200485765142),(1070,7084117225690567483415),(1071,1540282755446104086),(1072,12752183471),(1073,22817726484),(1074,999917878961758361),(1075,3383679),(1076,3137917),(1077,69826572156964),(1078,23690428529),(1079,215426352397754669868924583958),(1080,3025405655621411454984),(1081,633898146528692006746655572128),(1082,4501514521223411597392),(1083,93089501971846011145134105),(1084,7969862721992052097160),(1085,2810197),(1086,5755915627436295004182),(1087,3121473),(1088,3579060207451256389661),(1089,869283249036984350),(1090,65287639638491247896166430),(1091,77076142159802075190575246),(1092,2892119),(1093,38387896309803697107091488),(1094,15237560108916392214578),(1095,3121461),(1096,1153061707239137439),(1097,1153061706769375391),(1098,195720049745956),(1099,140200014766230),(1100,3416405),(1101,2891796),(1102,549498535146913828),(1103,127556637876393),(1104,3514721),(1105,176478126473248),(1106,2629941),(1107,1932097572764778528),(1108,314473645684251975838515740710),(1109,3449173),(1110,1013428677843869846),(1111,14093884494345342271571),(1112,67077793087524),(1113,3137857),(1114,7121168378863580069916),(1115,70729281728435107755532450),(1116,1013428677844263110),(1117,118761685434463),(1118,160950945671164982053786910752),(1119,508963938000732180),(1120,2150158270771006118241827568320546),(1121,9445881489758954447001),(1122,4685864852974146412566),(1123,32989107363860),(1124,1148536666664984729),(1125,3416373),(1126,2793781),(1127,3025518258807913086996),(1128,187473981145186),(1129,1711427239008501780),(1130,468428242819514388),(1131,572002236679561241),(1132,869298093987987519),(1133,4686004472810677190688),(1134,96718234826097957221507104),(1135,22817431572),(1136,233100022153245),(1137,53331682918420),(1138,3514709),(1139,725163659089150004),(1140,8892375584755768656008),(1141,725165861937872960),(1142,725165861937872926),(1143,981897982156210240),(1144,15569838119),(1145,77380661308242536426627225),(1146,1044931881915711623),(1147,9445818439365110866080),(1148,69824491782164),(1149,10939973686),(1150,968361341395042451),(1151,1010265461698437987236273733664),(1152,314456417236916848212670988320),(1153,4501275800752655581204),(1154,210562987048992),(1155,531476438914875412),(1156,15348200035464847687728),(1157,93696104730989123407650835),(1158,38385793119740826197835814),(1159,3121495),(1160,1022576859312777525464700076057),(1161,9445746381770938777757),(1162,106115154305174),(1163,8633945525139679756445),(1164,4685765762786892644384),(1165,25502294076),(1166,2793769),(1167,127554490015879),(1168,7969714102104837128325),(1169,3449161),(1170,468427693869367304),(1171,3137847),(1172,1010265462214978351445804859424),(1173,684626310949175305),(1174,869299739899117598),(1175,1153061707440439455),(1176,13356163207),(1177,27985395772),(1178,549492486222348320),(1179,11363464596172743024676),(1180,1589840493758890004),(1181,140753059455191),(1182,508951841896570909),(1183,633896029395829624506663829661),(1184,633898146528692003996467200157),(1185,28253503508),(1186,93696104730989123407880230),(1187,93696104744503220824875046),(1188,96716463916146682937737233),(1189,1603338648525643817),(1190,13023973340269748404286),(1191,1585329197751713824),(1192,1603468391569227796),(1193,4685909895567288565780),(1194,27985281128),(1195,27649851452),(1196,187474920702012),(1197,3514711),(1198,59380272168980),(1199,89464347826480609927438374),(1200,3449189),(1201,572010484829044801),(1202,1540282755446259767),(1203,195719646748708),(1204,195719646847017),(1205,1715930838636183588),(1206,29319919406308679548862496),(1207,3448883),(1208,131953610039350),(1209,4501298322049528496157),(1210,11400380605617169432608),(1211,160950945671164982053786877972),(1212,7084274891259944075280),(1213,193521630584864),(1214,1585329197751476249),(1215,193528073035808),(1216,4685765761687112572960),(1217,36876222287734175758221344),(1218,1157564750667579456),(1219,3514697),(1220,633898146528692006745246269599),(1221,77379554463065167451390111),(1222,14020074997303654973489),(1223,77379886400854259230040221),(1224,118209782243481),(1225,11363446580124630458388),(1226,25502367857),(1227,10469187605),(1228,3121493),(1229,118761684983831),(1230,3121172),(1231,77380144799408473029337248),(1232,208930026782740),(1233,20737130516),(1234,22885122161),(1235,3514388),(1236,77379554476576516559077533),(1237,4362510361),(1238,67077793267732),(1239,25568911385),(1240,9445602264933595340957),(1241,22817447961),(1242,14647012050793696116740),(1243,1153049062989807768),(1244,1153049062318211169),(1245,8633913990596103823522),(1246,9445602263833278390417),(1247,9445818439364976550033),(1248,114909770424340),(1249,180324604911641),(1250,1144014369366417449),(1251,11275149364),(1252,2785429),(1253,79171347423284),(1254,3547447),(1255,508963936859725832),(1256,141294559559732),(1257,140200686051494),(1258,14094388937636923261046),(1259,1157517470526341160),(1260,12101573072442370629657),(1261,1387138925356941337),(1262,3547445),(1263,4501442454829589061661),(1264,62870636594536924620849285),(1265,105564390883353),(1266,180327490912326),(1267,7449665575),(1268,1477242807164608582),(1269,180327491051590),(1270,67077457723412),(1271,7986839572),(1272,27649736724),(1273,15348263093557152038974),(1274,1477242807163953160),(1275,1711563578719141948),(1276,10330901791605359017992),(1277,549498535147077702),(1278,1153061705091522735),(1279,4501514520123631337520),(1280,945879886451055114052243431471),(1281,4685981960860726853680),(1282,3416124),(1283,3481969),(1284,279807093712985205292776423456),(1285,20737310740),(1286,2924841),(1287,100059920670745),(1288,105565330546713),(1289,15975132598552018321433),(1290,1477237857751212057),(1291,3481929),(1292,2695449),(1293,92368640614409),(1294,2793753),(1295,2109509262572796326225276819390472),(1296,633902377769060650801203265696),(1297,1153061708312879287),(1298,1477237857751212049),(1299,208915397484604),(1300,1153027620096704575),(1301,10920724722354997215240),(1302,25501859891),(1303,1153027618216861757),(1304,12282151047),(1305,7969709598505209872532),(1306,29319919505397767626555414),(1307,9371909852130196578344),(1308,8855256897381701705751),(1309,140754603090110),(1310,864782941971464232),(1311,1585329197751574560),(1312,572004985794428959),(1313,8052809879021055214904917690146841),(1314,140754602672239),(1315,1148541614534877334),(1316,30789882757149),(1317,963870386419851397),(1318,1080943079768596521),(1319,572004985794191389),(1320,38386604799000266108305439),(1321,195720318353443),(1322,25502408764),(1323,8855121781692070961176),(1324,10330428905398617710614),(1325,195720653897826),(1326,195720653897795),(1327,1080969466973855761),(1328,208915733028924),(1329,2785347),(1330,468405150323859464),(1331,27985248333),(1332,9445881516150992011440),(1333,1720444884563615838),(1334,11806488200064876871712),(1335,11806208973589243494431),(1336,96716463898127886784397343),(1337,23891632232),(1338,1837530228068040750),(1339,122105418783587037975224354),(1340,981902380337037398),(1341,15975132591953740505093),(1342,124826276771579287373799446),(1343,77077913385040509440196770),(1344,1400689309610598431),(1345,17114734814),(1346,549496333506289705),(1347,572010485298724896),(1348,122408425186410819356295234),(1349,119688342092277903713206338),(1350,14093884496544365264951),(1351,1004420922859872286),(1352,8892384591956164354210),(1353,240188780329855988082560630792),(1354,27985322088),(1355,229255423000674),(1356,8855419053362740494448),(1357,97020650734929353638297622),(1358,1044943977416294534),(1359,15237289858851003482134),(1360,15237582629114894729278),(1361,235851754487840),(1362,1720444884563640414),(1363,7895918079571503816727),(1364,195720049868877),(1365,122060287959111),(1366,1044928025571155977),(1367,15347943288499343638548),(1368,1148538315999994054),(1369,93694149349095161534341145),(1370,17114710248),(1371,1711434935858372661),(1372,14966907031),(1373,1153061708514205879),(1374,14130755464493819117618),(1375,229256362598460),(1376,8301791522023698538536),(1377,8301791526427650629672),(1378,3984965139366312058900),(1379,59380607713300),(1380,3984965142115091128340),(1381,594279227133130989125824356392),(1382,28790374420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562868,get4 s1562868 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562868 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b3e23c85df0b35 0x2b4627d82cf0f49 0x2b2c569c511159d 0x1ea2565cac10f52) (w 0x175a56acac115a6 0x17fc56545d78a8e 0xb7427785aa9597 0x23944ee888d0dee)) (q (w 0x2b5e22686970d1a 0x2b2416882d310d5 0x1e943fe87b70a62 0x2b445134ad988f2) (w 0x2b4629888391096 0x2b6e23a80f71159 0x1e9c56886ff1055 0x16743fe85010f6e))) (q (q (w 0x2b6c3b38acf08ea 0x2b643d78ac10f52 0x1ff4031843a95a3 0xfd420480f10cc2) (w 0x11a4273846d0086 0x2b4256ec47509c6 0x2b0c2ef8add091e 0x1ebc5658ac10f52)) (q (w 0xe448f4ad195b2 0x1ea45698ad0923f 0xb4c3e04ad19582 0x10ac1ec8ac90cf2) (w 0x1dfc3da868f0e22 0x1d32169c5310bb2 0x245c56487c1817a 0x1ed42e3854f1593)))) (q (q (q (w 0x2b22569c5d90efe 0x14c41698ad306ea 0x1ff43bf87b50f6e 0x12456184790f4a) (w 0x2b5456087a91596 0x2b72169cad10f72 0x176416987af096a 0x1ea45618ad10f72)) (q (w 0x16b2169cacb1582 0x2b0619885310dde 0x2b0e267888908b5 0x123c24d84810f5d) (w 0x127c2ce89de9593 0x167449986fe93bf 0x2b2e19d88291267 0x28dc24d817d0ecd))) (q (q (w 0x18c09d4ad18f5e 0x6543a68711018a 0x1bac07a87670316 0x2b5617b8ad3830a) (w 0x2b662e986d50b35 0x1ebc21e858d1585 0xbdc56480c901fa 0x1ee456a837b0ece)) (q (w 0x2b5616987b115b2 0x167442682d112a5 0x5640ca871095bb 0x1ed44ef874d15ba) (w 0xd9c1b683490efe 0x1ec41b78767093e 0x2b541b887b905a6 0x2b7e061866082b3))))) (q (q (q (q (w 0x4d430e871100ba 0x1d3456981950272 0x127c1a489df15ba 0xb4c3d8836f0ece) (w 0x5641d283710f72 0xcc44d0415995aa 0x133c356884b1132 0xb4450243a5832e)) (q (w 0x65c26786ad074a 0x5643d482d30f62 0x268603782f8874b 0xb4c3d88ac90749) (w 0x2b26037846e874b 0x2b4e07a82f901ea 0x1ee256ac0f505f1 0x225c0d1834912a6))) (q (q (w 0x1984061874d06f6 0x4e409a80390152 0xe607a8ad10c3a 0x220244bc5cf0b35) (w 0x6d43a687110852 0x2b5401c8185035a 0xe943b38ad30f5e 0xb4c3d881590f52)) (q (w 0x5662e988908073 0x1d321d2c48f146e 0xc8448b87b7127a 0x171c1d582750ace) (w 0x174c1bb859b075e 0x159e21e877f0f6a 0x219c22d82e30b6d 0x112a171c591107e)))) (q (q (q (w 0x1bb434685a905a2 0x1ee421e859d05c6 0x6dc1d2856705c7 0xb4c3d882fd0f52) (w 0xe9601c87a70f5e 0x1d9c071849b0d49 0x1ec43d78591074a 0xe9601c87a705a6)) (q (w 0x1c44140842d0ac5 0x1dfc3da868f0762 0xd0c51089168acf 0x1b6421688a69103) (w 0x14c4373848f0ace 0x1dfc34787110a22 0x65454887b70f6a 0x1a3c1d8836b0e22))) (q (q (w 0x23243b388810756 0x159e0e1877f0f6a 0x4d4237803b15bd 0x70c07b88790c3a) (w 0x1c4421484cc8db3 0xc843db83b1056e 0x22842d285a90a62 0x212437f87031096)) (q (w 0x167436c8767093e 0x166c0e185670f72 0x107c30480728acf 0x123c268842d084a) (w 0x7b409f87b90dce 0x54c0a8884903de 0x188443388a105ba 0x1be437686f713ba)))))) (q (q (q (q (q (w 0x146c3db85310b5a 0xafc3d987ab0316 0xeba039c33b017a 0x28c005817b0116) (w 0x21e430e8135018e 0x163c5658349036e 0x232423687b9091e 0x1d34039876701ee)) (q (w 0x27aa005c59b0ace 0x1d9c07b846f077a 0x1bcc43389231092 0x1edc19d85a90dda) (w 0x174c3dc859d0bba 0x275c2d240738016 0x1d9c42486ff1096 0x1674039874d0db2))) (q (q (w 0xe9400585d30f72 0xe43d382fd0f52 0x4e2005c2d30f62 0x150c445403981e6) (w 0xcf429b86391512 0x212c19585a90b4a 0x1ce2ce89290d5a 0x22e09a80370275)) (q (w 0x1722005c00b0f49 0x1ee426685d3091e 0x123444c859d0d5a 0x1ebc3d2843d0bd6) (w 0x163403940c788ee 0xdc43b387b90316 0x197432280c706de 0x11dc18887af0cbe)))) (q (q (q (w 0x4643d987ab0efa 0x109c170838d0016 0x1332039c2d30f62 0x4fe21e80c78c3e) (w 0x3d41798271122d 0xdc43b3893f0756 0x4fc51b849b0ba6 0x1d340e184770f5e)) (q (w 0x1dfc3da842700e6 0x1ce00582d30f62 0x29fc3b382ad1185 0x1ed42478a370936) (w 0x2aea0a9c7af0efe 0xd2456542718bba 0x24fc1d787a50e9a 0x10a438881cd056e))) (q (q (w 0x17743bf87b5027e 0x54c13887b90b1a 0x54e23b85dd0f5e 0x1eda179c343074d) (w 0x1ec4005807302a6 0x3f417b407385a6 0xc462e985c882a7 0x1ebc24d81590ecd)) (q (w 0x11dc24782d30f62 0x11dc51b432b8016 0x2c16987b10656 0x1d9c07186a48657) (w 0x1c443db82b71186 0x174c2c88429084e 0x11dc3d782e3027e 0x2c16987b10f4a))))) (q (q (q (q (w 0x1ce19580730f4e 0x141a09fc83f1059 0x4c2037c50500de 0x1e9a171c0c500c6) (w 0x126c3b382fd02fa 0x2c23b87af146e 0xb4c3d880730f52 0x1634414432b8f4a)) (q (w 0x151c2e7837c867b 0x1d9c28d833d0f72 0x65c1c987110f6e 0x133c20d8429084e) (w 0xd1435686ff099a 0x11dc3d7843d0656 0x1ec400580730f52 0x2e3bf87b505a6))) (q (q (w 0x1ce07f81050cc1 0x1cbc169c30b0f49 0x106c2b8432b8016 0x81c4e9437d8a5e) (w 0x172423182f68727 0x11ec18087a706e2 0x2c397859b0f4a 0x1b543d343a58ba6)) (q (w 0x2c39787a50602 0x1ea426583a50ba6 0xaac4c743a58656 0x2534267441f8682) (w 0x118e44c8450884b 0x2134168889b099d 0x1e941d287b90b3a 0x71c15583b08a6f)))) (q (q (q (w 0x1edc4eb865a8acf 0xcac3d4859d0bba 0x241a1d2c3a50f72 0x107c32545718b1a) (w 0x6743a683a5083f 0x6443b381a70e22 0x1dfc005872f0a6e 0xcae19587a90f6a)) (q (w 0xeac2e58275122d 0xe964c781b106ee 0x1cbc169c2d30f51 0x4f40a845378016) (w 0x1ee424f8766827b 0xbda0a8c37106de 0x28dc24f87670212 0x1e9c0a883110f72))) (q (q (w 0x2c39787a50602 0x54629b832b091e 0x1bb2195c05713e9 0x2d409045379542) (w 0x72c388874d00ae 0x2c397818503a6 0x4fa304c1510f62 0x18243b386110952)) (q (w 0x16340a887b1037e 0xf6449187008c13 0x15c21585131052 0x159c4a087110f6e) (w 0x2b2c3a681cb0686 0xd240a887b10bbe 0xd9c12383710f72 0xc043d3836d0f6a))))))) (q (q (q (q (q (q (w 0x1dfc005872f0f4a 0x1cbc4d787a48c8b 0xb3c418465b8016 0x1ee432d859d144e) (w 0x1e9418087a706e2 0x1eda167c00b0e5e 0x166c167865b8a36 0x191425487af08e6)) (q (w 0x1ee40a887b10bbe 0x1e9c1b7876706e2 0x2c39787a50602 0x14c4468844c859f) (w 0x1ff42cd87b70a22 0x15ec2c687af08e6 0xdc43dc82cf0af2 0x177c18087a70176))) (q (q (w 0x2c39781510f62 0x15f422842cf8f4a 0x14c42cd85110176 0x1e940a887b10bbe) (w 0x166c32d800b0e5e 0x15f60a887b10bbe 0x14143b384190301 0xef424784a90636)) (q (w 0x11744168a91056e 0x182441f83ab075e 0x11343dc868d0b1a 0xbd406480411476) (w 0x1dfc3da851b05ee 0x1ebc21e82cf0176 0x177c18087a708e6 0x1cbc3d281510f62)))) (q (q (q (w 0x144c56241818016 0x1ebc21e80bb0a62 0x1e940a887b108e6 0x6043db800b0e5e) (w 0x266446941518afa 0xa542b041818896 0x1cbc0a882d2859f 0x5d40ae400b8016)) (q (w 0x110c561415182de 0x92c1cf416f8922 0x36c22e4175866a 0xb4e19883e68497) (w 0x2012221c5df09c5 0x1fec091457d833a 0x110e0e884428c13 0x1132322c0671241))) (q (q (w 0x22643df865b8176 0x298a32ec24b0d36 0x16d232fc69b1132 0x1bfc3768397131a) (w 0xcc431b888d0cda 0xee41db82bf05fa 0x110a36cc3550b3a 0x62c561444388f2)) (q (w 0x1dba3fdc0e30936 0x172410b837701a6 0x255a10bc59d1006 0xedc15f8331111a) (w 0x1fc42b48058772 0x220625c85ca90af 0x1a8a44dc1b70269 0x20fc30a46df8dbe))))) (q (q (q (q (w 0x11dc22387f10d1a 0x252a30ac3b7076a 0x10c427348a78772 0x24a64ee86c29243) (w 0x252e23c81d10269 0xba2456c4731159 0xafc069894d8602 0x6d4034813092a7)) (q (w 0x263650582d892af 0x2a6c1cc49af817a 0x109c1da89e493af 0x27ae5318693142e) (w 0x133a505c1c30269 0x6442674a21832e 0x28ee0c28138946f 0x208a53fc3311409))) (q (q (w 0x163c4024ac58b3a 0x17442cd48058b3a 0x2b461988a269597 0x254a31bc2bf0c6d) (w 0xafc2c5495386c2 0x16742c783b9076e 0x6f60de84e68b17 0x2b4e234804308d9)) (q (w 0x297436088e514c5 0x27a61da89e895ab 0x200c19885d30fc1 0x2b7e1e2850a95bb) (w 0x142c020847308dd 0x7142714041878a 0xcc40438a6295c3 0x2592571c5310f7e)))) (q (q (q (w 0x138a32fc3b50cbe 0xedc32d49658366 0x144c3068a5c8cb7 0x151c53187ff0d26) (w 0x1aec4b44ae5956a 0x1efa1dcc3b9076e 0x15c093465b8cb6 0x2b9e24c8ac48d77)) (q (w 0x133a574c373074d 0x63c1cc4aeb830a 0x8b413b83ae95db 0x102c20685ca95df) (w 0x1f842c786d895e3 0x176c2ef88030ffe 0x144456a46d98ba2 0x2bce1aa82e895ab))) (q (q (w 0x6f256acad50b35 0x1ff43ff41bd8976 0x1b643df4ad595aa 0x1ffa36cc7d115aa) (w 0x14842cd4ad58a42 0x197257bc5db15eb 0x11e43f887370b22 0xedc1da86d908e6)) (q (w 0x27a43fa465d8fa2 0x1b6650b85110cba 0x85c2478a37151d 0x210c2ce87e10d5a) (w 0x27c44f689ab1132 0xedc18080bb08a2 0x85e32e87f50fa2 0x1cdc23b86d90b35)))))) (q (q (q (q (q (w 0x85e3df8531042e 0x85e10b869314c5 0x126c40188910edd 0x197c3f0848f0932) (w 0x1f4410b87f115c6 0xb5a10bc65d0fea 0x232c16b46d98662 0x2b742d6489183c6)) (q (w 0x239429886f70b16 0x85c3e88a630f7e 0x162e06482e8842f 0x173c3f088051005) (w 0x146c3ff48058bba 0x20143df49e9842e 0x166c10b87ff0fa2 0xee43df480593d2))) (q (q (w 0x27a657288028773 0x1eac290865f0932 0x1ffc23b87f10772 0x201432e87f5042e) (w 0x17741d8465f8fa2 0x4a40c281a90fc2 0xc0433e80bb0642 0x1a5c4ee861b0fa2)) (q (w 0xf442148719056a 0x1cdc32d8693142e 0x19743fa83b50cbe 0xee43d582170ffe) (w 0x78c11a43d18f7e 0xad43df89db0cbb 0xf4402480570e32 0x148432d869713ba)))) (q (q (q (w 0x197c39b83b90f56 0x85e3e882170ffe 0xee63fc878d0c81 0x133a1e8c1a30731) (w 0x81411846418936 0x197e10182308cb7 0x17742e782cd1005 0xb3628d83b50b36)) (q (w 0x146c166861513d1 0x2b22166c9eb0ffe 0x1fc410b847701fa 0x85c07e82f9059a) (w 0x113a166c2cd0fe2 0x2b543d5444f876e 0x185628888a714ba 0x2f409a81c50ea9))) (q (q (w 0x113e23c844f0152 0x71409d804907a9 0xedc2f543b5876a 0x1d5406283b48e33) (w 0x3e407783b30e32 0x1b044c388e5089e 0x1fd423c85110c2a 0xed63df8217059a)) (q (w 0x1bcc4b0851314b9 0x200c198859d144e 0x176c2e887e10ffe 0x1efc1da859b159e) (w 0xb3616687f508f2 0x1a721dac20305f1 0xcc41cc444f8076 0x1c6605d88548c2b))))) (q (q (q (q (w 0x11a3aac85f05d5 0x572023c3c50102 0x9e20aec48b00f6 0xa6c45b478d84ea) (w 0x7fc14e82328f57 0x14362a3850c853b 0x222a3e8c59d10a1 0x2fc2fa47e18b3a)) (q (w 0x4c34447f1815e 0x1fe63a08009001e 0x36c2c8885f05d1 0x2a62401c83f1086) (w 0xb62402c81b0012 0xcec2d442c38586 0xce42d448518b3a 0x10a40ca84d2914f))) (q (q (w 0x7c4153822e916f 0x11d423541f180ca 0x76c36c422f81fa 0x11dc46442a783ae) (w 0xcc44ba82a693d3 0x75c41849758f02 0x2a8c32749eb8f3a 0x1b142a249f1854e)) (q (w 0x297610182f48d8b 0x25604c81570129 0x80204cc34906f5 0x75c27b410b8216) (w 0x6241cc415783ba 0x22be457845a8403 0xeaa531c44f0271 0x17c0234a8f836e)))) (q (q (q (w 0x2a66418879c808f 0x2a8e2ce84990b65 0x294a564c42909a9 0x6dc5744a538a62) (w 0x1c3602a870c95ab 0x2b7628384130bed 0x2b8e3c0830b054d 0xa9a320c1910c81)) (q (w 0xbda153c7810612 0x151c55a4ae586e2 0x22342ce87a115d3 0x7740ed84470d1a) (w 0x146c54c4af9887a 0x2be44f54a9983ae 0x277416b4a999532 0x2bee20584e895f3))) (q (q (w 0x71c10e870d0e55 0xea41d582810256 0x23942f58749122e 0x294c36186c10c66) (w 0x80c2cd877d0a2a 0x76417b82f50daa 0x1e040eb879903aa 0x174c1b883930af6)) (q (w 0x16343d085910f0a 0x2aec3ce412b9532 0x16443c285d30256 0x4ae54c858d0f42) (w 0x22c20eac51b15d1 0x15dc3c081d70662 0x7543ce812b0f12 0x4ae54c858d0f42)))))))) (q (q (q (q (q (q (q (w 0xc2c2cd84770e55 0x87609587910f02 0x123c25a89f10f29 0x1e444ba83490b92) (w 0x8763c0821d0256 0xe4e095893b0f21 0x65c39589e90ec5 0xe4c3ca821d0352)) (q (w 0xa9a10ec12b0f22 0x14843be81571252 0x173c10e41578a22 0x1be452a415782ae) (w 0xe4e07e83b4843b 0x2b8c3c2877d0e56 0x27344ee8391054e 0x1e842ce85a90df2))) (q (q (w 0x1e040ec833102ae 0x15d20abc12b0f22 0xc8429783b11382 0x277430682dd09f2) (w 0x2ec22886970d26 0x11cc23b87950e56 0x76c15985210b36 0x1e443c081dd03ae)) (q (w 0x55c3c485dd0256 0xc3402d8a6483af 0x166c23b872b0a2e 0x1e242ee812b0f22) (w 0x1e040eb877d02ae 0xcc42d6412b8a36 0x26520ebc53102af 0x4ac4f541d98b3a)))) (q (q (q (w 0x76e033813a8257 0xec20eec04913f1 0x113c1ef42a78642 0xb36166873689f3) (w 0x11a386c3051565 0x147414e4047820e 0x5760e4815c853b 0x92a372c5130dc9)) (q (w 0xc0438c424b8b22 0x1cae28b8a148e33 0x25ca39bc3551221 0x163c50047498346) (w 0x1df614d8aee8ec7 0x273a3c0c19d0fed 0x16443aa47858a26 0x1e262c688ae8eab))) (q (q (w 0x2aa3c8c58d1545 0x24aa055c12b0162 0x12e42e240b180b6 0x14c42a247958a9a) (w 0xd7c127863f0d9a 0x16942d483bf062a 0x115c19e85b314d6 0x239441f88670dee)) (q (w 0x10f42c784470d1a 0x7bc16d47998256 0x1ae635c84468f3b 0x233416f47a1887a) (w 0x210c41f87548fef 0xb6c49484f68eab 0x22be1c185c885b7 0x216609188591059))))) (q (q (q (q (w 0x22c62c1858908c1 0x4ac14b83b90c85 0xee606d8124852f 0x12ae30186a70955) (w 0x4ac2f2860b0181 0x127c24d880e8183 0x1dcc24c877a8bcb 0x2bec27145e58bca)) (q (w 0x1334444882c8c07 0x10cc24584e48c17 0x1a9e1bb892e8c87 0xffa444c20313a5) (w 0xcd42d449119072 0xafc54d83969257 0x3a24b9c3550b1e 0x3a617482e7005e))) (q (q (w 0x11ae01b803b08d5 0x25d62d184a10b65 0x4ac25084a51181 0x1be433983969383) (w 0x10d42188008939f 0x3540c7812693a7 0xbb609582ec93d7 0x17a2000c12b0001)) (q (w 0x4ac3e945e98256 0x17d609585f48fa7 0x8f24dac12b1369 0x4ac31e423d8256) (w 0x18fe095863e8c7b 0x17c231cc12b0c71 0x4ac2f945f18256 0x111609584448be7)))) (q (q (q (w 0x2302075c12b01d5 0x4ac53b48c18256 0xa66095829893e3 0x8e24fcc12b1485) (w 0x4ac16142398256 0x4ae09587f08587 0x2bb23f8c41b0ae9 0x189c0fe4a0186b6)) (q (w 0xc240054627847a 0x294e11e863c9487 0x25da532c51f00dd 0x299253bc30b0176) (w 0xd6c24f85b90a7e 0x2994521896c94cb 0x25b61ad8197093e 0x25b2532c0690455))) (q (q (w 0x1a409c496d9266 0x158621385609533 0x4c004800f0d15 0xd1437f4a9b9026) (w 0x2ace21e87911547 0x27c255dc43d1545 0x2b8e1cc839f0696 0xf3e20e83bf079d)) (q (w 0x2572489c9171225 0x2ba62c382dd09de 0x8b2576c5391181 0x13a2010c2330042) (w 0x2922577c1d108ea 0x26ea57dc48d0b06 0x4ca4ddc50903c2 0x39a235c0fb08d6)))))) (q (q (q (q (q (w 0x81456f40e78bd2 0x125c248868495bf 0xc0406d82e895fb 0x116a57fc2bf0b22) (w 0x1ddc2c684a901aa 0x1f6c1b8836f103e 0x1a344e6883f15fe 0x11343bbc3490d2e)) (q (w 0xf8c23c87f90176 0x2c0621e83ed07d2 0x2c0e296859700dd 0x204c2398b011015) (w 0x1ed2580c7c91606 0x146c28f881b0282 0xe8c3e48b010b36 0x2c0e101850e9603))) (q (q (w 0x1c8639082b71035 0x88a582c03b0bed 0x1142824b0783d2 0x1e62022c52d0a0e) (w 0x4ea584c59d0932 0x96a585c1390142 0x49a12dc33b0a62 0x2ec0924b0d831a)) (q (w 0x2c462e985c6961f 0x88c31588cb13b5 0xc1c14087c903d2 0x147c3da805b0a22) (w 0x8840fa82f49627 0x18ac42585a48443 0x2c04588881f0b3a 0x146c40d85310a5a)))) (q (q (q (w 0x88418687c8962b 0xa0458987db162a 0x1ed402d85111602 0x177c49d42218a3e) (w 0x11403785f71026 0xfa429682210a0a 0x109c21487208443 0xbac2c4824a8e43)) (q (w 0xf8c11087f89627 0x2a6a110c3ed07d2 0x1f2258acacf00de 0x1dc1d5832107ce) (w 0x1c844ff4b178bbe 0x2c5c298859d1536 0x206c15e87b5039a 0x146c28f881f0a22))) (q (q (w 0x8fc1408b11162a 0x88458082450a5a 0x7361f183e907da 0x4c2110c5cd103d) (w 0x1dc00545cd818a 0xcc455f86548e43 0x16743e482fd128a 0x176c21c856a957f)) (q (w 0x14ac296806f1026 0x10c01f83849603 0x31406183ba807f 0xae21c2c1c10266) (w 0x73411f82bb1602 0x8fc15d851b048a 0x1ba11fc1cd048a 0x8fc28f82458a5a))))) (q (q (q (q (w 0x147c11f42b99026 0x1bf629686fc8577 0x14b41a483550441 0x2c0623985f68443) (w 0x2c043fe8abf1035 0x141440f81f50b1e 0x147c55a8507008a 0x1fac1f4852d0442)) (q (w 0x11615c823f039a 0x8863ed851f0df9 0x22a2022c23f008a 0x1f242ce82fd057e) (w 0x141c0fa808d06aa 0x7343f5852d0576 0x8fc1108045091e 0x14b415d8508808b))) (q (q (w 0x7341148504839b 0x116022823f0a5a 0x2b2a0e6c9ab0f91 0x22941cb422188e6) (w 0x7360e687408453 0xe7211fc3351181 0xd2417a42b98352 0x229621e84468577)) (q (w 0x192255fc10908e1 0xf8c58a4649861e 0xf8e29683ed07d2 0x11340e58777075d) (w 0x1f2457d80bb0eba 0x204c239880b087a 0x1141f18741048a 0x1bc40943e98b36)))) (q (q (q (w 0x166c296847907db 0x7361f487eb039a 0x1f221f4c6fd0f69 0xfa23aec1cd0602) (w 0x1d743ed87c9061a 0xf8e0e683e30e82 0x11dc405843d07ad 0xc2c19885310e82)) (q (w 0x206c1f187eb0f92 0x14ac29680450ada 0x21d2022c1cd0b36 0x177c1f641cd884e) (w 0xf5a1f1c0450a5a 0xfb619883e98a62 0xcc4295c43d07d1 0x1d762ce8ad08e83))) (q (q (w 0x141c3ed81f50721 0x1be44e6852d0dfa 0x174440f859d144e 0xf8c3f587c90662) (w 0x91440985db1036 0x290c1f3452d808a 0x176c40d852d0f6a 0x204c3e48331008a)) (q (w 0x1161f187eb048a 0x1332122c1410f91 0x17e21f1c4270932 0x1bf6185852d8176) (w 0x1dde3da851f0089 0x116022851b1035 0x11602282450eed 0x91629a85331181))))))) (q (q (q (q (q (q (w 0x2b1441d885f0dc1 0x14ce2c6835501b6 0xb5a29ac31d0b49 0x273c51346e183d2) (w 0x1ed606681228eef 0xf6427b80490cb9 0xb0616082d68cbb 0x1f2600d809d14a5)) (q (w 0x88a3edc23d13e1 0x13da0f3c1e70512 0x7e44da44f783d6 0x3642fa47eb8c72) (w 0xca42d3480b819e 0xe5a409c8c10b42 0x185240dc335051a 0xac58946158352))) (q (q (w 0x1892015c0db005a 0x18f240fc1fd0be6 0xeba41dc359069e 0x10f41a2485f86de) (w 0x173603385cc939f 0xe5c4a2820f05ad 0x2b4633989cd13ba 0x607480010c1d)) (q (w 0x2a92074c0bf1369 0x183e25284570806 0x2bee244848b11dd 0x87a588c0550445) (w 0x7d42854b138066 0x2c5e2d085a6962b 0x2c660d881cb0ee9 0xb7a164c23d0591)))) (q (q (q (w 0x142a58dc32d03da 0x149c4464b1d8412 0x100c2ac4b1f8a52 0x168c1ed43fb87f6) (w 0xa2c14286388b47 0xb0619482c0850b 0xd361a683570c71 0x1f7c41081c31281)) (q (w 0x1143a287a30ec2 0x2c860dc874686af 0x87a016c02d1625 0xb422e802f0052) (w 0xb61b885c88053 0x2c4e1e0804f07a9 0x20ca163c0df058d 0x1141234833808a))) (q (q (w 0xdce0228372848f 0x14f24c7c045131d 0x11448b453d808a 0x95e0228256922f) (w 0x262249fc045127d 0x1144394989808a 0x192e022864a90e7 0x2208ac0450229)) (q (w 0x11433d4009808a 0x1a3e022868e8cf7 0x3a155c0450555 0x114009400f808a) (w 0x1b8e02286e28027 0x175a548c0451521 0x1144a045d7808a 0x107e022841e9283))))) (q (q (q (q (w 0x159a1d2c0450749 0x1143d54567808a 0x274e02289d28f57 0x244a56ac04515a9) (w 0x1144dd4913808a 0xb3404e80e6808b 0x1cf40df872881cf 0x7443ad49bb9106)) (q (w 0x243544b238386 0x2c9e1488562964b 0xcfa594c3510c79 0xd7c4e0433f8be2) (w 0x2400986868be3 0x1fb40d8875e9383 0x6ec0d887089657 0x1474286497992f2))) (q (q (w 0x2cb60078b248a1b 0xa944194b2f8026 0x1982598c3ab0762 0xeba599c0090026) (w 0x22d259ac8330f56 0xd9c3d548b5836e 0x1cca59bc3b10756 0x1f1259cc7bb0176)) (q (w 0x117259dc73d0176 0x2f43984b3d8782 0x2cf259fc9970e4e 0x2c843ad4b3d81ca) (w 0x1a409d48ed91da 0x1d4412587269643 0x2d0e29884fa9683 0x2cc41a083431669)))) (q (q (q (w 0x3143454b358bb2 0x72c3b64b458186 0x72c59a4b478366 0x1d4459a87ce9693) (w 0x1d4a59ac7870f4e 0x91a5a5c1d1038a 0xbca1bcc37f06f2 0x2fc07342f3854a)) (q (w 0x1f3c0e58b3486ff 0xb5a59ac14d0fae 0xb3a196c32d03da 0x2cd43a842cf8856) (w 0x2d3649682f6966b 0x217606a80c910ba 0x2d3e0e281cf0e11 0x2702599c00f1665))) (q (q (w 0xd9c12349c1801e 0x2d4613381fc86cf 0x46e24c811b099d 0x2d4e03080f30261) (w 0xec45aac2a506e5 0xdb41b34a8f951e 0x2b405c85f486cf 0x2d662a185b496af)) (q (w 0x91a5adc5e11281 0xe5a0bfc37902fe 0xacc4c746678cce 0x2fc52945e18bc2) (w 0x7cc1164b5d815e 0xa6c48b4b5f8042 0x2d8e59b893f16c3 0x25662f5833b12b1)))))) (q (q (q (q (q (w 0x4d25b2c4790269 0x1da45b3c0f50372 0x2dae3e28b6988f2 0xc845b6c31d14a9) (w 0xde40b9807d02b6 0x41407f86a905ea 0x1e0c21e820300fb 0x2a41da8b6f8366)) (q (w 0x2b7656e850a96e3 0x15442834b738a3e 0x1da45b88b3e96eb 0x2a424c84a916d6) (w 0x1bc25b5c4990f8a 0x2dc60e284790c8a 0x2dde5b989310a15 0x172417884530a3e))) (q (q (w 0x7145b242f18ba2 0x1f3417883b496cb 0x1da41c18a5c85e3 0xbc43e2849b0f9a) (w 0x2dae5b58b79891e 0x3244628b6f0ed1 0x2dbe05483b5087a 0xef45bdc51f113d)) (q (w 0x46c4164b7d92c6 0x46e2c6895b1142 0x2dbc5becb7d0f89 0x2a45278b6896df) (w 0x2dbc5be8b3f0e9e 0xed455c8b7a949f 0x7543e54ab985e2 0x212c2bb899516d3)))) (q (q (q (w 0x28840cb86ad1586 0x10f406480f50ed2 0x2ae43e287cd076a 0x11641de889e96df) (w 0x2df630f84ce96f7 0x2dbc39881a9087a 0x2dac5278ab90f8a 0xebc5b08b36949f)) (q (w 0x1da458c85df06de 0x2ae624c84a90f8a 0x8258ccb711295 0x26c2078599007a) (w 0xac403a8091127e 0x20fc35588b70e26 0x20b403386450ed2 0x70c06486f101ea))) (q (q (w 0x163458c87c5076a 0x177c5b1403d9572 0x93c19f40758396 0x16a42d2831504da) (w 0x1c0c2ce8829154a 0x1d43e2811b0dee 0x53455c803d0e62 0xf63de858d0152)) (q (w 0x1f143b480f51295 0x1bc2048c4990952 0x252c23c81d103b6 0x2b0c0c587688237) (w 0xcf20a6c0c901ea 0x53417b83491576 0x2cfc048811b0f8a 0x16343de803d0e9e))))) (q (q (q (q (w 0xf60548783087a 0xf43e688890f79 0x354462403d949e 0x167419b84608123) (w 0x53602b87848237 0x15c203ec16d00f9 0x1f43b4416d8932 0xb8421e86b3118a)) (q (w 0x1f1203ec0c90f06 0x20fc17886ab1442 0x147c2838b7b0b86 0xb8435983830ed2) (w 0x32403e8b790f9a 0x4145b9407d8406 0x114c4628769020b 0x43a0edc43d0192))) (q (q (w 0x227c49883bb018a 0x114c35983830a3e 0x1f34050878305c2 0xbe4101807d03b6) (w 0x10f408d407d8406 0x16b42988b688143 0x1ba422588e50dee 0x1d3c05087cd087a)) (q (w 0x15b203ec03d00fa 0xacc29083a913aa 0x14c42d487cb0642 0x219c37b852f13a2) (w 0x167434688e513da 0x1634050c7bd0896 0x22243e641db887a 0xf403e87bd03b6)))) (q (q (q (w 0x1f619b8b6c807b 0x141a0edc9cf0ca9 0x287442a42f18a96 0x92a1c1c43d089a) (w 0x10041fe84050712 0x2ab422f43898956 0x18444e6839d13d6 0x20b440186a30cd6)) (q (w 0x63c1a9830501b6 0x92c1e484d48753 0xf2606d83050352 0x2b0a1fec1ab1591) (w 0x38c200c49b032e 0x117e4aa869a881f 0x2ad218ec31d0b51 0x2052230c51f0a9e))) (q (q (w 0x2a3c37b85dd132a 0x1f9c47283211106 0x1dd403e8447063a 0x10f458487970eb6) (w 0x2bf2255c31f0b3a 0x1845b9456d936a 0x170e2c887fa8b33 0xe0a359c1f50461)) (q (w 0xe0e05a83050336 0x1aa23fdc1911585 0x19145b28b5301da 0x18432d480388f2) (w 0x30c45f86a903c6 0x23b432288030152 0xc7c03e87690e9e 0x166c3de85d10f9a))))))))) (q (q (q (q (q (q (q (q (w 0x2bdc3e5851f159e 0x1f621e87c508f2 0x75429f85610f95 0x196e11a828100de) (w 0x1e82401c83116d1 0x22de02480691396 0x1f3440181e30cb5 0x1a4c28f8a071612)) (q (w 0xf43dd843d088e 0x1cc403e8731116e 0xb9203ec03d0f76 0x36c182835503b6) (w 0xd0446b874e8cb7 0x1eac1b983ab0642 0x1ef42ef81bf054a 0x8c411a81f50cb6))) (q (q (w 0xc7c3b48783087a 0x8cc13a803e9007 0x6cc5b9850b0a0e 0x14cc3a781f5091e) (w 0xe3418283830cb6 0x1f3418f876908a6 0x9641d8403f8f76 0x7ca08ac1bf022a)) (q (w 0x9461288b730006 0x1ef42ef8115044a 0x1e0c2298803007e 0x1eec3e6831f0ed2) (w 0x7d448f8b72807f 0x1eec28f84530cb6 0x265c0504115807a 0x2dcc113898e8143)))) (q (q (q (w 0x1ef42ef80a1123e 0xc7c3b4803f022a 0x16443c184530f9a 0xf43dd807d0a3e) (w 0x78c359403f887a 0x1c3421f83888143 0x273444c8a670eaa 0x10f436d86d10d9e)) (q (w 0x456182853101b6 0xa0411a81e31061 0x14c40fa81150ab6 0x8c41288232844b) (w 0x147c10b822484a3 0x27d2112c03d0f76 0x1c4c36980571246 0xe2614082b10ab6))) (q (q (w 0x244c0f18997117d 0x8943de8389046a 0x1f2c29f853104a2 0x114c0ea8461156a) (w 0x10f403e851f0f06 0x1f1401f85d10b5e 0x12242458012844b 0x12ec1d487688713)) (q (w 0x1aa41c484e5091e 0x15640e480650836 0x53408a874f0e26 0x147c2c882170706) (w 0x17442d7803d0f76 0x1d3a08ac5310f8a 0x1a9c489876910e2 0x7d411381150f7a))))) (q (q (q (q (w 0x1e543e5853f16e6 0x7542308ab5123e 0xfc2e882250092 0x36c28f878308a6) (w 0x10f401e87bb00fa 0xf243de403f8f8a 0x174c30d883f0d5a 0x166c34b868d1132)) (q (w 0x2c2423d84470f9a 0x46428f803f0996 0x1eec21e845300fa 0x2344223403d807a) (w 0x23942bf86dc807f 0x1f62988447007e 0x1fea08ac1590ed1 0x7ec54f42258936))) (q (q (w 0x111c43d8b3c844f 0x1bdc2d24383887a 0x111c01f88e50afe 0x49a1e4c5390753) (w 0x11e457b45338c2e 0x196e1018b768c2f 0x245c1d7827705e1 0x126c08a42f18396)) (q (w 0x1b8c5924115891e 0x1ace24584890712 0x1b3e24483891659 0xb0c333c3590ccd) (w 0x277416f8b1b03de 0x17e433686ff0d2e 0x26ac01e45f9889a 0x2d9406488c48da7)))) (q (q (q (w 0x2f45b3875f0ef2 0x1b7623c843d0152 0x4e406180610ce9 0x71432280f516ce) (w 0x1bfc44c844c8dc7 0x1d7c37187790306 0x11e421e86dd0236 0x22c07686748237)) (q (w 0xe20c1c47916ca 0x60c061867500c2 0x1de4476875f0c8a 0x1f7417e831f078e) (w 0x11e426588210236 0x46e3a0803c8073 0x208201cc03d0072 0xf401c859d0e82))) (q (q (w 0x36402681248073 0x14b42fc86130307 0x1d0a2fcc30b087a 0xf42ed86dd9356) (w 0x176c2e880390236 0x9462cc82508073 0x55a2abc557156d 0x80c5b945998df2)) (q (w 0x1c361bc82f68dc7 0x4ac33c83cf07b5 0xc741c18a050b3e 0x1dd23aac43d0792) (w 0x21323fdc817118a 0x200e20081970aee 0x21ee52a890f1059 0x1794401877b0b1a)))))) (q (q (q (q (q (w 0x1fee21e84530ff6 0xa0432a88910469 0xd54033897305d2 0x1a2c2c882fd057e) (w 0x1f7a401c7d7102e 0x1d54463489196da 0x10f4448875585fa 0x126443d48918662)) (q (w 0x16342c887de90f7 0x3b44018891116f 0x173c3fd80f501e6 0xb3401e83310a42) (w 0x20523fdc0c90232 0x1f43bc411b8236 0xc72200c43d0802 0x46c20088038aee))) (q (q (w 0xf4198843d01ea 0x2052200c7fb0192 0x1d543ee47418e82 0x464166803d0662) (w 0x200c01e83310a56 0x1fec2008741117f 0xf41988039087a 0x10f45b688168803)) (q (w 0xdfc4a147418662 0x25b452a80310de6 0xdfe198843d12c6 0x46416688910079) (w 0xf41da8741116e 0x20523fdc4010072 0x19e44f2452b8a56 0x23464258156916f)))) (q (q (q (w 0x173c1da88bf0235 0xe421e84010ff6 0x1cf208dc03d0662 0x46c01e80391356) (w 0x100603e87428073 0xdfe198837f10f5 0x1d142e783e90e85 0xcc421e82e106fe)) (q (w 0x1cca1bfc03d1356 0xb34198837f0eaa 0xe4401803d1356 0xf421e83310236) (w 0x46e0d685cc8073 0x29020ebc84b03ad 0x23b4322437f8662 0x19143a943e98eb6))) (q (q (w 0x1a6c44c85eb1696 0x1fbc254858d105a 0x11e42e886c90eda 0x3d4064843d0bbe) (w 0x18bc1a48a5c8b9b 0x12a4416895b0e06 0x1dd42e988170b1a 0x32407a85cd0fce)) (q (w 0x198c06187528b9b 0x17341da47fb891a 0xcec47c45cd807a 0x191409d87530152) (w 0x3cc076866300ce 0x1fbc18f876d0372 0x177c23c85d10f9e 0x10f403e4803887a))))) (q (q (q (q (w 0x12342ca83e890f7 0x3cc076868b0b3a 0x174c40b831f0eea 0x173440187d70fce) (w 0x4d2076c03d0072 0x6e403380610ff6 0x167418f876d110a 0x11e42e887cf0fde)) (q (w 0x1845a240f38bbe 0x1d6c2ca88791136 0xc7c3ba859d091a 0x1f5c3f385d3102e) (w 0xe42e680ed01e6 0x12a44834061807a 0x10f44d640ed8176 0x17443f7859d0176))) (q (q (w 0xf439a85db0fda 0x3ce03085df0072 0x205c40a859d1359 0x1f9c59d85d30bba) (w 0x18401c843d01e6 0x3ce19d88d680c3 0x1c32076c0d501d9 0x2362179c36f05e6)) (q (w 0x99c11c43e98642 0x1a9624c86a48b9b 0x1f3a3fdc0c90769 0x1fbc35287fb1612) (w 0x182a352c0610072 0x1f43f647fb884e 0x1a9421e85cf1007 0xac44f046a58072)))) (q (q (q (w 0x106c033875f0e46 0x19d405e8185032a 0x241c561860b0ef2 0x32407a80f901de) (w 0x208424c83b5087a 0x17742e9803d0e86 0x1d1424c87fa8c17 0x1fea43cc0c901ea)) (q (w 0x114c06488790bca 0x126c24c8b4c8ff7 0x109c063487985c2 0x15544f6489b887a) (w 0x155621e859d0f22 0x1fec43c889b00c1 0x18435285d30c16 0x1f7458488208c17))) (q (q (w 0x174c2ee860b10f6 0x1e42305c0610d4a 0x21e643387fb8a7e 0x219c35685550999) (w 0x10f4225868d1132 0x36c17987dc8aab 0x241c595875f0192 0x20843bc849910a2)) (q (w 0x112c47286f70f3e 0x1552179c43d0176 0x10b426a45558932 0xc8448d489b834e) (w 0x22fe170892d074e 0x1f7c57f83e90cf9 0x1c9415881bb117e 0xbcc2aa877b1136))))))) (q (q (q (q (q (q (w 0x277435686f70c82 0x1a5c44c88e5139a 0xbce05d843d0896 0x1a942e985dd0c16) (w 0xfa60308039007a 0x78c298896b1329 0x155636480670cbe 0x1cd405d853113dd)) (q (w 0x173c3f683b50aaa 0x15e42bb87ef0f9e 0xe8c17a45558a3e 0x1a640c8877a8747) (w 0x19a43a280ff0176 0x8402480370d7e 0x80c06483a30466 0x15542e987df076a))) (q (q (w 0xfa42c685910a3e 0xe401e843d00c2 0xe621e831c806f 0x2b9a030c59d0662) (w 0x17221d1ca5510d2 0x61c2f743a18742 0x133429f837c87d3 0x167424c87910b4a)) (q (w 0xed4101810486fb 0xcc42fc410588a6 0xf403087348aab 0x182e24587f880c3) (w 0x16742c682170aa9 0x17c441645558176 0x20fc194833915fe 0x1a5c346898d139a)))) (q (q (q (w 0x2ec2c6843d089a 0xf2401e80db057e 0x85c21e85550f9e 0x185c030803d1422) (w 0xafc4c64061820a 0x1f7c05d8a110662 0x41403087450fde 0x18630b803d087a)) (q (w 0xf439a837f0e51 0x2443b785f8820b 0x16742c6843d0662 0x4fc34640918176) (w 0x1db422680d50952 0x2ec2c6843d0122 0x2aba048c03d020a 0xc2c06a818f0dfa))) (q (q (w 0x1fbc3bd80bb0662 0x185c01e80910e8a 0x166a030c1d500c2 0x41623c80918a3e) (w 0xdc082843d0801 0x147c32d406180c2 0x259209fc453020b 0x23c4125437f8976)) (q (w 0x147c4e6883f05d6 0x10f422686970d1a 0x36c15f85910176 0x18450886d30f9e) (w 0x1d52030c03d027e 0x75429543c98662 0x100601e83310e82 0x22441e481d50fb9))))) (q (q (q (q (w 0x10f418e807d0aee 0x100401e8331042e 0x200a18ec13f00c2 0x14fc3c887ef03aa) (w 0x1a34433851f00de 0x1843f3843d088e 0x2d844c74061863a 0xec21e4ca8f063b)) (q (w 0x2b5a178c1cb05e2 0x100659f87270676 0x1eac1b983410289 0xc7c394898f054a) (w 0x1cb421e859d0802 0x15fc12d4145857e 0x2d2459f87270802 0x5143a281d50e86))) (q (q (w 0x2b3c3968733057e 0xf220a2c51f087a 0xc7c25587751106 0x245c59842a58f2e) (w 0xf261c688eb06e7 0x2f419d895d04b5 0x14c41e4875b04b7 0x205c0ea8461102a)) (q (w 0x1e5c39e87d7054a 0x1cca0a2c13f028a 0x5142c887d7159e 0xdc01e813f0a3e) (w 0x7543ef414580c2 0x70c48b83b0854b 0x197429787f08793 0xcec57488d30803)))) (q (q (q (w 0x1e8c1e48761017a 0xdf403781d50a96 0x285c34b89dd0566 0x239437b86930c1a) (w 0x1a3443388990d5a 0xdf621e851f088e 0xe821b9c1c306e5 0x230c4168b31091e)) (q (w 0x26d43bc80df036e 0x167c0f786850b86 0x2ba456b82dd1552 0xdcc3af80bd0676) (w 0x2c241c1882108c2 0x1f743cf8591057e 0xdc01e813f06fa 0x1a5c4ee82cd00c2))) (q (q (w 0xf3c306868d107e 0x1f42238693142e 0x147c4db843d028a 0x514265803708a6) (w 0x17ac19d808681bf 0xdd414d83ae828b 0x2ba4200437386e6 0x1a5c4ee833b12b2)) (q (w 0x1134349860d142e 0xef458a82ea86fb 0x2d0415f80db0602 0x1a5c4e681190ea2) (w 0x8b21c1c68d107e 0xe0a1d0c1df03c2 0x16342ce837d020a 0xacc05d843d089a)))))) (q (q (q (q (q (w 0xe0a1bec4530a42 0xa942c8867d0676 0x1a5c4ee837d027e 0x148405d843d089a) (w 0x166c23d83a105e2 0x46422985210566 0x2bfc076876a86fb 0xd041d5834906d2)) (q (w 0x840f940ed8b1a 0x8ec13b877d03e7 0x3b43d58913075e 0x3cc1c140ed8396) (w 0x273421e858d01da 0xce411c40ed8d2e 0x20b4175826702ce 0xc0457f87190cfa))) (q (q (w 0x27342c882bf01b6 0x20fc34b89dd0c36 0x15fc4ac40f38d1a 0x1f7c4b88b3509e6) (w 0x1a4c306820d01e6 0xf405d843d089a 0x340f08b728473 0x4fc11c80ed04ef)) (q (w 0xdf428f859b08f6 0xdc21e8453089a 0x2ec08c8061071a 0xec2076c03d01be) (w 0x14844db413f830a 0x132c08c803708a6 0xbca11cc0df01da 0xd062d7838d0b1a)))) (q (q (q (w 0x208429889ef05e5 0xbce1a080bb071a 0x1c543b5841f0ea1 0x1f7444d8641028a) (w 0x222407989710f0e 0x1ab411c834105e6 0x2ec076844b1132 0xdc01e843d01be)) (q (w 0xdca01bc061071a 0x21a44ca40618386 0x3b6300839681bf 0xe7a079c6df1059) (w 0xbf457941458356 0xd2c5944239857e 0xbee1bc82fa85e7 0x1d821a0c47909cd))) (q (q (w 0x2d541d54369817a 0xdf60d8898f06e7 0xdce0df83730761 0xe0e0fc83c110dd) (w 0x28921e7c05913e9 0x69c33f44018852 0x14ae186800a8957 0x354254818710b1)) (q (w 0xd8407945558b1a 0x18341ff40f38952 0xffe34b869313ba 0x3ce15f80e301e5) (w 0x142a2cfc6ad0999 0x219c41145f196ea 0x29ac24284f48bf3 0x13d607a8138890b))))) (q (q (q (q (w 0xa6315869b0051 0x13a2300c04b024d 0xb5a32dc479038a 0x8a416c41e583ca) (w 0xe0a32ec2bf06aa 0x16344ba438381ca 0x19fe2ec86a68cbf 0x8e2163c591058d)) (q (w 0xedc3e942398b1e 0x30616680c0876f 0x2d6a1b1c2fd06c5 0x164459e46998396) (w 0xf3e28c83ce8d4b 0x2a3a30ac30b0c29 0x148c12246a7836e 0x3ce2c680f2848b))) (q (q (w 0x2b8a364c59d0f31 0x164401546d38606 0x1b7e170885c8057 0x1972207c591081d) (w 0x29ac176465d85fa 0xb4e18482d285db 0x1b7a05ac0b50aa9 0x35411245558b5e)) (q (w 0xee602d83b8844b 0xda36fc1c10275 0x15c09446fd8a26 0x1c41f94719834a) (w 0xde4041817e80e3 0x5fe0cd81228107 0x4ca1bcc5fb0c55 0x2f43a8413380c6)))) (q (q (q (w 0xda43e643f38f76 0x474015812686d3 0x16d2015c843107e 0x14a42928527157a) (w 0x1d064bf85748a4f 0x152c14e8b050089 0x12bc40240458486 0xb7c0f782c28487)) (q (w 0x232c488429d9636 0x2c18787308587 0xa0c46047559486 0x16c2138a928edf) (w 0x1e660f082f88efb 0x10c44f47d38e1a 0x91a371c51f0dc6 0xeec44f427384e6))) (q (q (w 0xc94199863c8fe3 0xcce5a38752864b 0x1e2422284030d8d 0x1922201c58d08b2) (w 0x364300444583ea 0x116c136883488b3 0x100e2c684030f12 0x100a300c1990e25)) (q (w 0x2852201c83f10ce 0x7dc4a246c78a32 0xa54388480386be 0x20404948358522) (w 0x24e31f8a748103 0x1b82114c2290dc1 0x15742554859857e 0x2a2aec42d0526)))))))) (q (q (q (q (q (q (q (w 0x290c39a485d85fe 0xc043a248698a56 0xb14529486f8fbe 0x8ce15a82329107) (w 0x2246210841d07b5 0x22fe1ac82830739 0xbca151c2a3048d 0x234e1cf8399051a)) (q (w 0x16ce2d9826d0a89 0x77c0f08a650d69 0x235e0088007001a 0x802192c32511a5) (w 0x10cc3fc4201865e 0x5fc0558324865f 0x12e412140ab8336 0x3540c3812682ff))) (q (q (w 0xc961498b108487 0x2c183885d0e61 0x17cc19182d68973 0x7f4313862503de) (w 0xb1c17480e5065a 0xafc4e689dd128e 0x144c54a40e585fa 0x236623b846e83fb)) (q (w 0x23b607e80bb0e7d 0x20641698ae50fd1 0x23b41da87b303aa 0x20743ec88090f8e) (w 0xb6c2c488d491db 0x1b0216dc1e90a2e 0x20642898a73134e 0x23b6476881d03aa)))) (q (q (q (w 0x12d42e886e70b35 0x14a44ca46e788e6 0x23c42ee881891e3 0x212c3e38ab70fd2) (w 0x14a429185b90dfe 0x22ec0a983490a4a 0x11dc10a847701fa 0x26cc3e341538fb2)) (q (w 0x148c2d286f31156 0x48a45dc529042b 0x1cfa0b3c16702d2 0x202447681531176) (w 0x5a6084891482a7 0x16d23f5c1f70fd5 0x277443386f90aae 0xafc16c865d0c8e))) (q (q (w 0x4a2abc58f0b3a 0x148444b48bb890e 0x14c428a855a91db 0x119449885f691e3) (w 0x141c28582f90a92 0xb6444785aa921f 0x254a488c33b017a 0x10f4566491b8b1e)) (q (w 0x24b625d83a4923f 0x2c32498c51509f5 0x12cc490494380aa 0x38607089b49243) (w 0x6609380190245 0x210c08e890b0bea 0x7924a9c66b0cde 0x199411f41e58672))))) (q (q (q (q (w 0x11a211fc84b140a 0x16d4334495b8776 0x1ff24b2c53f0a8e 0x16743bb496b88e6) (w 0x2344336477786aa 0x12d42e88149072e 0x52629887770cd2 0x2362468c0491475)) (q (w 0x17744a049719342 0x25d6198896c92e7 0xeaa4bfc1c312e5 0x11cc57b498d922e) (w 0x23a629088e89343 0x269e3d289c71429 0x26de16d85850899 0x12f626184bd165d))) (q (q (w 0x1e7a1d0c2b30741 0x19cc0a244c385a6 0xb3c0a486db0f2e 0x340038011052a) (w 0x516289833105fa 0xd4c0c287710271 0x1b6c3398397073e 0x235c03482810ab6)) (q (w 0x144c29881450d6a 0x1a1c17e847708a6 0x4400680071322 0xb4c33041458662) (w 0x440068007028a 0x5140ea8674828b 0x516008800d000e 0xb4c3bf851f0a0d)))) (q (q (q (w 0x51429f81d50f3e 0x1c33181e10d52 0x17c20a2c011001a 0x1d944b6879712d6) (w 0x5143d1824103c2 0x4433186a90662 0x189a0a4c00d000e 0x6e017809d0036)) (q (w 0x24dc16c820f04c2 0x27344ee83970472 0xd8c4b287050ce6 0x163c1aa82bf05fa) (w 0x1e3c00680070022 0x141c2a883310b3a 0x1e8c12081e10a16 0x1aa40a480f711f6))) (q (q (w 0x3400380110cc6 0x130c330409d828a 0x4428d851f028b 0x2743c1800d000e) (w 0x3400380110cc6 0x141c2a485f6813b 0x2740f0851b0a16 0xcc41cb4149801a)) (q (w 0x52413b8144841f 0x198c396809d0d52 0x27600680070022 0x2b720a2c47509cd) (w 0x20a4c1e1001a 0x615f80af017e 0x2aaa074c0af01d1 0x12d40a24241891e)))))) (q (q (q (q (q (w 0xcc07541458bb2 0x109c0fe859e8067 0x9de05d89b681d7 0x124109822b0efd) (w 0x1b442b183d90502 0x7f441885310cf2 0x144c21381e103be 0x84e2f3824a83bf)) (q (w 0x204a115c93b0291 0x98414583fb0846 0x28ac11183d507b2 0x26dc054813b0092) (w 0x7a43cd878f087e 0x1b444c386c30c66 0x1cb430686f51072 0x1b5c36088e504ee))) (q (q (w 0x1e5c03b85130a62 0x23843a581cb03be 0x1aa40f486d70c1a 0x144c2ef822b0b2e) (w 0x440ef87970a62 0x2dca115c00d000e 0x98600681e108a6 0x98434184730121)) (q (w 0x1c0ef87970bbe 0x2b3a0efc011001a 0x77c3bf42618a3e 0x23344ed41df8456) (w 0x1aa2115c1e904ee 0x1c00886631356 0x360ef809d001a 0x20a008c3f509c5)))) (q (q (q (w 0x11cc23440838212 0xa2e0fa850e83bf 0xb3e00683bb03bd 0x1c144e682390d51) (w 0x32407e8687158a 0x63c3fc847508de 0x12d425b86690eca 0xeec1f582cf091e)) (q (w 0xb3e00683df07ca 0x1dc400683bb11b1 0x2a6c0d481970ff2 0xf7c1f283eb059e) (w 0x1fe2167c453001a 0x12d40ef43fb88ee 0xbce19a82f28847 0xeec21144c391a6))) (q (q (w 0x1a222cbc00d0ab7 0x176623b859f9356 0x1764234848f099d 0xcc41cc86711142) (w 0x2a6c16783bb0d52 0xf7c1f583e50b2e 0x1a743434597801a 0xbf42ec87f90bcf)) (q (w 0xeec2cb86a90616 0x341f583df07ca 0x11bc07e859e8b2f 0x1764354800d0776) (w 0x17644ad459f8d52 0x1a1c1a98765098a 0x1aa42cb800d0b3e 0x147c39586608b2f))))) (q (q (q (q (w 0x248c2dc853f00de 0x134c35586af10ce 0xb3c24f859f884e 0x165c334876506b6) (w 0x143c28b84448bb3 0x16ec337853f0c5a 0xeec03b8291073a 0x147c3f84445801a)) (q (w 0x123c22286610be3 0xd6c2ec8a9b03be 0xf941dd83eb0eca 0x19a4167800d07be) (w 0x342f844458b2e 0x49c05680328bb3 0x1df428c89d90c92 0xa44187805100b6))) (q (q (w 0x18cc49185d90cc2 0x134c35b86af0c36 0x22b42478a9b084e 0x11140b1810908e2) (w 0xeec1f583b305c2 0x114c00683df07ca 0x14fc1454033859e 0x341dd85bb0e6e)) (q (w 0xc141aa839d0cd6 0x11c40648a588517 0x19bc08e828b091e 0x341dd8291073a) (w 0x165c3348355059e 0x11160198687060a 0x242c174804d1105 0x47432b81270032)))) (q (q (q (w 0x32442386a889a7 0x341dd848f08e2 0x19a41aa858f059e 0x16ee01986870b2e) (w 0x16e429f851f0a09 0x134a2ecc00d0776 0x253c54d45f18192 0x22842f8846f08e6)) (q (w 0xa1c2ec87010e06 0x19842dd828b051a 0x163c1aa8305088a 0xecc1f780330d0e) (w 0xf7c1f283bb07d6 0x165c33482cf001a 0x16e429f8b028067 0xfea145c00d0776))) (q (q (w 0xfac1f283df0066 0xcc4354428d801a 0xece53e866b0732 0x1a1c1d982fd0d51) (w 0xeec23780c901fa 0x1fe42cb8669059e 0xfac1f283df0066 0xb3e247828d001a)) (q (w 0x341dd828d08d1 0x127c54d42cf859e 0x11c44ad877108ea 0xf7c1f283bb07d6) (w 0xa3423743b388a6 0x1fe4167835b0ee2 0xfac2cb86690066 0x341ef83e50776))))))) (q (q (q (q (w 0xd84343403388a6 0xa3622980fd0ee2 0xa3400683bb08dd 0x2e411e428d88ee) (w 0x9ec13c42cf815a 0x8aa13dc50b0a0a 0x8ae3438661060e 0x1a2410381ff0d52)) (q (w 0x147c1054207851a 0xeec1f285af04f6 0x81e1038553001a 0x14ac515891d04ed) (w 0x1984354820b80b6 0x1a240fa82070406 0x8aa103c2bb051a 0xa3434482070a3e))) (q (q (w 0xf942d783bb04f6 0x81e3548553001a 0x11c4064805b161d 0x6442cf422b8776) (w 0x4243448765093e 0x1322146c20701fa 0x132c1468471122a 0xcc47785af0776)) (q (w 0x341ef83eb07ca 0x1dc1ff8276851b 0xaee05d85310a22 0x1bfc00a88990fc5) (w 0xaec330828b00ea 0x166c35480fd0d12 0x177c239848f08de 0xeec1468a9b03be)))) (q (q (q (w 0xfac1f2803311de 0x56103800d07be 0x2734174851f0e41 0x1aa441482bf0e0a) (w 0x11bc064810d159e 0x77c239848f096e 0xf9401988ef0776 0x81c00683df07d6)) (q (w 0x1d600a86870b1e 0x1aa40efc2bf1299 0x1a244148705139a 0xeec23780c90ee2) (w 0x1a1c2c7820708a6 0x1332145c00d002a 0x1aa405d84271272 0x58c14584770d12))) (q (q (w 0x2a6c10385af0992 0xfac1ef83e500ea 0x17643304075801a 0x273430c87050456) (w 0x1aa418081df0cb2 0x256c06484770d12 0x81c1dd807508e2 0x3400a86870b1e)) (q (w 0x77c231865480eb 0x32434486a90176 0x1d424784710766 0xeec00a86870b1e) (w 0xac207001a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3456776133339973017135969551281424523145158662),(4,119860593524869),(5,11274756136),(6,1335409),(7,119860593524871),(8,77379554490087315038904480),(9,119860593524883),(10,7932757550916841758833),(12,10330428900450345598981),(13,19948973304261590716178453),(16,1044931881915957381),(20,8437774580403647658882075254358023),(21,8539917007906005832258872856985607),(22,1153061707239137463),(25,7932757550916841644097),(26,84929621543246900267909127),(27,92915846938711),(28,8187994172),(30,761166618121920564),(31,59380608024658),(32,127558450077831),(34,72846340884915190708404393),(35,968366839288701063),(40,10330428905398617710597),(48,77380661164101506740494489),(54,756695457309204614),(55,15973810273),(56,8620687650056965849453071414984708),(57,6752265023136403062824),(59,15099961385),(62,7584153682),(64,62870046294216368882516103),(65,4503227301542266204636248473313425),(67,22885007420),(69,972865490711117959),(70,13356032126),(71,1720444882482896927),(72,17181638825),(73,33854018603818425759678508),(74,62870636581021727692275848),(76,100615985504319),(78,12886237208),(79,140753059455129),(80,1044928031409627173),(85,29233155004771096109321830248753300217136857399302),(88,83572547723273),(90,4685864838678213533721),(96,15717068780756244143063044),(99,53332622852176),(101,10330428900450748276755),(111,25703694449),(112,119988322814684698729660420),(114,589388667770154085731277251956583409500200),(115,16321605477540953281576964),(116,1787965339506745350),(117,7584096350),(118,2292179711696147481845634343305264),(121,4685864838679824343071),(130,14362796201),(133,118209782292615),(136,963870386419859607),(138,9408708725652643831860),(141,6235715655576512020613),(142,3449113),(149,1842008535035191302),(153,65287897906426778783719557),(158,10478448724796764299284),(159,1153027620096835617),(160,7583735849),(162,77077323003654061233012889),(164,15571009699),(165,633893309312690445698806743186),(166,62126769250321),(167,160950945523586523114898718742),(168,67405731727066671241920652),(169,7181353014),(171,208914457567285),(172,140202632290463),(174,8301958157414907936913),(175,963862685005815845),(179,84628312538155611974737940),(180,118210453495967),(182,572010484828651540),(183,4353868500592926916630),(184,1080981569588084789),(186,14020966683637904154656),(190,140200014766233),(191,9408920465212465315952),(192,486445939864076308),(193,10330568525232933601287),(222,77380661308242536426627217),(230,4501514521223411597409),(234,2089201),(235,229255758225461),(236,25502408817),(237,2547799),(238,10330901836137660358676),(242,11363446580124630491177),(243,89464347867014655639887880),(248,8560068465856640852101),(249,8560081978304991903909),(254,3416177),(256,96716463925153882997776413),(261,756633877208154137),(263,11806208975238511108144),(265,11400479695804758941721),(266,8188157977),(267,1491011),(268,1144046258022760501),(270,28992069692),(272,140203303641303),(274,4353868498393568108569),(275,124823878523707421129621511),(276,160950945671164982053787009065),(279,8302034750497363517593),(281,8892375571561427640456),(284,11437553318590417379350),(286,1823994134176776196),(287,1032474032618992192763525079086),(288,118761684983879),(289,84628017358711491200753672),(290,34156176199688194714189870),(291,102266259734690),(293,12617964804669589348377),(294,2109509262572796317218077564633096),(296,1044952772636885145),(298,38386604798998067085049887),(299,9445818464106941382860),(301,508966138500522013),(304,123708011520153),(305,767558489734897463724165423142),(312,140203907358903),(313,860289795288826018),(315,1531254663188652057),(316,1144046262788145326),(317,1144046262318383302),(322,14610330271413866733609),(331,18610368442077862137924355328336510980),(332,277330607695589446404865884176),(334,51177427936564980627961963804627206150),(337,8892168410377017901201),(338,132503365992502),(339,1153027619291398205),(341,869296994543485073),(348,96717644530288698027540505),(352,1387141124581662756),(353,126034501659950163855482900),(355,11437373172956122243091),(356,163425616602537183589726994436),(357,2531348),(358,548888),(359,1823994134646661126),(361,62126769479721),(365,441383553364992020),(369,5903665252851260727429),(370,11437260579666835849238),(374,7748194942241508022840100198555692),(376,633898146455049148388202528925),(377,14905446628856175239223),(381,6752283041383941660822),(392,140202632290494),(395,124826092160020613624643610),(398,77378373749821968246628509),(399,69824827285535),(402,732894659248524227467590967313),(405,1477242807164018705),(406,11363487114170745634861),(407,72846082648514208631816216),(409,8301899612812734611484),(414,1720444882952839230),(415,262462633392378466706752110620),(416,9445746397715199426713),(418,3416146),(419,12685009052),(422,14610298723676822274079),(427,633902074024670957282156314648),(433,571992890495377446),(434,3113067),(435,869299743725289634),(436,139648446742549),(441,77379554359467529997664415),(444,10957834387133827555369),(445,104465886863513),(446,77378373745318368619258013),(447,77380661308244735986753693),(448,45083533844509),(449,26297162094878091974615047),(450,4381493223491685054086858595696774),(451,1144019871287656606),(452,1013431426018943123),(456,11437553318590417379366),(457,118209782292633),(464,1085495066498506915),(465,4685909891719199424567),(466,77380661294719090073788573),(468,7248609362),(474,12282306710),(475,3911083585281550499844),(476,84628017358724686145593364),(477,896305396087570564),(483,67073967824925),(484,77378373691277921869865113),(487,180327490592785),(488,96717644530288698296041501),(491,7248429116),(493,15053020595190753755202),(495,923326993851793540),(497,1585336895406874711),(498,932334193106534532),(499,508939747000229929),(500,24785045477063686596247572),(501,986377388634980484),(502,62127910428725),(503,80273342496875),(505,100066027552789),(507,9445818464106941358256),(510,193520556580881),(511,103064911087272209536065556),(512,1477237858892062737),(513,1022576859976990930252071092228),(519,3579060208551573512223),(522,115154169283418501283086356),(524,131401304367238),(527,9445602249538486378641),(529,140202833797318),(530,38387896309796550079922208),(543,2785371),(545,1013431976714576025),(548,436900846404632596),(551,7969961814377993674887),(556,84628017358716988960219143),(559,23019225192),(560,17114194089),(565,67103352950413652806238343),(576,999917878961954969),(578,4686004478309108006948),(582,67076048199709),(586,1585320401255530527),(597,84628386293598462681464849),(604,92369177747511),(606,1148540514956050484),(609,8194885795656482901276139723350048),(611,277332120402534598015944507438),(617,4694467495181492590953491597641408737154637846),(634,7969817686545936883848),(635,1603338648525545477),(636,4381532850569854018338797873340548),(639,3547423),(640,1049457474863030425),(646,1148550409419563174),(659,4686004478307631349810),(661,92362802372633),(662,1878034033720860697),(665,31435023041251325067313160),(666,8188166226),(667,14056991008397483425854),(670,9445818464106941120684),(674,1648379043718479918),(680,1144046262788087982),(682,9408663684156731105303),(683,2576145813759972875033059848003604),(685,77077323003628769311244420),(686,18777576772944822524385603081306554385),(688,13577312605488242499632),(691,77378373745327714468077713),(694,2150175607069896720337864199553028),(695,4685909891720340357152),(696,572008835561209876),(702,436879952126877704),(709,93697322468302865973043250),(713,3023177),(716,237501759889461),(721,123315119627687931564097602),(729,7748786679091591310113872567451711),(732,1720444884026638398),(734,62129655062545),(737,3579060208550902226973),(742,311992928795602618697113722910),(747,1148550409084084386),(752,72846082535902224762265757),(754,1144031963700273247),(755,534855084039688349279874744374),(756,1769950938648330244),(757,186922480082973),(758,468427692929449992),(759,3025518247261363159060),(761,1769972931565568044),(762,1842008532686258180),(764,15237582629113283747895),(765,15385052964824119943209),(766,549492487161913373),(767,16175079577),(768,648546935858503705),(769,9445746396616225054880),(770,4340826882620845479346713819234342),(771,3318029),(772,252219172996694036),(773,68010231796101449700802584),(774,3481957),(775,115465033918165533218979919),(778,11806353092076257058841),(779,132506252026009),(780,3514649),(781,3547417),(782,972865490711134341),(783,2891858),(784,3547421),(785,38387896309802597393875004),(787,19948973304261589440970756),(788,1008925627435770008),(791,1720444882482872351),(793,3547433),(794,14942340130748496445506),(795,126035018231857714196570165),(796,1783483730447679532),(797,15938536383717355175986),(798,1819512527466643500),(799,1842030525603495980),(800,1585320400987086873),(801,77380144799411770892746909),(802,7969754636151019479173),(804,89464347867010257324916761),(805,9445602263832338882705),(808,999917877820309556),(809,186922815430681),(813,9445746396615687774361),(814,38385793119740276307787796),(815,1720444884026613847),(816,756685010740740136),(817,864771401797632064),(818,25501900859),(819,7748672788607977055102741042888751),(820,1143994578694602878),(825,3547457),(826,1080944183911415920),(829,77378373745326065200660625),(830,1387141674270367769),(831,140202833617055),(834,14610298737421724516418),(835,819735405523927094),(836,684627416702812184),(837,1008886589873487968),(839,77380661164111952100982929),(840,196266382622749),(842,1153061707977572551),(844,8892344059559316570269),(846,972895730301067417),(848,228706002673696),(850,1540278906819895303),(851,77378373745318368619258009),(852,80273342496820),(857,77077323039690005949947956),(860,57180108226568),(861,10330428900450345598993),(862,69826572517412),(863,9371635123209427206198),(866,1765472634030112814),(867,1477242805553537049),(868,69825297309751),(871,8302030241950336262196),(873,1000352269719158943043713048608),(874,1153061707977334967),(875,1603340847951552553),(876,11363487114170745634852),(878,1080947480969355317),(879,7969700589106596290696),(880,11363464596172608782377),(881,117660026478743),(882,202317723344913),(883,17114603735),(884,10469515325),(885,6752265019837868179496),(887,209464213700706),(888,824242854582845492),(893,17181843672),(894,92916316717143),(901,869283249304879120),(902,824253300681728150),(903,1391679912071200804),(908,10330469446041131450385),(909,27985281084),(912,15100870713),(924,9445881489758954578080),(928,871587167801756670391388741664),(932,4501442438887274643485),(938,92369177813049),(939,160950341060667709701239373856),(942,1711437684972986421),(945,115463853326510728799461423),(946,711649014467035166),(951,17614096554156082120668583234478899241),(955,38387564029692099542048816),(960,53331682893849),(962,62126769184776),(964,115465033918161135642271766),(966,1144046262788145329),(968,1720444884026662999),(970,140754602959055),(972,12282257558),(974,11363446580124630286341),(976,57180443770888),(981,869296994543542434),(982,3984789486886149554208),(986,84626873656075871068520467),(992,756690502862307349),(996,2150098843603384418180325745795078),(1000,572016532814282784),(1001,100616857968790),(1005,2150098845719447346883892655210500),(1008,4686004479957905686560),(1009,22817251353),(1013,2150098843603716459575852614696964),(1016,70124449807176877095305348),(1017,1477242807164608520),(1019,12580949705037439074324),(1020,981897982155882520),(1021,1720506457818669143),(1022,16175079640),(1024,252219172996677640),(1025,767561212105392368128467787817),(1026,1080983771162443888),(1029,15089828501747556081668),(1037,11806425149670295011373),(1039,32038674249289998237229062),(1041,14093884496543291547703),(1042,2892057),(1043,29319919365771333220900886),(1044,1720444884563509310),(1045,1720444882952577055),(1046,1540295950055694358),(1047,3416141),(1048,925732),(1049,1148524020670759074),(1050,756683909819277361),(1051,77077323026176458423279776),(1052,3416421),(1053,14905541226988472623148),(1054,1148536666665377990),(1055,3383639),(1056,2810185),(1057,3383607),(1058,153521491862174761383691993096),(1060,1720444883153903647),(1061,3416445),(1062,549492487161872416),(1063,549498534677430352),(1064,208915732537373),(1065,4685720721840937361433),(1066,84628017358724685541613588),(1067,4462669916623847844076646281920645),(1068,11363464596172743024681),(1069,106692389477358200485765142),(1070,92362802389045),(1071,9445602261084499345567),(1072,12752183471),(1073,22817726484),(1074,999917878961758361),(1075,3383679),(1076,864783497632882741),(1077,69826572156964),(1078,23690428529),(1079,9371765728147973546037),(1080,3025405655621411454984),(1081,77380144655277889642840224),(1082,4501514521223411597392),(1083,93089501971846011145134105),(1084,1860118046267154519),(1085,7584153687),(1086,5755915627436295004182),(1087,3121473),(1088,9445881514501254799550),(1090,65287639638491247896166430),(1091,77076142159802075190575246),(1092,140200686051497),(1093,38387896309803697107091488),(1094,15237560108916392214578),(1095,3121461),(1096,15053020599039849799746),(1097,1153061706769375391),(1098,195720049745956),(1099,140203907678424),(1100,3416405),(1101,1585329197751148561),(1102,549498535146913828),(1103,127556637876393),(1104,3514721),(1105,176478126473248),(1106,2785367),(1107,208915396993069),(1108,314473645684251975838515740710),(1109,3449173),(1111,1153061707239055519),(1112,4026949652),(1113,3137857),(1114,869283249036443676),(1115,228706002534470),(1116,1013428677844263110),(1117,8191345273908451557523),(1118,160950945671164982053786910752),(1119,96718751334929821461717024),(1120,262470492037476332793191841836),(1121,9445881489758954447001),(1122,4685864852974146412566),(1123,32989107363860),(1124,1148536666664984729),(1125,3416373),(1127,3025518258807913086996),(1128,972861642218151945),(1130,468428242819514388),(1132,118210788794518),(1133,4686004472810677190688),(1134,96718234826097957221507104),(1135,22817431572),(1136,233100022153245),(1137,53331682918420),(1138,3514709),(1139,725163659089150004),(1140,1085473624411111560),(1141,725165861937872960),(1142,140203907547305),(1143,981897982156210240),(1144,1657386792661680169),(1145,77380661308242536426627225),(1146,1044931881915711623),(1147,9445818439365110866080),(1148,69824491782164),(1150,968361341395042451),(1151,1010265461698437987236273733664),(1152,314456417236916848212670988320),(1153,4501275800752655581204),(1154,210562987048992),(1155,531476438914875412),(1156,15348200035464847687728),(1157,93696104730989123407650835),(1158,38385793119740826197835814),(1159,1085495068109234342),(1160,4501491973534769365021),(1161,77379554359460933263442077),(1162,106115154305174),(1163,869298643609600157),(1164,4685765762786892644384),(1165,11437553313092724842521),(1167,28790415380),(1168,77379554463065167384281233),(1169,3449161),(1170,468427693869367304),(1171,3137847),(1172,2924853),(1173,208915397091373),(1174,77380661308229888955900061),(1175,1153061707440439455),(1176,1603343596998959140),(1177,25703735356),(1178,549492486222348320),(1179,11363464596172743024676),(1181,140753059455191),(1182,508951841896570909),(1183,77378373722804218773110941),(1184,77380144655275139454468253),(1185,84626873593024926529536017),(1186,93696104730989123407880230),(1187,93696104744503220824875046),(1188,96716463916146682937737233),(1189,1013416029299327124),(1192,1603468391569227796),(1193,556755289949473956031980390317309925965830),(1194,27985281128),(1195,6235715653377287422097),(1196,549498533670461469),(1197,67103352950414751847989380),(1198,59380272168980),(1199,89464347826480609927438374),(1200,3449189),(1201,572010484829044801),(1203,195719646748708),(1204,195719646847017),(1205,16175079639),(1206,4685909879624235917343),(1207,3448883),(1208,968374535467483233),(1209,8892199938872273272989),(1210,572010483352510495),(1211,160950945671164982053786877972),(1212,725166955476254736),(1213,193521630584864),(1214,1585329197751476249),(1215,8892199938872273248409),(1216,4685765761687112572960),(1217,36876222287734175758221344),(1218,1157564750667579456),(1220,77380144655277888233537695),(1221,77379554463065167451390111),(1222,77378373754328316653076637),(1223,9445602257235269116061),(1225,11363446580124630458388),(1226,25502367857),(1227,10469187605),(1228,3121493),(1229,118761684983831),(1230,3121172),(1231,77380144799408473029337248),(1232,132506252402857),(1233,20737130516),(1234,22885122161),(1235,1477273042123391001),(1236,77379554476576516559077533),(1237,4362510361),(1238,67077793267732),(1239,3025536274855891451933),(1240,9445602264933595340957),(1241,22817447961),(1242,1787965337157812228),(1244,1153049062318211169),(1245,869283245211238424),(1246,9445602263833278390417),(1247,9445818439364976550033),(1248,981897982156128310),(1249,180324604911641),(1250,1144014369366417449),(1251,11275149364),(1252,2785429),(1253,79171347423284),(1254,3547447),(1256,141294559559732),(1257,1013429776952729733),(1259,2393485284176568275008928950255638),(1261,1387138925356941337),(1262,3547445),(1263,572010482547023901),(1264,62870636594536924620849285),(1265,105564390883353),(1267,7449665575),(1268,140202162249881),(1269,84628017399257631876653064),(1272,14905446628855839596585),(1273,15348263093557152038974),(1274,1477242807163953160),(1275,1711563578719141948),(1276,983009018435187404163063734297),(1277,549498535147077702),(1278,1153061705091522735),(1279,4501514520123631337520),(1280,96718751334932021088870425),(1281,4685981960860726853680),(1282,3416124),(1283,3481969),(1284,279807093712985205292776423456),(1285,7969862720892540469396),(1286,2924841),(1287,100059920670745),(1288,105565330546713),(1289,15975132598552018321433),(1291,3481929),(1292,2695449),(1293,92368640614409),(1294,2793753),(1295,2109509262572796326225276819390472),(1296,1585320401457127455),(1297,1153061708312879287),(1299,208915397484604),(1300,1153027620096704575),(1301,10920724722354997215240),(1302,25501859891),(1303,1153027618216861757),(1304,12282151047),(1305,7969709598505209872532),(1306,29319919505397767626555414),(1307,1585320401456848921),(1308,8855256897381701705751),(1310,864782941971464232),(1311,1585329197751574560),(1313,92363339276341),(1314,140754602672239),(1315,1148541614534877334),(1316,30789882757149),(1317,963870386419851397),(1318,1080943079768596521),(1320,38386604799000266108305439),(1321,262463237744553761983627837444),(1322,25502408764),(1323,8855121781692070961176),(1324,10330428905398617710614),(1325,195720653897826),(1327,1080969466973855761),(1328,208915733028924),(1329,65289927183388373549236359),(1331,27985248333),(1332,9445881516150992011440),(1334,11806488200064876871712),(1335,11806208973589243494431),(1336,96716463898127886784397343),(1337,23891632232),(1339,19647332235247982129446937),(1340,981902380337037398),(1341,15975132591953740505093),(1343,27984928821),(1344,1400689309610598431),(1345,17114734814),(1346,549496333506289705),(1347,572010485298724896),(1348,122408425186410819356295234),(1349,119688342092277903713206338),(1350,14093884496544365264951),(1352,1085473625552068770),(1354,27985322088),(1355,229255423000674),(1356,7969754636150751019153),(1357,1008926177124515936),(1358,1044943977416294534),(1360,15237582629114894729278),(1361,3137618),(1362,1720444884563640414),(1363,7895918079571503816727),(1364,195720049868877),(1365,122060287959111),(1368,1148538315999994054),(1369,69826371133527),(1370,17114710248),(1371,1711434935858372661),(1373,3137623),(1375,999917328065290399),(1376,508963939074711605),(1377,35666890770368059538669590),(1378,1720444882952658999),(1379,59380607713300),(1381,140203303641304),(1382,28790374420),(1383,127558449897625),(1384,71946858757142748189193566066825379881),(1385,122060287959175),(1386,58337607564905675761115289),(1388,140202229637303),(1389,123709487833241),(1391,127557778612359),(1392,77379554490089514531528857),(1394,140200686051478),(1397,193524851810398),(1398,269902968419197937927569391660),(1399,77379554481079565961142425),(1400,1153061706366836926),(1402,140753663361193),(1404,15975150614599996686372),(1405,8302030241949530955840),(1406,119687567288493311217205314),(1407,11437373172956055117849),(1408,1013429226996031622),(1411,89464347826480609927438344),(1412,69825498636343),(1413,972865490711109768),(1417,1477237858220974087),(1419,208914457526331),(1422,127556637876359),(1423,1860051524471373874),(1424,7969754636150751002769),(1425,869283249036984348),(1427,111225344855152482161532969),(1431,119860593524788),(1432,77380661164111952570761376),(1433,981897982156013608),(1436,100065759117333),(1437,123155503644693),(1439,10470227989),(1441,195720653897764),(1442,8264848494286016135264),(1444,9408852893622244491421),(1445,1013398437112578076),(1447,1013398437112283152),(1448,1324092927747874822),(1451,1842008533156143110),(1452,115457101795695841719599151),(1454,262463237744585288282276012038),(1455,1044931882117308582),(1458,1013396238090027156),(1459,8302007711304795758740),(1460,17113677876),(1470,53332622852128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562868 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123c25a80eb1535 0x341ef83eb07ca 0x11a203ac0150cd2 0x341dd807508ee) (w 0x1fcc08f84d480eb 0x109c0fe86790d5a 0x1d4344811f8a26 0x58e2c0899480eb)) (q (w 0xf942ad80751535 0x19a400683df07d6 0x34c4134075802a 0x123c26287650322) (w 0x3240c2882683bf 0xb417b83ab091e 0x231c19085d306e2 0xddc08642078176))) (q (q (w 0x1a1c0ef84710622 0x1d41dd86a9040e 0x23bc00a86690232 0xf7c1f583e50066) (w 0x123c0754075801a 0x1fe423b895b021b 0xeec2118a9b00ea 0x341ef83eb07ca)) (q (w 0x198200ac0150cd2 0x7f445b4075806e 0xb544fb41df884e 0x20e4425844d09f6) (w 0x50435442079132 0x29e41f7851300ea 0xfac1ef83e5002a 0x64c12a4015801a)))) (q (q (q (w 0x19cc30d80aa80eb 0x15fc01f40ab860a 0x34c255403f8b02 0x95601f85a48457) (w 0x52145c5d106fd 0x19f2146c8050012 0x2372109c43d0426 0xb7215dc5ad10fe)) (q (w 0x1b8216ac9a31162 0xc46465884b145a 0xe7a1bfc1ab1291 0x26ba0c9c28f0326) (w 0xf9621e83b38676 0x20e41f5c895088d 0x17c47a43ef9132 0xa7e14f891680bf))) (q (q (w 0xdfa1fdc3311179 0x28d21bfc4291146 0xec2222c497083a 0x105c23444638502) (w 0xf0c45c44ab8a0a 0x2cc19d82de89f7 0x165e19487ea8ab7 0x67e19b819f073d)) (q (w 0x256219bc4ad08d9 0x29a22cfc5830b12 0x1ba415d45bb8baa 0xd3414182b88577) (w 0x29bc0ba89f90c72 0x1ab4339861b1096 0x131426787690d6e 0x6a43e387bf091e))))) (q (q (q (q (w 0x23044f88a708507 0x1254210841d0c6a 0x1adc332817509aa 0x186430d884b0ce2) (w 0x10fc34245d58c26 0x176644c8421083a 0x19cc0ba834d0739 0x27c42ec84d50d6e)) (q (w 0x22421a6c84b0cca 0xd3435684d5092a 0x2964068823d0bea 0x17544fc80cb00a2) (w 0x2a2431e40518352 0x3c423740cb917e 0x8f624c8a8681a3 0x120c20583f5165d))) (q (q (w 0xd241bd8768869b 0x208c2db808f0f76 0x1f0a24ac58d0b3a 0x24cc56245d58f42) (w 0x2a44d645d98dd2 0x11e436487bb16ce 0x123c3e6859d087a 0x1f2c0dc834111e6)) (q (w 0x2b6c3e184790bfe 0x17de29885348be3 0x10f42ff87cb0b3a 0x3b2316cadb0f86) (w 0x2cbc14884890dd2 0x19fc20683490f7a 0xfd429885c5125e 0x18b43e684bb09c6)))) (q (q (q (w 0x1e9439085f10836 0x1f2c0dc87c7007a 0x11e42cd85110bfe 0x1b42076cadb0f86) (w 0x10c459745f18e36 0x122c42b4431886a 0x7409d43e187c2 0x3140e2847902c2)) (q (w 0x22ac45287c2803b 0x169459786f309f6 0x1ba400e848b0912 0x167429884790642) (w 0x1f0c0478768803b 0x1bb407e80f510ce 0x743bb85a70f76 0x167429880770522))) (q (q (w 0x23e289803c803b 0x19143a741618f8e 0xd4c1cd81850312 0x2b6c07e87690f76) (w 0x4ea1cdc1610f86 0x8d43898025039e 0x18b60338281052a 0x169c37c86730735)) (q (w 0xe6e316859d0a62 0xe6c37481c50c89 0x1ef423c801d0f4a 0x2b2c3e6401d959e) (w 0x7623c801d0737 0x742d3c5ff0f95 0x1f0c14a8a50803b 0x11b438987690dd2)))))) (q (q (q (q (q (w 0x136c0e781b9038a 0x11e42cd861d030a 0x1f2c00e8acf0f7a 0x7623c839b0bfe) (w 0x1406283e10d9d 0x4ec011809a8737 0x1c4c0e780630872 0x11e430b87a5051e)) (q (w 0x147c3d2428f8502 0x1f2c32bc2910c5b 0x2b1a147c01d051e 0x1a0e05480c50dd2) (w 0x1d3c07687950735 0x19cc3e6819f0ba2 0x1b9421586db1406 0x18c03387130e42))) (q (q (w 0x1a0c14784790276 0x67e00e85110a62 0x1c4c37485f10dc9 0x67c147c1cf038a) (w 0xe2a0cfc5a70a62 0xec41d783470632 0x17143e68a030502 0x13ec234839b09fa)) (q (w 0xe6e30e851101fa 0x169e3e1843d0751 0x11e400e85110736 0x17fc3e5853101da) (w 0x1ef42ef83410836 0xe6e265819f11ce 0x14c400e85110b4d 0x37e06f882a8b4f)))) (q (q (q (w 0x1f343dd85f18b3a 0xd342d3814501fa 0x17fc3e5839b091e 0x177c30e80ed0ed2) (w 0x132c0cf87bd11ce 0xaec473414588f2 0x67e26581c5030a 0x258427985850a69)) (q (w 0x14442ce89950de6 0x1e8215dc531003a 0x274c3e1871300b2 0x13a425784b50836) (w 0xaec3e685d109c6 0x144423c8077033e 0x18b42988145003a 0x146c3e54145803a))) (q (q (w 0x7600e8145033f 0x144428d887b0f95 0x174423c859b0f86 0x1f2a0a2c7cd096a) (w 0x10f42ce851b0bee 0x135c2cd81450577 0x37c3e5434d88f2 0x167425b87690a36)) (q (w 0x135c24781450b36 0x37e1a687c308f2 0x166c06f85010f75 0x11e426b834d0f86) (w 0xd3623c850081bf 0x62448c83b50e41 0x2b3c3de835b0dd2 0x1d3c25b8769069a))))) (q (q (q (q (w 0x743dd86f1028a 0x1ba449984948737 0x123c0a28acf0f7a 0x1f0c15d839b0f86) (w 0x67a1cdc1450736 0x177c07687690be2 0xe6c2ec87bd159e 0x17521cdc145091e)) (q (w 0x2cbc38984ad00b2 0x106c2198439138e 0x176c3d284e90c06 0x71406f84790c2e) (w 0x208c2ef87bc81bf 0x123c2f8876901da 0x1f2c4ca86ed10ce 0x5142ce839b01be))) (q (q (w 0x113c43187c289af 0x4e405480c30d52 0x135c3dd86f116ca 0x1f2c4ca86f31156) (w 0x11e41cd81c501be 0x37e0a2859d003a 0x281c2cd85110ac5 0x14c437485ad0dea)) (q (w 0x71420d8713052a 0x138c27087bd039e 0x1f2c06f84790886 0x132c14788e6828b) (w 0x15fc54b428f8a62 0x158c4ff839b8da2 0x1f2c298829509af 0x10ea270c41b0a22)))) (q (q (q (w 0x1e92206c5c5081a 0x1f3450182610526 0x1c4c27087bd081a 0x11e42cd85110a62) (w 0xa3c1a083f50836 0x9860a280df0f96 0x18bc1c585010f85 0x219c1a483470632)) (q (w 0xa0437683af0762 0x16bc2ce8a03132a 0x144407687690a62 0xd0420d84790b36) (w 0x1942076c0df051e 0x14442e2887b09fa 0x37c3e584790b36 0x3b432b87bc8527))) (q (q (w 0x122414987cd1406 0xd0420d82610862 0x11e42cd8511051e 0x1f2c298814501be) (w 0x51607886a881db 0x3b2130c46d15a6 0x3ec0a240ed8bfe 0x14c421e8534828b)) (q (w 0x1f3413087c30b3a 0x3b42ed87cb0ba2 0x7623c801d01be 0x21d206fc0c316c9) (w 0x3b629885590736 0x91a130c05b0af9 0x1624223428f84fa 0xe2e0e387128527))))))) (q (q (q (q (q (q (w 0x11b4083810112b5 0x7ac05c824c8737 0x13a42568430849b 0x122c597440d89c6) (w 0x72420684891242 0x139c0e98712881b 0x14ca0e9c41b0856 0x20da218c42b031a)) (q (w 0x1e8420d81d30d66 0x354438874f0396 0x144c3ca867f0ed2 0x16c2e881d50f96) (w 0x35621e801d0e62 0x1da44f589550c25 0x1dc2898531037a 0x6f60a6871300b6))) (q (q (w 0x106c4d38593164d 0x14c406a87bd037a 0x17440ea87cb0a26 0x356106801d0e62) (w 0x35606a86e70f85 0x174406a80910f49 0x6f6084846c81ab 0x14c42898aab13f5)) (q (w 0x11cc2ce85df03a6 0x2cfc0c3880083a7 0x16f4389840d0e9e 0x1e94390873100b6) (w 0x177c00e85310122 0x61e25b876908e6 0xa3a06ac47301a9 0xc642ba857304ba)))) (q (q (q (w 0x11cc01e87c284bb 0x177c048428f8f8e 0x12b621c86008877 0xebc1e5825d0242) (w 0x20fc0df83730496 0x1a5c34687690c36 0x265c43e86530952 0x1eec06d82f10e9e)) (q (w 0x7543e6858d020a 0x144c21e87cb0566 0x11cc14787c30a22 0x742ef87310876) (w 0x111a090c7830e42 0x16d4455824b8af6 0x28142d486ff0de6 0xec41d783210692))) (q (q (w 0x1ab43a044e18b3a 0x111c29a88990a5e 0x272c3c044fd8b3a 0x11dc3b487310376) (w 0x10f444587c3093e 0x13840c284fd0af6 0xacc2ce806f0a7e 0x15f62ee85210b36)) (q (w 0x1f822c9c1210f8a 0x13840c284fd0af6 0x1da424f806f0a7e 0xacc2c9874f131e) (w 0x1f143c185dd0a42 0x3dc23844fd8242 0xef439887c30ed2 0x47c01e848f093e))))) (q (q (q (q (w 0x1f1c28980eb03be 0x167443683e2823f 0x13f408f87ca87c7 0x1f1208fc1210f8a) (w 0x13f65b4812101d6 0x144c2e2853f01d9 0x13f424781d50f96 0x109c5b444fd8ba6)) (q (w 0x1f1408f87cd09fa 0x4342e2411f8242 0xfc10889fe821b 0x14c421385191062) (w 0x1f2a108c7a5007f 0x1f140ea84fd807e 0x24122c9c7a50242 0x127c27085b9030a))) (q (q (w 0xdbc1b38769055a 0x187a156c7830692 0x1f84267836f8af6 0x62c4a0874e8b4f) (w 0x1e0c24f85a7030a 0xdec084847a8b8b 0x146c2cd85c50ed2 0xfc3e582ad05ee)) (q (w 0x1f343d281210f8a 0x166a156c53f0b26 0x11dc108819f833e 0x1eec25c8b090f86) (w 0x1f142c987cd055a 0x5a43b442118242 0x164e28d806e855b 0x4843e2803f0f96)))) (q (q (q (w 0x1da201fc2110f4a 0x8463898191083e 0x1e9401f85dd09f9 0xfe09087c5023e) (w 0x1c4a08fc43d0891 0x6140ca83430d1e 0x38c2e18ac30e9e 0x20cc1b887690f76)) (q (w 0x47a090c78306ee 0x1cc43a78b3f033a 0x4844d88768833b 0x10f4398819d044a) (w 0x36c2aa87ba8243 0xdd42a785c6833b 0x4843e242258ba6 0x1e0c11289170ba6))) (q (q (w 0x250c38941218f86 0x24b43d2868f0ed2 0x186c0908b490396 0x174c01f882d0d46) (w 0x6743c18225122e 0x4861c687c30e62 0x71c3e2855d0e25 0x14fc29885150396)) (q (w 0x288c3e583ab0f4a 0x1eec0ea83711112 0x245c2e9803f0b22 0xe340ce8783044a) (w 0xf6c16385f486eb 0x934533884303f2 0x14543098611108a 0x1f2c0c6894300aa)))))) (q (q (q (q (q (w 0x128c3d282810e26 0x244c2b38a91094e 0xd241b587691692 0x17241d287c50f76) (w 0x4842478115005a 0x1efc398819d06ea 0x174c01f838d0f8e 0x1e0c3e18225122e)) (q (w 0x38c2c88ac280ab 0xdc43b487bb032a 0xeac08a871306ee 0x740e187c50d1e) (w 0x10f4112891700aa 0x1563e185d30f06 0x175c28d83f70979 0x174c3c185471506))) (q (q (w 0xf22090c055022b 0x11b2112c1c30e72 0x1b6c24789cd0b16 0x158c50485830aee) (w 0x1c4c216819513fe 0xfc1a4836b0556 0x3543e288930ed2 0x166c28087bb0a22)) (q (w 0x1f2c02a853108ee 0x174c11282810242 0x9d448b424d8f06 0x89412685c70756) (w 0x9362e987830386 0x281c52285310abd 0x1c4c216889b0d62 0x1e0c48b83ab038e)))) (q (q (q (w 0xa0409087cb0ba6 0x3543e2824d0e62 0x9d62e989fd00aa 0x1c4c44d88250455) (w 0xaac3b487bb0f4a 0xdac1bb83710f56 0x1f2c01f878304ea 0x15406a87c50242)) (q (w 0x1a82115c24d0e62 0x1da40c8827583fa 0x934398822b131e 0x3543e281210f96) (w 0x1562e9878300aa 0x436076853f0219 0x1f2a090c4270a26 0x1f142e98121022a))) (q (q (w 0x109c08640d581aa 0x4563e58519021b 0x1eec3b484bb0059 0xfc02d83b90486) (w 0x1f0c02a874f0ba6 0x144c3e5402d81aa 0x1e94147812183aa 0x11ec34b861b005a)) (q (w 0x1d3c08c89970ca6 0xb606a87c300aa 0xf63e381210079 0xf43d281d50229) (w 0xb4398801d0f8a 0xb606a87c30ba6 0xf601685d30df5 0x1da421e8b3f07d1))))) (q (q (q (q (w 0x1543a7803f0cfe 0x7439880d50f86 0x1f1400e8731033a 0x15606a87c3071a) (w 0x174c2cd85110219 0xb401e87cb00aa 0xd741af833e805b 0x1aac29d88670b6e)) (q (w 0x167426787d1109a 0xef44e1403d8b1e 0x35627b83b680ab 0x18d43658a5b0a89) (w 0x43655487c70f7e 0x43430686f51329 0x213a086c5410b3a 0x195208ac59d0b62))) (q (q (w 0x161c08a82e703fa 0x109c2a1858f021a 0x124c427410d8a62 0x109c298859d021a) (w 0x1f2c01687cd007e 0x77a086c53f0b26 0x4862878115877a 0x67624784990ca1)) (q (w 0x1f2c08681f50241 0x67a086c53f0b26 0x1bea090c53113a2 0x7343e5419f8bba) (w 0xe340868121033e 0x43601687cd0b3a 0x123c24f81bd0ed1 0x1eec01687cd01d6)))) (q (q (q (w 0xf8c3e1410d821a 0x43601687cd021a 0x486086819f0f95 0x166c2ee85150f95) (w 0x2d7a090c1210a22 0x144c08641bd8476 0x1f2c2ee8af4821b 0x43609087a5021a)) (q (w 0x1da40c2849f0b4d 0x1d3c29f898f09c2 0x1f343c1857d0b26 0x4862ee82b3005a) (w 0xd0c0e6c54b0a79 0x10a4108422b922e 0x1e0c3e38925007a 0x1f0c23b8731071a))) (q (q (w 0x43401687cd1612 0xa8448b403d8e9e 0x263c0d882119312 0x1d3c01e849f0ed2) (w 0x1cc44e3805b04c2 0x1e0c58487c308ee 0x43401687cd007e 0xf609087a50bba)) (q (w 0x126424f82ad0f85 0xf43dd802d0f9a 0x10a41c589728487 0x16c13089250e9e) (w 0x271c3d2803f0f06 0x90c01e87bb0242 0x1a3443c8592807b 0x11dc3e1843d088e)))))))) (q (q (q (q (q (q (q (w 0xb43e6803d0e62 0x16744d2403d821a 0x4862c286ee821b 0x14c42898447132a) (w 0x1f2c086c10d0b3a 0xb43e6803d0487 0x15ac29f8aa4807b 0x14bc20d87cb10ce)) (q (w 0xaec3d0807d0d1a 0x16c4e384470a6a 0x1b243dd81050f4a 0x163422985df0b3a) (w 0x74398802d0f9a 0x1f621e803d0f8a 0x93649f829f0cf5 0x67a130c549165d))) (q (q (w 0xa3e01e87c508e6 0xa3c3e5818703a5 0xb43e6803d0f8a 0x10f42ce8534830f) (w 0x1f3429881870f86 0x95a0e9c7cb005a 0x2cfc321848904c2 0x285c1ea8455024a)) (q (w 0x1a5c34984e50c36 0x123c3d084470836 0x1cc402d8517087a 0x1da40df801d007e) (w 0x61c3e1807d0952 0x1f342ef81d30a36 0x98601e87c5005a 0x97406d84ad0c11)))) (q (q (q (w 0xebc3dd874f132e 0xdcc159885f0bc2 0xfc3c182610f4a 0x1da40df801d0e62) (w 0x61c3e1807d0952 0x1f342ef81d30a36 0xb601e87c5005a 0xf61dc8a1d10c5)) (q (w 0xfe029804d1369 0x1f621e8499018d 0x243a0c3c3551519 0x91436241d38406) (w 0x19942d2892b0be6 0x5ac2dc840704de 0x1aac27f884b10ce 0xd6c26886b70d5a))) (q (q (w 0x21920b5c59d093e 0x9941ce426188ee 0xd542c7818709a6 0x42439887bb060a) (w 0x3240b5876904c2 0x167423e87c70f7e 0x219c35b86730d5e 0x1da20b5c4d50d56)) (q (w 0x6a40cb873104c2 0x9be25f876884cb 0x16da080c1010d51 0x174040428f8b66) (w 0x20e0d7808280bb 0xa8624e841d0999 0xbe2032c06513c1 0x41c08042ab8206))))) (q (q (q (q (w 0x41e24f8a368203 0xbea01dc03b0101 0x206101851d03e2 0x27da0f8c1a70d75) (w 0x156436888391096 0x9e2156c5310a26 0x3141f0427d84fa 0x254215dc1c5000a)) (q (w 0xb1e41c88990a62 0x94e18c825304e5 0x8ca139ca1b0249 0x11dc128423380d2) (w 0x4241da42518a3e 0xcfe00a867485f7 0x1e7a1a1c3c51639 0x2f4458400d801a))) (q (q (w 0x29243ac436b9492 0x29243a643758f86 0x1d7c1f2880c8717 0xba45a882ea874b) (w 0x40e08183b48757 0xede19e826d1549 0x321e2c7f70899 0xe8400643e183aa)) (q (w 0x98625f82608743 0x8ca1f1c0fd11b1 0xbfc40142338a42 0x9de186827687d3) (w 0x82a186c3c30955 0x94c12e420b841a 0x3e607c8a6284a7 0x24a12ec33b06d5)))) (q (q (q (w 0xc1c1dc40938a4a 0xdae1df8444860f 0x112040c0070101 0xc2411440458476) (w 0xe2e005838a8453 0xdfa1dcc0570861 0xc3c028437f8356 0x6166800080a3)) (q (w 0x1fda072c59101c9 0xda43b0844b0676 0x167c1d944078f9a 0xb2458f83da885b) (w 0x36406780db1016 0x148c2948237156e 0xa3a067c80b07b6 0x168c36683db0942))) (q (q (w 0x8de1dd85e681b3 0x4a409380d716ad 0x17d45ab87b4851f 0x14e1478053009a) (w 0xa3e15f830105b1 0x26ea10dc2630435 0x21da131c119063e 0x3ec34542c98676)) (q (w 0x1224570443181e2 0x11262e885c8888b 0x27c436982f30739 0x19cc22c8855059e) (w 0x444c542f38c36 0xc54049447d896e 0xba451782d8862b 0x286409244a1857e)))))) (q (q (q (q (q (w 0x2c82195c0570656 0x145c58344a3839e 0x12a607a8914894f 0x284a255c5851599) (w 0x9dc16d86970b0e 0x235213bc0bb03d2 0x121a256c8cf0b0e 0x1ba0a3c1470912)) (q (w 0x29ec34b44bd8a8e 0xc3c4fc44bf9016 0x11d40788a46899b 0x134633c89f488eb) (w 0x1386106852b04ed 0x145c2c28aa901a9 0x13de27087c281ab 0x202c025803508b1))) (q (q (w 0x17ba01ac0b916ae 0x9ac01a844b097e 0x23044f882b904ce 0xc3c0d483db0c6a) (w 0xd62488497087a 0x1f342e788af0f75 0x123c24c87cb05e6 0x133c51f86650ed2)) (q (w 0x239435686f70c82 0x1efc3e386971132 0x10f4223830f0352 0x23c45b4404b8f86) (w 0x1f3413686b1140e 0x2bf445f82b9099e 0xb3c4da863d13e2 0x19cc30d817508b2)))) (q (q (q (w 0xc3c0d487bf0f8e 0x112c05c80ad0096 0x99e3e18665087a 0xae4460826d11e1) (w 0x2a0c33887cb02ea 0x26d44f884590c32 0x124457e87cd0c6a 0x133c2478499092e)) (q (w 0x199413386b70db6 0xc3c0d487bf0f8e 0x112c05c80ad0096 0x133a133c7c3087a) (w 0x186c45084590ada 0x2e413386f90dee 0x1efc3e3844b015a 0x1f0c21e830f0352))) (q (q (w 0x2d5c09142678096 0x125c248845507b6 0x11642678665006a 0x186c35686f702ea) (w 0x1a5c44c88e50ce6 0x1efc3e3804b04ce 0xd63e1830f0352 0x19cc53688970f99)) (q (w 0xb43de86650df2 0xcd429d87ac8097 0x124447f41758512 0x145426b4267899e) (w 0x14544aa426b8a62 0x279c47842898a62 0x19e436886491386 0xa2414885150c56))))) (q (q (q (q (w 0x109c3e2801d0e62 0x1352135c29104d6 0xb43de42898352 0xb3e5b4826b84d6) (w 0x79c179c43f0edd 0x1bfc31988990c92 0x112e02d85170e0a 0x230448f863103cd)) (q (w 0x16d432f8b5706b2 0x14fc0fa844b01b2 0x16c28b85050a16 0x1f1c1e083bd0b3a) (w 0x14d20f3c26b0f7e 0x2e406743598a72 0x20fc21f886308ba 0x19e433b88991096))) (q (q (w 0xd643df81e71386 0x33e2c6859d087a 0x12944e1884108ad 0x10f42c680cf077e) (w 0x1f3428d896b0f86 0x1f2c01687bd059e 0x16740c340cf84d6 0x143428487cd0a7e)) (q (w 0x1a6c37f845d077a 0x7d41a2802d0f7a 0x79e3dd859101b6 0x275a225c26b0f95) (w 0x99a162c327058a 0x7ec22ac8a112a6 0xa1c15c814f0ce2 0x53e0d4859101b6)))) (q (q (q (w 0x164406d84550ce1 0x99c26986ae83f7 0x6a4162881b0c7e 0x283c0a780db0b22) (w 0x1efc01687bd0f76 0xac0fd414f8f8e 0x6a40a7866b0cde 0x1ef450787bf0f8e)) (q (w 0xae3dd80db005a 0x1f1c135808f0f49 0x76c0f382e4811f 0x36c21e87cb0a42) (w 0x1ef43dd8a0f06aa 0x74398808f005a 0x1f340478b68829f 0x114c082814f03b7))) (q (q (w 0xc9c0d28918829f 0xabc15141e7869e 0x14fc29b8b1683f7 0x7ec2ba85730a5e) (w 0xd3c0f387130872 0x1cc43c18313064e 0x23c3e585db003a 0x1ef42ce814f0e42)) (q (w 0x1f34067858d005a 0x74398851b03aa 0x1c843d2808f0f96 0x2cfc47c408f829e) (w 0x33e01687bd0dd2 0x53e047896b0f85 0x1d3c37480870fc5 0x14c40a68713081a))))))) (q (q (q (q (q (q (w 0x74398802d0f7a 0x1f2c04787c308e6 0x53c121401d829e 0x7600e85d10f9a) (w 0xc14083849f10b5 0x51408087310ed2 0xb43de83550192 0x9ba043c01d0f8a)) (q (w 0x1f32047c265032e 0x6bc032410191da 0x106c2148713056a 0x24643a7833502d6) (w 0x98439883050e92 0x123c24f846d0ed2 0x16742c78355084a 0x1ef404781d50f9a))) (q (q (w 0x19600e87c5005a 0x21c236848f0849 0x23c2ce858f06aa 0x743e2802d0f7a) (w 0x5360ea87cc828b 0x2ac2032c065028a 0x45600e87c5022a 0x1f2c08a810d0f99)) (q (w 0x127c212406580ca 0xf0c0ce4115832e 0x8fa0a2c01d0f8a 0x184c3088b57044e) (w 0x1cc418280530c12 0x1ef423680c901ee 0x1efc3e383db005a 0x12740a2800907e2)))) (q (q (q (w 0x19446d8425091e 0x163c1aa81150ed2 0x1ef400e87c50b3a 0x3dc08d4065805a) (w 0x68c398811b8e9e 0x4543b480650352 0x1f142ce858f06aa 0x19601687bd003a)) (q (w 0x68c398811b0ed1 0xb43de81a9032e 0x1f1208dc01d0f8a 0x23b43e5801d04ea) (w 0x19608d80650f9a 0xdbc0a2c35b0229 0x167417d8769020e 0x1f142cd85cf0f9a))) (q (q (w 0x148401687bd003a 0x743e282750f96 0x53e03287bb0236 0x1bdc3e58a550201) (w 0x238c37488e5084e 0x4dc05480c508a2 0x53c39880fd00ce 0xb43de801d0f8a)) (q (w 0x19603287bb0236 0x19408581030d51 0x3ac12081de8203 0x21e043814c8207) (w 0x4043dd806508da 0x743e281030f96 0x40c47687ca8217 0x1c4a08dc01d0f8a))))) (q (q (q (q (w 0x6a40d587311532 0x163c1aa8425030a 0x119c08d87cd0b3a 0x743e2802d0f7a) (w 0x42c24781010f76 0x42c043846e8217 0x4043dd81030f96 0x19600e87c500ca)) (q (w 0x19cc1ce829116d1 0x1e941818a210d6e 0x743e2819700ca 0x1da401687bd06a6) (w 0x11ba043c48f098a 0x1da40d4873101ee 0x1c0c4508a21099e 0x1f1404387cd158a))) (q (q (w 0x123c01687bd003a 0x1da4084846e810f 0x186c45f8639099a 0x93c19386b70ce6) (w 0x6a43e8884d099e 0x1f1c1f187310eaa 0x1ef400e87c50f7e 0x123c03287a5005a)) (q (w 0x1f342ce80870f76 0xb414187bc8203 0x1cc43aa801d0f8a 0x1ef408080650f4a) (w 0x21c3dd869d005a 0x19416787a4810f 0x1abc49180548203 0x1f1439881a9099e)))) (q (q (q (w 0x1e9401687bd003a 0x156043848f00ca 0xf54220804f0181 0x248c223845103d6) (w 0x1ab4357889907de 0x1f1428b84cf0bfa 0x1e9401687bd003a 0x21c1de848f00ca)) (q (w 0x46408087cd0b3a 0xc840ad40c180aa 0x19e40a180c3140a 0x12403183d50d52) (w 0xec1de8783070a 0x1d3c21b807b0a2e 0x68c59784c90e26 0x3040c2808f0356))) (q (q (w 0xb43de826b0f96 0x1943d2801d0f8a 0x40404384670822 0x112c3d2403b80aa) (w 0xe3c50f405580ca 0x152043c845140a 0xec23640558a36 0x16742c78144811f)) (q (w 0x9ac3e58a830f9a 0x3f407b87bb0ed2 0xb43de8731011e 0x1f1401d80650f4a) (w 0x21c309408f803a 0x12c09387bb0fd6 0x32408480b9015a 0x5d423688010f96)))))) (q (q (q (q (q (w 0x6a402a89c704d6 0xc3c028876900b6 0xb43de87c70076 0x23c00e87c50f7e) (w 0x1e9201dc0650f4a 0x1abc49186c7020a 0xb43de81a912f6 0x743e284270076)) (q (w 0xcd4038404b8f96 0x130c2d686070c6a 0x1ac433980ab1096 0x109c4bd86b70d5a) (w 0x7c41a8834b048a 0x6a4093804d0032 0xdac3df87c7023a 0x6a42c880db02de))) (q (q (w 0xb43de801d0f8a 0x64357897c8033 0x12c3dd8a0f0056 0x743e2802d0f7a) (w 0x663e5803b0f86 0x1f3421e849916f9 0xb43de81a911da 0xec3e1801d0f8a)) (q (w 0xd43d240198032 0x1f1401687bd0032 0x13d200cc03b003a 0x17f43b4874f035a) (w 0x16742c68499028a 0x64398802d0f7a 0x1f1401d87c30092 0x5843e1402b803a)))) (q (q (q (w 0x9ac3d240358076 0x1f340ea87cb006a 0xae3dd802b006b 0x1f140158b090069) (w 0xae01d87c3003a 0xb43de8abb0929 0x1f1424c80190e62 0x6601d87c3003a)) (q (w 0x1f2c21385130d71 0x643e6843d03aa 0x1f1401d87c30056 0x2a8c1764019803a) (w 0x1da407a87d30492 0x51407587bb077e 0x163424c8b0912c6 0x1f1401687bd0b3a))) (q (q (w 0x11dc3e1843d003a 0x11dc3e181db0032 0x7423d402b8032 0x92c55240198032) (w 0x2264433806f0a7e 0x1f2c35686ab0a36 0x1f140d480eb099e 0xd601687bd003a)) (q (w 0xc8412f83b500d9 0x239429786f714aa 0x1e404d84470a6a 0xd0c04181af055e) (w 0x106c214851b0e26 0x1ab44be82890f96 0x33c3dd8109068a 0x1ef43c1857b0b1e))))) (q (q (q (q (w 0x1da4247859d005a 0x1cc400c8035093e 0x1aa201dc01d0f8a 0x1c3415582a90042) (w 0x146c3c181090406 0x20bc02983da8097 0x61c38286ff0c36 0x1efc3e387bb141e)) (q (w 0x1ef400e87c50352 0x32a028c59d005a 0x246438283270ce6 0x1084544883b0b6a) (w 0x271c02d81750bda 0xd0c02587a50eaa 0x146c037853f00a2 0x1efc3e382750f96))) (q (q (w 0x167401687bd0352 0x127c3b48493093a 0x743e28731006a 0x6600c87cd0076) (w 0x640ea82750f95 0x743e287310352 0x66015802d0f7a 0x761e184b3045d)) (q (w 0x86a015c0c50265 0xb60fb89cd0c66 0x1eda01ac9ab0031 0x160449a403b8ac2) (w 0x1ab444c833b0bd6 0x61413a404b89aa 0x1d7c4ef877880a3 0x3f457280511042)))) (q (q (q (w 0x1460e181b702e2 0x1282029c211131d 0x156180859101b6 0x231a02dc59d0c45) (w 0x59c2e640658176 0x5b4175845b163e 0x36c2c88aff0672 0x273421e82bf051e)) (q (w 0x20fc34b89dd0c36 0x1b605d88630d1a 0x1c60c880d30c11 0x1e60f2888f114d) (w 0x246a041c0bb0ae1 0x126408f40879502 0x9b40188a52811f 0x2fc21283390652))) (q (q (w 0x8f43f08ac3015e 0x23c2c6856f0b3a 0x51a018c43d0932 0x249c415408f8962) (w 0x2ec00c409b9236 0x139c24184e88157 0x17742e98278815b 0x83c43f8ab68173)) (q (w 0x316216874c8183 0x1722065c4131601 0x223c55b40cf895e 0x11942e0859a8203) (w 0xed420986e304fa 0x147c17a889f0a0e 0x1bf43f2410b8406 0x95208dc7e90fda))))))))) (q (q (q (q (q (q (q (q (w 0x144c08ec4511332 0x47e29884771672 0x49e29885130751 0x47c3ea8133887a) (w 0x1d4208fc10b0fba 0x1f5209bc9591226 0x219c3c881438206 0x1bc29f81d90dda)) (q (w 0x174c2ef87df0fae 0x42c3ee851f0122 0xdc0a14145823e 0x47c3ee87d90a26) (w 0x11320a1c10b0fae 0x60c14e41479672 0x128c054895c829b 0x1b942c28715028e))) (q (q (w 0x22ac4b08a0709e6 0xcc453086f30dea 0x174400c85310fbe 0x51e289851f0b36) (w 0x50a0a7c4fb1381 0x47c0a287cf028e 0x20f2085c10b0fba 0x10d4274411f8786)) (q (w 0x51616980188287 0x1e9c0a3c4e10031 0x4cc3ee415b8216 0x277446f899282c3) (w 0x14541ff86d70d86 0x1c843d380190a62 0x26a415d814e82cf 0x22c07885df046e)))) (q (q (q (w 0xb4c4758b650f9e 0x59c054801907e6 0x1f7400684cb15b6 0x56c39984770f4e) (w 0x53e08581610faa 0x11dc0a781030fad 0x56c39981610faa 0x1bdc4fb414f8fba)) (q (w 0x56e34988e50c1a 0x16744c181890e99 0x8dc3dc834901be 0x104523861d05ee) (w 0x2b6c07e85010ece 0x53c0858721001a 0x1bcc45588628083 0x56c431416194c2))) (q (q (w 0x5ae2cd851102cf 0x1ebc0b087b90ba2 0x14c408581cf0082 0x30404c876682c3) (w 0x17443dc859d00ea 0xcc4298872102d6 0x136c2cd407585a6 0x1ebc28084810082)) (q (w 0x584388883500ea 0xcc416985310216 0x1e143884041829e 0x4ec375804900c6) (w 0x2f43a681c516ca 0xb4c39780410152 0x10600c814f0216 0x1ea428a83ff10c5))))) (q (q (q (q (w 0xc84514862e80eb 0xffc0ad87b90ece 0x10f410388630dfe 0x7442ef85110952) (w 0x1c8403a8ad9159e 0x52c15e40758a62 0x1c2204cc00d127e 0x21820adc74d0b7a)) (q (w 0x177c0a5809906ce 0x16f438b4099801a 0x18c0ad80990f52 0x22c09a80ef002a) (w 0x2f45b38b4b0276 0x14c400c80750152 0x560a780410216 0x72c12685bd0e0d))) (q (q (w 0x640f484ad167e 0x1cbc39a85150bbe 0x42c390800d002a 0x53c21e80410a62) (w 0x37c2278236802b 0x2d2c3a9861d0272 0x1a4436b407581fa 0x1d400c814b83d2)) (q (w 0x1ea439a87e50a2a 0x54298810b001a 0x129a020c14f0082 0x18cc38e828100b2) (w 0xc84361867b0762 0x203c0af886b1686 0x1c840e885010f5e 0x295c11140758a22)))) (q (q (q (w 0x18cc0e5824d0162 0x2d0c0a586c30e4e 0x1b5403a872f03d2 0x177c2cd80190a22) (w 0x3429880150082 0x560858721029e 0x42c390842d0031 0x11cc39d843d0a62)) (q (w 0x129a020c01508f2 0x93431980b114ae 0x1cd436185df0396 0x3400c82d30dae) (w 0x14c439785150e42 0x5423c80410e4e 0x59a00ac14f0216 0x14c423987af0a26))) (q (q (w 0x160408082d88083 0x60203ac3310b12 0x1d603a85310a26 0x14c419887210176) (w 0x10ac163890882b7 0x19ec14087110a26 0x1ea42ef81cb127e 0x56c006832109c2)) (q (w 0x2ec085814f0a62 0x286c2684161802a 0x93428887110a5a 0x1042ef81cb0b36) (w 0x340b083e70f52 0x42c0a7815b0e42 0x10600c80150176 0x16aa0adc2d30ea5)))))) (q (q (q (q (q (w 0x1c8412e41618e1e 0x5ae270874c82cf 0x54020801902ce 0x37c27c40158216) (w 0x2d3c3af82e30272 0xe5c0c98201149a 0xcc41ad85fb0cda 0x208407e8479001a)) (q (w 0xd3456782210fda 0x3f43bc8337100a 0x1edc390801d15b6 0xde4253401d88f2) (w 0x1c8c3f68a5f0662 0x12419f80630132 0x2d94045813b01de 0x1d7c05481c516ce))) (q (q (w 0x203421e8381095a 0x13843a18479003a 0x640f487210a2e 0x53c08580150f6e) (w 0x761b68860802b 0x10608581470f6d 0x174c1b881c31319 0xc41c082190ebe)) (q (w 0x20643ff800d087a 0xcf2018c8150f6e 0x1a6c37f882d02ca 0x20842c6849b07de) (w 0x1d7c391824d0ba6 0xc40c2818b032a 0x12a400e85170ef2 0x640f48815001a)))) (q (q (q (w 0x1bfa00ec7430f6e 0xd2424c833d0622 0x20540be837b1042 0x1ab2018c7ed0662) (w 0x126c1988a210622 0x290c018877900c7 0x1043a1801d0fda 0x5400c87b7102a)) (q (w 0x1de200ec10b029e 0x126424d882102b2 0x18341f54031891e 0x10632788e50c9a) (w 0x1c8c3af81c10269 0xb541bf825d0152 0x7a436e847701fa 0x290c00e880d0f6e))) (q (q (w 0x5400c8331102a 0x2663f6810b029e 0xcfc1ea83bd01a1 0x4e407c86790092) (w 0x3f402883ef0c3a 0x145c270874308ee 0x205400e880d0132 0x53c00a801903d2)) (q (w 0x1bfa00ec10b0f6e 0x2afc3b3405187de 0x77c2478191077a 0x40a04cc0eb04ea) (w 0x42c04c872f08ee 0x49a04cc01d029e 0x37e29882550242 0x26604c801d0a2a))))) (q (q (q (q (w 0x12b2077c1410039 0x1eba090c2db0b0a 0x7408580ef0266 0x282a04cc0190132) (w 0x11dc07e80f9168a 0x201a077cb230eb6 0x1b0447280ef114a 0x7a428a814b1686)) (q (w 0x1ec416987e70a62 0x5842ad40ef8032 0x76440b40f98676 0x1d6c0e3824d0ba6) (w 0x18ac192871f01f2 0x2cec29582c3082a 0x14c43f380ef0e7a 0x7a428a800d05a6))) (q (q (w 0x740a787b10032 0x5608580150132 0x761068a4304ed 0x18ac1cc88d1043d) (w 0x145c0fa85fb0cda 0xbdc1a482f90662 0x7439e847701fa 0x1f5c1068a4303d2)) (q (w 0x183c1ac80d8803b 0x205c095859d0b1a 0x1a6c37f81d51626 0xcc41e285fb0cf2) (w 0x20443fa8553087a 0x145c1068a4303d2 0x7600a801d100e 0x11dc3ad848d100d)))) (q (q (q (w 0x1674270873d12fe 0x1f9c0cf8271102e 0x1f5c3cb8015003a 0x26621e8380803b) (w 0x11c08480810fe1 0x280438c87750e3e 0xc2c296866d0c26 0xe4c3cb873d1676)) (q (w 0xcc4101851b0556 0x1ec408281d5102e 0x11e00a87d7003a 0x11c3f381d3033d) (w 0x5428d801d0f62 0x95a00ec0190fae 0x11e58083dd085e 0x1ff42ed851b0a0a))) (q (q (w 0x13843934081802a 0x138439a40ef878e 0x122c03f815081f3 0x23c0d980090c86) (w 0x167403b80ee80ff 0x1e2439d41098032 0x186c41f8867024a 0x2adc05886f90dda)) (q (w 0x5e42978565012a 0x190c24583f9091e 0x8c013801f0866 0x1fc07c80090152) (w 0x42434c808f0366 0x43c040853f0a92 0x3242ff87fd08e6 0x1dc0018007000a))))))) (q (q (q (q (q (q (w 0x542ed80190b3a 0x7e270873a800f 0x8e2ed80cb008d 0x2624584890011) (w 0x183432784ab12d1 0xcec05e88e105be 0x8c2cd402783d2 0x146c2ed8007153a)) (q (w 0x1e1068003002a 0x66c2ba82b70f51 0x24062874d0a5e 0x61421c848f09ca) (w 0x20fc0918273105a 0x10f434b868d0c36 0x1ebc05d88630b1a 0x152408287210e5e))) (q (q (w 0x17fc3fe808108e6 0x32428d85db0032 0x11e00a80070006 0x1e9c30b89a10225) (w 0x1400a8007008e 0xa9400a40038006 0x243c3fe40058006 0x146c0ea87b90406)) (q (w 0x140018015000f 0x11e2708744800b 0x6400281d50bfe 0x11a001c0150006) (w 0xc00381d50d7e 0x1ee2002c0150032 0x141524007808e 0x137445d4005802a)))) (q (q (q (w 0x8e0218022808f 0x1cca021c433008d 0x10a023c7cf006a 0x1a1c247857502e6) (w 0x1524041852f075e 0x142c4ac82b3040a 0x8c3a887a70a0a 0x643fe805309c2)) (q (w 0x10f42ce8047037e 0xc06487d50222 0x146c2ed8787000a 0x24ec399801d002a) (w 0x7400a851b0bb6 0x10e00e80150bfe 0x1ca434c88c50e69 0x1a241c080ff0e4e))) (q (q (w 0x11e21e80c90e5e 0x1d9a03fc0f90f51 0x20e21e88c50416 0x82c3b380b50e99) (w 0x1c84041807f0d32 0x20c10580728107 0x1eba023c0c9008e 0x7d41048047003e)) (q (w 0x11cc37181490a16 0x642ff87fd0046 0x146c00180050086 0x1bfa001c01d002a) (w 0x1cd419885b50bf6 0xe0428b87270d32 0x7c2c6843d028e 0x167417b83490e42))))) (q (q (q (q (w 0x7543cc83b5000e 0x642ff87fd08e6 0xc51880810a7e 0x1a32002c01d002a) (w 0x163405d88631542 0x14fc00287af0e5e 0x1c04083490b3a 0x11cc1da8a3105ee)) (q (w 0xc2ff87fd03aa 0x1600a801d0032 0x36200fc4e10ecd 0x13a2011c60f0256) (w 0x532021c0ad0c16 0x1f3c50883310cce 0x167400c87d9042e 0x66438a40478b1a))) (q (q (w 0x8ac12987510872 0x1e1c0c283af0762 0x121c09e875080e7 0x136402289c11226) (w 0x1e1c217843309ba 0x14bc09b40458566 0x1e1c2b985750a96 0x137c15380448103)) (q (w 0x11c15980730102 0x186c4ee862110ce 0x218c34b868d0ce6 0x26843ea859d087a) (w 0x13843d387fd054a 0x1408c80191672 0x7400a851b0bb6 0x1bfc0148022808b)))) (q (q (q (w 0x12b42fd83590d36 0x10f42ce81e90a2e 0x122c32d40238b1a 0x13ec19b89c10866) (w 0x9c01187510faa 0x643e787df0662 0x2b3c39087a703aa 0x114399861708f2)) (q (w 0xc00282170fb2 0x146c2a9801d0bb6 0x1bec00a4003802a 0x219c3fd856a800b) (w 0x111c29a868d0a5e 0x1cca00ec59d087a 0x8e3ea8477028e 0x126400e841b018d))) (q (q (w 0x146c0028023087a 0x352002c003002a 0x285c30683d9009e 0x10416b401d8a2e) (w 0x640f483090662 0x62011c5170b12 0x1bdc2d480298662 0x1f3c011844711ca)) (q (w 0x542ce80050bba 0x1f52002c015054a 0x10f4054813b08ee 0x111c2288069036a) (w 0x1bcc1fe88ab0e2a 0x28142d4876b0d5a 0x642ce833112ea 0xf2424687508047)))))) (q (q (q (q (q (w 0x11dc00c854b0faa 0x177404882b30b26 0xa942ce80230f9e 0x1e1c00180150e66) (w 0xdf2011c0050f4e 0x16a43b587510642 0x1ab437b810710a2 0x2ec228889911ca)) (q (w 0x177415280190b3a 0x143d38787002a 0x8a002c0030046 0x1600287cf006a) (w 0x146c00281d30b35 0x26e40014023802a 0x1b82022c0150a36 0x22ac3c887af0526))) (q (q (w 0x1bb437989dd10ce 0x290c1988a550df2 0x257c16087da808f 0x18ac33c80411626) (w 0x1ee4502851703d2 0x2fc023881d101e 0xcc452188c7015e 0x7a4028879080e7)) (q (w 0x1fbc3d487e50a2e 0x14608c82cd00e6 0x2acc3b989df0eb1 0x203c04c87b880e7) (w 0x12a44bf807306ae 0x46448781f500a2 0x642a9859b008a 0x14fc0ea8023000a)))) (q (q (q (w 0x5428d800300de 0x11600a851b0292 0x1c9c3568aeb1281 0x7a424f89df07de) (w 0x14639787290a2e 0x1d3440089bf1435 0x61405d852b09c2 0x19412e832110e6)) (q (w 0x1460b480510a56 0xa84160853905e5 0x2a1444e88ab12be 0x1bcc31586ad0082) (w 0x2954188851703d2 0x26ac19882cd0e5e 0x1674028886900fe 0x243c0fa81e1000e))) (q (q (w 0x64001859b08ee 0x754011851b000a 0x1142298153002a 0x145c0f481208047) (w 0x15241e18508808b 0x177403f801880a3 0x83408c80150046 0x1ce082800480cb)) (q (w 0xd0c2b480210775 0x5428d806f113e 0x1415580230006 0x1943d48a3d00e6) (w 0x5401185dd0f16 0xedc18a85a880cb 0x219c37b833d0f22 0x111c29d868d11ca))))) (q (q (q (q (w 0x1f421e841d0a6a 0x1f62ce84990b1a 0x1f94040c0fd12e1 0x154c032873500fa) (w 0x8c2ee80050006 0x2040014065802a 0xdbc510407d800a 0xd242f28773022a)) (q (w 0x167417c82f501ea 0x6429f80468103 0x146c040820300de 0x19400a80230b9e) (w 0x11e03e8003000a 0x1cec03984f70f5d 0x1bcc4b782d68103 0xcc40f485a90082))) (q (q (w 0x20e28b80190eaa 0x177404189e30e5d 0x167403280150046 0x26ac17d87288107) (w 0x14001801912ea 0x11c040808300ca 0x2064d58064808f 0x1ce023845300e5)) (q (w 0x1bb405f80e70805 0x258c2d488c70782 0x20416680731486 0x11c24c80150aa6) (w 0xcc400189750b3a 0x1fba023c01900ca 0x17742e78047006a 0x28ca01ac0150046)))) (q (q (q (w 0x101c3bd80a901ea 0xc240f48063118e 0x18e21e80190662 0x80c1da80210d7d) (w 0x203c2b480630f72 0xd43a2807d00de 0x1fbc001851b000a 0x8c2ee85cf008e)) (q (w 0xe0118595002a 0xb844d5886f00d9 0x72c02a40058e8a 0x19f419887ef0bbe) (w 0x247c3b086590c9e 0x1d1443780bb07ca 0x5615f82e108f2 0x1c9405381a10279))) (q (q (w 0x19c09780690cd2 0xb740f188e9025a 0xf243b083690676 0x8e00c87a30566) (w 0xcc40ab84f105ad 0x8c3f782fd006e 0x23944ee86210dee 0x49c22388210d2e)) (q (w 0x207412881ff040a 0x5440b82bf087a 0xeaa011c0030032 0x1c9431289570192) (w 0x1ab435283fd0bd2 0x2fc53f86550d36 0x231c3bd80a9015e 0x85c17e8331081e)))))))) (q (q (q (q (q (w 0x83421e859105c2 0x16540114035857e 0xc00c801508f6 0xd44c24015901e) (w 0xc002859b024e 0x492002c51f087a 0x2ec10986130796 0x27c3a2852d01b6)) (q (w 0xdc00182fd0a3e 0x10ec3f78331103a 0x2082011c005102e 0xdc01185db0a26) (w 0x6440e8005102e 0xf2002c015101e 0x271402240158176 0x6417080050f72))) (q (q (w 0xb431c40238006 0x104160869703ca 0xafc28b81e9088e 0x85c016c38301d2) (w 0x271421e8591103a 0xafc17080050f72 0x203c01180030032 0x2d0c5068a2a800b)) (q (w 0x70c09d88210092 0xcc43f587ef033e 0xb0405480af017e 0x1044c986e103ca) (w 0x1c01384770ec2 0xb8410b851703d2 0x83415f8005103a 0x19b2003c00305fe)))) (q (q (q (w 0x304107857f152e 0x1dec298851306a6 0x10ec3f782fd15b6 0x1c3dc800508e6) (w 0xcc403a40238006 0x1d1401ac0bb0a62 0x1fbc17e8023007b 0xc00284730876)) (q (w 0x12011c0070f72 0x135a023c8170206 0x205c21385130a62 0x11dc02340238046) (w 0x1426589ab0e8a 0x2c2c012803280ab 0x73c251805f046a 0xf4239851f00d2))) (q (q (w 0xa543928055102e 0x1ee4001800505fa 0x8e0118281000e 0x472019c4730875) (w 0x1d1405d85130a62 0x1fbc019804708ee 0x1c3dc80050046 0x8d40ee83b08047)) (q (w 0x276c16c81e30642 0x114434b861b13ba 0x11dc3a2886f0176 0xb842ee82b3033e) (w 0x147c00182bf000a 0xf44d587ee807b 0x1c3dc80231042 0x1c9403486de808f))))) (q (q (w 0x1d8405486ad07fa 0xcc452488c7140a 0xbf4023874508ee 0xafc002803d0fde) (w 0x208400387b90006 0xb2c33e403d8046 0x15605d8331008f 0x185c01987450fde)) (w 0x8c410803d102e 0x1400180070f72 0xb 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,421969742839342269609615743143273851691014),(1,54),(2,17046683701),(3,139646432878633),(4,1013431426018943109),(5,11274756136),(6,1966243),(7,119860593524871),(8,77379554490087315038904480),(9,119860593524883),(10,3209985700644721598489),(12,52),(13,19948973304261590716178453),(14,15680209889848722047017),(15,756691602373853209),(16,1044931881915957381),(19,30789882683421),(20,532541),(21,65287897924442826694860933),(22,160630891222399782523509226104594400354325),(24,8855306411687828774999),(25,123709488111785),(26,508942495779299353),(27,92915846938711),(28,8187994172),(29,911196410661818221982772494376),(31,1787965337627672585),(32,20737490980),(33,5192853996842175082208334248607768),(34,30789882683412),(35,270246217768968212),(37,436893147877081117),(40,1085495067975213222),(41,77380144655263594448150685),(42,35737819324441),(45,4686004478858192470076),(46,62870046294220767264604295),(48,77380661164101506740494489),(54,29319661147384749117317145),(55,15973810273),(56,3578920582117436104724),(59,15099961385),(60,4501257784704677290025),(63,864783497632940085),(67,4685909874126207836185),(69,972865490711117959),(70,13356032126),(72,17181638825),(73,4132570614954423861292),(77,4685896363327325724697),(78,12886237208),(79,140753059455129),(80,1044928031409627173),(85,204821),(92,1157556509699743918),(96,36876222287734175489761328),(103,1153061707440677054),(104,972895730300821651),(111,925800),(112,119988322814684698729660420),(114,71946615422698075208019287759405826088),(116,1787965339506745350),(117,7584096350),(118,62129789796432),(119,5756068765214708244521),(121,4685864838679824343071),(128,1391679362315067445),(129,118761685131361),(134,1040497),(141,1080981571199377472),(143,140202229817551),(147,925778),(153,925783),(159,1153027620096835617),(161,77379554481080115515359377),(162,7583834153),(163,335897),(165,486445937917763613),(173,7084252347972301692956),(174,8301958157414907936913),(175,963862685005815845),(177,25502294099),(181,756690502862209049),(191,9408920465212465315952),(195,14093884496544365289527),(207,16175005889),(222,1044931882318635174),(230,9445818460804648132780),(234,2089201),(235,229255758225461),(236,25502408817),(242,11363446580124630491177),(249,8560081978304991903909),(254,3416177),(266,8188157977),(267,1491011),(270,28992069692),(274,77380661164105355031191705),(276,19647332235247982129578025),(277,633898146454905031001103417501),(281,1085460430070161553),(284,11437553318590417379350),(291,102266259734690),(296,119308354371737),(297,77380144830929270763659426),(298,25502253160),(301,508966138500522013),(304,120410952949913),(305,58336611337118160574406711),(314,7584096288),(315,30789882683417),(317,1144046262318383302),(318,1144046262788145343),(322,14610330271413866733609),(325,9408852908468805558429),(326,8855419053362740609158),(327,11363464595622852763668),(331,18610368442077862137924355328336510980),(332,277330607695589446404865884176),(335,7121294490099111927953),(336,193522570109007),(342,62129789599804),(349,8301958157964865118341),(352,1387141124581662756),(355,229255758544916),(356,11363446580124630360089),(361,62126769479721),(376,633898146455049148388202528925),(387,10330568524684251570196),(390,127557846098127),(395,124826092160020613624643610),(398,77378373749821968246628509),(399,69824827285535),(405,34155991579095930276839441),(406,11363487114170745634861),(407,72846082648514208631816216),(409,8301899612812734611484),(411,1013430327178879126),(415,131951194325124),(416,9445746397715199426713),(419,12685009052),(433,571992890495377446),(434,3113067),(441,77379554359467529997664415),(442,963856087936073778),(446,77378373745318368619258013),(448,45083533844509),(451,1144019871287656606),(452,1013431426018943123),(453,756690502862389288),(456,11437553318590417379366),(461,8191327264454925869188),(464,127556302217379),(465,4685909891719199424567),(466,72543445085964416449945650),(473,369325959327137821),(476,34155991579099229013065745),(477,896305396087570564),(484,77378373691277921869865113),(487,180327490592785),(488,96717644530288698296041501),(491,7248429116),(495,923326993851793540),(496,2089123),(499,508939747000229929),(500,93696437024583479422476329),(502,62127910428725),(503,27985248292),(507,9445818464106941358256),(509,19647332217233583619997728),(510,193520556580881),(512,1477237858892062737),(524,131401304367238),(527,9445602249538486378641),(529,140202833797318),(536,8265109703064537825376),(543,2785371),(545,1013431976714576025),(546,77379554490088964775714969),(548,140202833854654),(559,23019225192),(560,17114194089),(561,1153027620096704561),(565,67103352950413652806238343),(570,1148541614467260563),(574,77379554463065167250063519),(578,4686004478309108006948),(592,422001315452576165707069563522202468532244),(593,8302007703607811670161),(595,10920724722355467001864),(604,92369177747511),(606,140203907678305),(611,277332120402534598015944507438),(635,117653515870233),(637,123709555400911),(659,4686004478307631349810),(662,1878034033720860697),(665,31435023041251325067313160),(680,1144046262788087982),(683,2576145813759972875033059848003604),(713,16175186017),(715,17613609734229285804612571495567343620),(716,237501759889461),(732,1720444884026638398),(733,9408924972660517634224),(757,186922480082973),(760,572019281391706143),(764,15237582629113283747895),(767,16175079577),(770,4340826882620845479346713819234342),(772,252219172996694036),(774,3481957),(778,11806353092076257058841),(780,3514649),(781,3547417),(782,972865490711134341),(787,19948973304261589440970756),(788,1008925627435770008),(793,3547433),(795,126035018231857714196570165),(797,15938536383717355175986),(802,7969754636151019479173),(805,9445602263832338882705),(814,38385793119740276307787796),(816,756685010740740136),(817,864771401797632064),(819,7748672788607977055102741042888751),(825,3547457),(830,1387141674270367769),(834,14610298737421724516418),(839,77380661164111952100982929),(842,1153061707977572551),(851,77378373745318368619258009),(862,69826572517412),(875,1603340847951552553),(876,11363487114170745634852),(880,11363464596172608782377),(894,92916316717143),(901,869283249304879120),(908,10330469446041131450385),(912,15100870713),(939,160950341060667709701239373856),(942,1711437684972986421),(945,115463853326510728799461423),(955,38387564029692099542048816),(966,1144046262788145329),(970,140754602959055),(974,11363446580124630286341),(976,57180443770888),(981,869296994543542434),(992,756690502862307349),(996,2150098843603384418180325745795078),(1008,4686004479957905686560),(1013,2150098843603716459575852614696964),(1022,16175079640),(1024,252219172996677640),(1026,1080983771162443888),(1037,11806425149670295011373),(1039,32038674249289998237229062),(1041,14093884496543291547703),(1044,1720444884563509310),(1045,1720444882952577055),(1046,1540295950055694358),(1047,3416141),(1050,756683909819277361),(1057,3383607),(1060,1720444883153903647),(1061,3416445),(1064,208915732537373),(1065,4685720721840937361433),(1068,11363464596172743024681),(1070,92362802389045),(1073,22817726484),(1075,3383679),(1088,9445881514501254799550),(1090,65287639638491247896166430),(1091,77076142159802075190575246),(1094,15237560108916392214578),(1100,3416405),(1104,3514721),(1108,314473645684251975838515740710),(1113,3137857),(1114,869283249036443676),(1118,160950945671164982053786910752),(1121,9445881489758954447001),(1123,32989107363860),(1124,1148536666664984729),(1125,3416373),(1127,3025518258807913086996),(1137,53331682918420),(1138,3514709),(1143,981897982156210240),(1145,77380661308242536426627225),(1147,9445818439365110866080),(1150,968361341395042451),(1152,314456417236916848212670988320),(1153,4501275800752655581204),(1155,531476438914875412),(1157,93696104730989123407650835),(1158,38385793119740826197835814),(1160,4501491973534769365021),(1161,77379554359460933263442077),(1163,869298643609600157),(1167,28790415380),(1168,77379554463065167384281233),(1171,3137847),(1172,2924853),(1173,208915397091373),(1176,1603343596998959140),(1179,11363464596172743024676),(1182,508951841896570909),(1186,93696104730989123407880230),(1187,93696104744503220824875046),(1189,1013416029299327124),(1196,549498533670461469),(1199,89464347826480609927438374),(1203,195719646748708),(1206,4685909879624235917343),(1211,160950945671164982053786877972),(1212,725166955476254736),(1216,4685765761687112572960),(1217,36876222287734175758221344),(1223,9445602257235269116061),(1225,11363446580124630458388),(1229,118761684983831),(1230,3121172),(1231,77380144799408473029337248),(1236,77379554476576516559077533),(1237,4362510361),(1241,22817447961),(1246,9445602263833278390417),(1252,2785429),(1254,3547447),(1259,2393485284176568275008928950255638),(1261,1387138925356941337),(1262,3547445),(1268,140202162249881),(1273,15348263093557152038974),(1274,1477242807163953160),(1281,4685981960860726853680),(1282,3416124),(1283,3481969),(1291,3481929),(1293,92368640614409),(1299,208915397484604),(1301,10920724722354997215240),(1308,8855256897381701705751),(1316,30789882757149),(1317,963870386419851397),(1318,1080943079768596521),(1322,25502408764),(1337,23891632232),(1339,19647332235247982129446937),(1340,981902380337037398),(1345,17114734814),(1349,119688342092277903713206338),(1354,27985322088),(1362,1720444884563640414),(1363,7895918079571503816727),(1370,17114710248),(1376,508963939074711605),(1383,127558449897625),(1384,71946858757142748189193566066825379881),(1385,122060287959175),(1386,58337607564905675761115289),(1389,123709487833241),(1391,127557778612359),(1398,269902968419197937927569391660),(1399,77379554481079565961142425),(1400,1153061706366836926),(1404,15975150614599996686372),(1405,8302030241949530955840),(1407,11437373172956055117849),(1412,69825498636343),(1425,869283249036984348),(1432,77380661164111952570761376),(1433,981897982156013608),(1439,10470227989),(1441,195720653897764),(1442,8264848494286016135264),(1444,9408852893622244491421),(1452,115457101795695841719599151),(1454,262463237744585288282276012038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562868 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x62011c0d30771 0xa6c1164005800a 0x8ec0e6403d83fe 0x24a45a1405f8a36) (w 0x24f2031c1e91326 0xc6c44340658676 0x230c15887ab010a 0x241c0648a390d4e)) (q (w 0x184102875f017a 0x4cc3a1803104a2 0x75403784610a9a 0xb842e980910032) (w 0xc2c8851f07c2 0x13c457c86968063 0xcc41eb8037088e 0x7543f6881905fa))) (q (q (w 0xc00c82bf087a 0x13141cd40738062 0x141c29f818680eb 0x243437681f510ce) (w 0xd8a03ec59d14aa 0x2c24002408183ea 0xc39d80838062 0x20e0418002810b)) (q (w 0xab2047c10d0009 0x1d6429f84270676 0x174c0308019156a 0x147c1d08083011e) (w 0x7544064083810a 0x2142018c0830062 0xf243ac80bd133a 0x1774159801900be)))) (q (q (q (w 0xc40028b09101a 0xe8400180850106 0x2b3c40340318a3e 0x13b416e405f8e76) (w 0x1244ee888d0f42 0x17ac11a86970d1a 0x91c3ad8259017a 0xc64190822b0836)) (q (w 0xec415f81ff04a6 0xacc00c825111ee 0x98c40a819f0bba 0x10f428f83a1159e) (w 0x20e2ce80030b1e 0x277444684ef05b9 0xcec4ac86970d1a 0x10f459f872710c6))) (q (q (w 0xafc17880858032 0x1d0c2ef82b30032 0x147c1d080830e7a 0x20e2ce80030b1e) (w 0xafc1b9831d0109 0x177c18f80190e52 0x163c28f83a10e7a 0x1bf2042c59d0006)) (q (w 0x2b3c04180959022 0x17c28f8005010a 0x1d6a041c51f0062 0x1c9a030c73d00c2) (w 0xe840308acf1692 0x2b3c40a40618ba6 0x6403080650e86 0x17c21e808303aa))))) (q (q (q (q (w 0x392018c51f0062 0x18ec33686ff0cce 0xafc17082170c6e 0xcc417e843d0b22) (w 0x24da02fc3550b3a 0x17c27684eb0202 0x17e19882fd0b3a 0x754030c07d0009)) (q (w 0x1d0c17e833100cb 0x6415f851f0e6a 0xcc403e40838006 0x1fb441082fd00fb) (w 0x20c04f85ff0ba2 0x147c0018019057e 0x17c01b40838062 0xc408820d006f))) (q (q (w 0x6440a81d5000a 0xc404188070fce 0x17c04a880680bf 0x166c2e880608107) (w 0xc17e82bf0a3e 0x1cfc37e40858662 0x25628f85d1013e 0x141aa8527006d)) (q (w 0x8342c8843d012a 0xde00c8003057e 0xa5405484a30e39 0x141aa87770aae) (w 0x1cec04f84790ba2 0xcc400182fd0a3e 0x6402f8083006e 0xc402f85530236)))) (q (q (q (w 0x141f68072806f 0x10f400183310746 0x49c039405f8032 0xc21e8b09000a) (w 0xa544064073806e 0x1433981d5073e 0x6ac1fe89810d6e 0x20e198800305fa)) (q (w 0x75411980810009 0x28449b40818006 0x1be432a89dd05d6 0x15ec2c085a9140a) (w 0x20340648127057e 0x1a404081c10262 0x231c05480830e3a 0xafc17e833106ea))) (q (q (w 0x1f9428f80030032 0x1ce01b803100e6 0x1cd2000c02f0001 0x1cc39d803100be) (w 0x144c06f4031806e 0x16e44938238806f 0x11a4237848f0192 0x1614560405f86aa)) (q (w 0x1d0c29883d70a26 0x18400c833103aa 0xbf419882bf0a3e 0xb9a030c0030032) (w 0x615f82e90002 0x4ec0c283310ead 0x8c414081e3004a 0x3c419f80670042)))))) (q (q (q (q (q (w 0x16fc234846d011a 0xafc00281d5156a 0x11dc2cd800305fa 0x6f2012c51f15be) (w 0x19e2a8878d0a06 0x641c680850bc5 0x1ce2d7851f0b36 0x123c322843108d9)) (q (w 0x2404454875b030a 0x7d41988a490b3a 0xbf415f806f0a0e 0x941aa84770a3e) (w 0x277436c40818006 0x11b424785b90e0a 0x840f183bb01e2 0x15a402f8503045a))) (q (q (w 0x1cc2ed80810a7e 0x166c56f802506aa 0xafc17e806108ee 0xc428f80030032) (w 0x1d0a010c38d013a 0x10a40254025806e 0x263c0dd87270e0e 0x6143f0849f0e52)) (q (w 0x28144f9404b8e5a 0xec41d783210692 0x14fc2c7859d0096 0x75400c8593000a) (w 0x1cf401285dd0566 0xc400187350066 0x22644e440258042 0x16d407b86ff026a)))) (q (q (q (w 0xba2025c349070e 0x2fc000868501c2 0x10fc16882a1015e 0x281441788a108a2) (w 0x1bfc38189cd1132 0xb8410b85b50e0a 0x62ce858f057e 0x198c051841902f5)) (q (w 0x4e430e813500d2 0x61407b853f0096 0x3dc236848f0fc2 0xb8400083610eda) (w 0x163c3f4853f08a6 0x67c0ea80050b3a 0x1bc56f80190006 0x147c018802508ee))) (q (q (w 0x19c13d40018042 0x174c08187ec8097 0x166c03780010096 0x9423b830d0042) (w 0x20aa000c0310a3e 0x195437f82ef1336 0x11b202fc58f06c2 0x2a5402f406181e2)) (q (w 0x12c283851303ea 0x17443b687ed000a 0x166c3f38adb0bfe 0xafc23b830d0042) (w 0x4001851f0032 0x4d2010c031004a 0x2c8c5a286450862 0x14c4289825b0eb6))))) (q (q (q (q (w 0x84019819f102a 0x11dc00c8adf0002 0x628f8031004a 0x7a400385170d79) (w 0x643d888150ba6 0x67c0008acf0b36 0x1243f58a2a800f 0x277409d81e50582)) (q (w 0x2a405780bf0c66 0x52c03186c31646 0xafc42e81e90dae 0x1ec440a85310032) (w 0xc17082171022 0x118c2534021833e 0x4ec37080490642 0x1b0c054863313ba))) (q (q (w 0x960f48b4300c6 0xb0406e80bf0fd5 0x2514174899303ca 0xb8410b89cd13ba) (w 0xcfa018c1e9057e 0x344237805f81f6 0xc434083d3077a 0x1c8c2c7836100b2)) (q (w 0x12d420d8435000a 0x122c15d844315de 0x1d7c3bc89a9100a 0x177c01380251032) (w 0xafc0e8819f15b6 0x16627d80030032 0x19e25a86950845 0x2b4c00483890cc1)))) (q (q (q (w 0x2444247874d0886 0x1d9c3db85310be2 0x19c002859d00b2 0x1c8400c82bf09f6) (w 0x144401085df15b6 0x67c0008003000e 0x13c0748284800f 0xb043f58a2b12be)) (q (w 0x1b0c31989dd03ca 0x18c49880af017e 0xafc17082170a62 0x10a010c51703d2) (w 0x843a1899f065e 0x9c39381cb1352 0x1cf403b85df0032 0xc003873f0e5e))) (q (q (w 0x11cc39e40078002 0x1dd2003c00708ee 0x98c079875b00a6 0x64002885d0702) (w 0x1e5c00185dd03aa 0x82021c43d0f62 0x1ec400c804f90ba 0x10c40a80031022)) (q (w 0x1c40380010e7a 0x144439080248087 0x177c00c82bf0b36 0x1c42012c1d10006) (w 0x1d9c325804913ea 0x3240718321110a 0x19e44ee84a105b2 0x218c16386970caa))))))) (q (q (q (q (q (q (w 0xafc2a9800d071a 0x7f433c40598b22 0x177c20f871113ea 0x1a3a031c553001a) (w 0x1ac0028225053e 0x18c3b38a4b063e 0x252c045813b0092 0xecc3a680590152)) (q (w 0x74401287af087a 0x154c006872105c2 0x6415f859b0a22 0x1cba012c0030bbe) (w 0x64012873f0042 0x10c39080070006 0xfbc31540258002 0x7a44c78281094e))) (q (q (w 0x111440240498092 0x574002817f0f2a 0x1de403580a501e6 0x4ec0248a4b022e) (w 0xe94054894b0116 0x1edc28b81d1008a 0x1ff4006880d0e86 0x177c00182e1057e)) (q (w 0x9400c80010e42 0x1ca2012c043000e 0x75400280f300a6 0x640228b3f0396) (w 0x439787210bbe 0x11e439d80030e5a 0x1d0c01080188093 0x11e439f872f0092)))) (q (q (q (w 0x1c840038003004a 0x1cd2003c0010086 0x1cea012c0070052 0x167439e84730072) (w 0x10e0ea80048073 0x1cf401287fd0072 0xe60a28742804b 0x43978735004a)) (q (w 0x17fc3f64025800e 0x239437b81d90093 0x143f2843d088e 0xd843f3876d15b6) (w 0x166001800506aa 0x138c57883f511dd 0x18e0dc84bb11e6 0x4623c80110681))) (q (q (w 0x20b434f8a17079d 0x14c422f882c80cf 0x12d43f2859101c6 0xc4778011091e) (w 0x7543f685d10a2a 0x153444040698f52 0x164403387a880d7 0x123c25a87e501c6)) (q (w 0x1a40e787170892 0xc3f680630eda 0x1ac23c81d5019e 0xb4c3bc40638ba2) (w 0x642e484bb0ece 0x17440ea806306a6 0x2052031c3490006 0x1f9c3d881d5028a))))) (q (q (q (q (w 0x9402c806300cf 0x19a02cc001000e 0x2b42031c001000e 0x19e10e82bf0606) (w 0x43d880590032 0x1c3f380030b1e 0x1f9c0148063000a 0x7e45ae4029800e)) (q (w 0x73c526839480c7 0x163c0334069830a 0x11fc18b40678662 0x1ae2028093098e) (w 0x1ce2a684090a1d 0xe9203bc57912cd 0x1cc4028445066e 0x2032008c3410022))) (q (q (w 0x4425a84bb1472 0x251c17481f50192 0x1834336806900ee 0x191c32688cb1086) (w 0x1c8417081e910b2 0x7542e88331057e 0x1640008067000a 0x9401484790006)) (q (w 0x1edc28d80648023 0xc15f83310022 0x4600080290e42 0x6202fc05f08d9) (w 0x1d7400c40118022 0xb5c5ac801a80cb 0x277443382390722 0x19437c86ed139a)))) (q (q (q (w 0xafc198855700ce 0x85c2c7859d0032 0x44390800305c2 0x6e00080590052) (w 0x138c33080090f81 0x12d423a846b1242 0x39416c87af0152 0x20d4143818513ba)) (q (w 0x289c06089830df2 0xafc39082e1042e 0x2629887b30662 0xb64143802f0f91) (w 0x206c4a382e905ae 0x19cc4e689dd072e 0xcc415f82e1042e 0x242bb85a10b32))) (q (q (w 0x6439087b30a62 0xf9c00184790ba2 0x6c00280190662 0x439080590022) (w 0x1ea2004c0250052 0x4600187e9009e 0x6e00080070012 0x264c0f282c100c5)) (q (w 0x27344ee83e9128a 0x7a415f82e1042e 0x2400d8048805f 0x6400380250052) (w 0x85c19c8596800f 0x4008400985c2 0x17a008c7ed0032 0xfa414c401b80c2)))))) (q (q (q (q (q (w 0x1fac32a862b12be 0x2fc1f780790582 0x1674020858f015e 0x7540028517008a) (w 0x154c3f482e1042e 0x7a400182bf0112 0x85c0168044804b 0x10f42c882bf05c2)) (q (w 0x4401287a88053 0x64001800110ba 0x10041f786788023 0x4438b81e90a2e) (w 0x6400380010f52 0x9625e80048023 0x1c28d80031612 0x7a4242802e805b))) (q (q (w 0x1eda017c58f0a2e 0xd84382802f0206 0xbe23b8849093e 0x5ec1a381550269) (w 0x8ec0db8ad501ee 0x13e08187788093 0x1e3413f802f0092 0x6418680b904fa)) (q (w 0xc003859b00de 0x11dc0cf800d0002 0x22d41d3402f8b5e 0x641f383210676) (w 0x240a024c7790ece 0xc840548019057e 0x6dc07b83a7026a 0x67c00080030092)))) (q (q (q (w 0x1eda024c59d08ee 0x1bfc15f899303fa 0x163c414870513ba 0x6c054848f0032) (w 0x6dc07b861d026a 0x67c0008349009e 0x166003800308ee 0x280a027c477009d)) (q (w 0x17e1408531084e 0x4d405480450031 0x1edc23b81b701ee 0x164024804f00be) (w 0x1c23b819f0002 0x62017c02f0a22 0x17c41b287b70062 0xd8438286ff1096))) (q (q (w 0x40178849093e 0xc2c78477033e 0x217400c402f800e 0xbe0008003005e) (w 0x10040e1868f0e45 0x9c19086790ebe 0x7a402082d707de 0x40c2e9800d0f6e)) (q (w 0x144400182bf10ba 0x142e980190b36 0x423b819f005e 0x2174013402f800e) (w 0x101400e86f4804f 0x3ac09380ed04aa 0x7621385190a62 0x14c00486050009))))) (q (q (q (q (w 0x2fc2ee81d50386 0x203442c8759015e 0x145c0208027008a 0xafc42e815f0042) (w 0x1e4c3d788090032 0xbc00380010006 0xa2013c02d0043 0x20643db801910ba)) (q (w 0x9c01080010006 0x9c0998020804f 0x1cfc00e40118022 0x443978743000e) (w 0xa644af401d8002 0x19e400483e90802 0x216416086550c56 0x1674020807907de))) (q (q (w 0x2bc0f48517057e 0x262c78045017e 0x154c397873f0086 0xc00084b90032) (w 0x460038011003a 0x7628d84bd000d 0x141aa80670031 0x9e0da805c8043)) (q (w 0x2a0a014c35500cd 0x7a41fd402d8982 0x65c017c019057e 0x1ebc181800706a6) (w 0xc600180110002 0xfdc2b9840b14f1 0x173c541802d0a8e 0x19c11480050502)))) (q (q (q (w 0xc43b980010f5e 0xcc400182bf0a36 0xd54012402d8022 0x146c00880070006) (w 0x940168018804b 0xb40a2880c805b 0xb600880010f5e 0xcc40f4804110b1)) (q (w 0x4cc3db85170606 0x4400080030032 0xc0c0054031805a 0x741d180048017) (w 0xcc401680070006 0x7601880190022 0x43bc81450ecd 0x14c402d402d8022))) (q (q (w 0x123c002858f06aa 0xe3404e801b00ea 0x11dc00883310006 0x56c3a6401b803a) (w 0x6141c680010056 0x11dc00380110346 0xb4c3884031803a 0x407b801b0062)) (q (w 0x4400381ab003a 0x6c169872e8037 0x6e00880010032 0x3dc01580750041) (w 0x1edc3af872308ee 0x6ac016801b0e86 0x400181850346 0x441c6809d000e)))))))) (q (q (q (q (q (q (w 0x2324002401b803a 0x4400180190052 0x43db801d08ee 0xa64f4801c8043) (w 0xd542ce85311305 0x841988029000a 0xc000800b0032 0x6e00d802d0022)) (q (w 0x400d80390e5d 0x75c336401b8022 0x65c1a983310732 0xc000800b0032) (w 0x8600380110036 0x65c010802f0f6d 0x4005801b06a6 0x6e00880070006))) (q (q (w 0xf7c0bb80c311f9 0x1ec2368027012e 0x3dc599802b086e 0x1d34028847704c2) (w 0x7d439787670e22 0xe3404e836300ce 0x6141e8851b003a 0xa041cc81ab032e)) (q (w 0x641988007072e 0x44005801b004a 0x6a010c0030002 0x9a4035402783aa) (w 0x20a42da832d07e2 0x98443388cb1666 0x1d9c335866d00a2 0x840fa87b30e5e)))) (q (q (q (w 0x16744b6836300ce 0xcc401380050b1e 0xb8410b8019057e 0x1c00180010016) (w 0x146c2a9801d0022 0x2a9a000c01b004a 0x3c146400781b6 0x122c1c484890017)) (q (w 0x2e009800a801f 0x2a008c1c90285 0x72400889a91242 0x145c28987b68017) (w 0xc1aa80428027 0x29cc54584ce8037 0xf3430686ad007e 0x1a4c44c80cd0842))) (q (q (w 0x1144304880111c6 0x1ec200ec2e1042e 0x9dc3db402184ee 0x251406b8626804b) (w 0x11342bd844105d2 0x19f432a864f11ca 0x85c191834b0a5a 0x9dc05d82bf05c2)) (q (w 0x7a431340278602 0x25dc45e80cd016e 0xb8410b835513ae 0xa62c78301057e) (w 0x191c24785810bf1 0x7bc3ce839b119e 0x1b200bc2bf002e 0x1142015c3011356))))) (q (q (q (q (w 0xb2432788e50166 0xc00c8301057e 0xc34025402d8002 0x6c42ee8052805f) (w 0x124c1af8aec8063 0xa8455285b50b4a 0x14fc002858f0b3a 0xb8410b806f03aa)) (q (w 0x1a3443387e90006 0x239437b88990d5a 0x19f419489db03da 0x26ac228869713ba) (w 0x6400180010176 0x58c09340398a3e 0x239437b80390fda 0x2ec4d5807f08a2))) (q (q (w 0xe600c80010232 0x1eda01fc1470001 0x10601f8103033e 0x67c03785d3005d) (w 0xbe020851f0122 0x10632a88991365 0x10417580c908e1 0x18a420b850b03ea)) (q (w 0xc0415f81190096 0xf2020c58f0996 0x104001403d83e6 0x1401780190002) (w 0xa6c01e402f8a3e 0x1ba01ec23b03fe 0x4fa017c51f005e 0x2ac463801d0642)))) (q (q (q (w 0xbc2ee82b30602 0xc0008019000a 0x1e6c004877e803b 0xbe077838a8013) (w 0xc042a980090061 0xc043801f071a 0x92004c0010032 0xc0048301021a)) (q (w 0x7401780010032 0xafc08c80050b3a 0x400c80030602 0x1c2c4bc87468013) (w 0x48c09480d300ae 0x2cc200ec38d030a 0x14fc01d40258ba6 0xeb42e580130502))) (q (q (w 0x174c1bb84c503aa 0x7a017c3e1004a 0x74012802f00e2 0x2774503828f0642) (w 0x114434b86930c36 0xc00c83010176 0x9dc00483e10002 0x400180190602)) (q (w 0x14ca004c02d0072 0x10cc069818d0026 0x7c50d87110836 0x122c23e801109d2) (w 0x13ec59940118602 0x72c4d4803f0022 0x11cc00080190006 0xc04010816b0bbe)))))) (q (q (q (q (q (w 0x4600c80010006 0x1774002810d1029 0xac44de40138ba6 0x7540fe8814803b) (w 0x4944298613000a 0x7438f8057031a 0x4c1be877501a6 0xe8401e875b122e)) (q (w 0xc04008851f0066 0x400c80bb0006 0x4e05580468023 0x400180550ea5) (w 0xafc03e401d8032 0x6144298332803f 0xc0400f8afb09c6 0x14b437f401f89f6))) (q (q (w 0x26c3b683311046 0xc0400f848f096e 0xc28d85db0b3a 0x7423980190002) (w 0x8608687ec803f 0x5c06b8027052d 0x8e448587631256 0x210c43386f90ef2)) (q (w 0x27740d2818f00ce 0x29dc32e85570c8e 0xc0415f80bb0cfa 0xcc4006859d0b1e) (w 0xc00f802106aa 0x11cc00880190002 0x5e1988a76801b 0x1db438b85130045)))) (q (q (q (w 0xd240c280170fda 0x172414584e30016 0x12d408f81d5001e 0xafc00680050ba2) (w 0x400180190602 0x2e008801d08e6 0xcc400080130005 0x4400580190fce)) (q (w 0xcaa004c02d0012 0x1c7440680070a26 0x245c15882b306fa 0x1ebc28f803d1226) (w 0x1e4c001830109ee 0x2ec2ef802d0eb2 0x1e00480010032 0x16ec29f85b50009))) (q (q (w 0xad421c801b0ae6 0x15ec2c0851f0bb6 0xd422687af101a 0x239438c871d09ee) (w 0x191c32788670c32 0xc18080bb0cfa 0x1c3f283310002 0x1852003c0090032)) (q (w 0x16741aa81871166 0x9a406b80288017 0x2c1b1835513ae 0xc0415f81a90662) (w 0xc43f2400b8b1e 0x1404387730016 0x1e4c001801903aa 0x1c403802d0eb2))))) (q (q (q (w 0x2032005c0090002 0x36004800b011e 0x201c00582751019 0x107a005c009000e) (w 0x1f943b9871d0ba6 0x2c0d48191034e 0x201c01687590f26 0x340048001000e)) (q (w 0x2610a8000800f 0xd741af8339103d 0x193c57f82eb0cfa 0x494026891f0cb2) (w 0x164418082bf060e 0x1c00c800301b6 0x2ec2ce80090002 0x1600280010032))) (q (q (w 0x184c44c80bb10c5 0x1c0008019000a 0xc0158018800b 0x12004c0070002) (w 0x2d243f6400b83aa 0x1edc327867d0662 0xe9405d8015123e 0xafc004800b102a)) (w 0x400384530602 0xf8400c80370006 0xa 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h36 h42 h44 h46 h50 h62 h64 h92 h115 h122 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u34 := (R u50 (R u42 (R u36 Z1726 36) 42) 50)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562868 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4096,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u37 Z1969 37),Z3339⟩,⟨Z331,Z1182,(R Z2299 u46 46),Z3660⟩,⟨Z551,Z1397,(R u115 Z2630 115),Z3883⟩,⟨Z774,Z1597,(R u57 Z2924 57),(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4164,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1014,(R u36 Z2022 36),Z3458⟩,⟨(R u65 Z434 65),Z1217,Z2394,Z3722⟩,⟨(R Z587 u44 44),Z1500,(R u124 Z2691 124),Z3913⟩,⟨Z792,Z1634,(R u62 (R u57 Z3112 57) 62),Z4015⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1065 85),(R u57 (R u42 Z2074 42) 57),Z3545⟩,⟨Z480,(R u57 Z1242 57),Z2424,Z3782⟩,⟨(R Z639 u5 5),Z1529,Z2814,Z3935⟩,⟨Z814,(R u36 Z1774 36),Z3246,(R Z4037 u90 90)⟩⟩,⟨⟨Z175,(R u21 Z1130 21),Z2201,Z3587⟩,⟨Z529,Z1341,Z2482,Z3840⟩,⟨Z723,Z1572,(R Z2884 u64 64),Z3960⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),Z3310,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4127,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u115 Z982 115),(R u101 Z1985 101),Z3380⟩,⟨Z353,Z1193,Z2359,Z3670⟩,⟨Z557,Z1405,(R u115 (R Z2643 u113 113) 115),Z3896⟩,⟨Z780,Z1604,(R u57 Z2928 57),Z3987⟩⟩,⟨⟨(R u1 Z90 1),Z1022,(R u36 Z2029 36),Z3508⟩,⟨Z459,Z1221,Z2401,Z3756⟩,⟨(R Z591 u44 44),(R u62 Z1507 62),(R u37 (R u21 Z2720 21) 37),Z3919⟩,⟨Z796,(R Z1654 u92 92),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),Z4019⟩⟩,⟨⟨Z141,Z1076,(R (R (R u42 (R Z2139 u34 34) 42) u44 44) u46 46),Z3564⟩,⟨Z512,Z1256,Z2432,Z3823⟩,⟨(R Z669 u69 69),Z1553,(R u115 Z2838 115),Z3941⟩,⟨Z818,(R u36 Z1825 36),(R (R Z3260 u123 123) u125 125),(R Z4045 u90 90)⟩⟩,⟨⟨Z184,(R u21 Z1142 21),(R (R Z2217 u105 105) u123 123),Z3613⟩,⟨Z534,Z1364,Z2487,Z3866⟩,⟨Z743,Z1582,Z2894,(R Z3964 u90 90)⟩,⟨(R u50 Z898 50),(R u101 Z1896 101),Z3319,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1000,(R u101 Z1995 101),Z3432⟩,⟨Z400,Z1200,Z2383,Z3710⟩,⟨Z561,(R Z1419 u60 60),Z2647,Z3900⟩,⟨Z784,Z1609,(R u57 Z3015 57),Z3997⟩⟩,⟨⟨(R u1 Z103 1),(R Z1039 u92 92),Z2046,Z3514⟩,⟨Z470,Z1225,Z2412,Z3761⟩,⟨(R Z612 u92 92),(R u62 Z1513 62),(R u62 (R u50 Z2764 50) 62),(R Z3923 u90 90)⟩,⟨Z806,(R Z1658 u92 92),Z3231,Z4025⟩⟩,⟨⟨Z155,(R u85 Z1103 85),(R (R (R (R u42 (R Z2143 u34 34) 42) u44 44) u46 46) u58 58),Z3570⟩,⟨Z517,Z1300,(R (R Z2459 u46 46) u64 64),Z3827⟩,⟨(R Z694 u46 46),Z1558,Z2856,Z3945⟩,⟨Z822,(R (R u36 (R Z1840 u34 34) 36) u44 44),(R u124 Z3296 124),Z4051⟩⟩,⟨⟨(R Z268 u5 5),(R u85 Z1156 85),(R (R Z2222 u105 105) u123 123),Z3618⟩,⟨Z542,Z1384,(R u50 Z2554 50),Z3875⟩,⟨Z760,Z1586,Z2909,Z3968⟩,⟨Z921,Z1905,Z3323,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4154,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1010,(R u101 Z2000 101),Z3437⟩,⟨Z404,Z1206,Z2388,Z3716⟩,⟨Z565,(R u85 Z1475 85),(R u36 Z2666 36),Z3904⟩,⟨Z788,(R Z1629 u64 64),(R u124 Z3095 124),Z4006⟩⟩,⟨⟨(R u65 Z117 65),(R u21 (R Z1059 u5 5) 21),Z2057,Z3521⟩,⟨(R u42 Z474 42),Z1229,Z2416,Z3775⟩,⟨(R Z616 u92 92),(R u62 Z1518 62),(R u62 (R u50 Z2770 50) 62),Z3927⟩,⟨Z810,(R u37 (R u1 Z1678 1) 37),(R Z3235 u64 64),Z4033⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1107 85),(R Z2192 u44 44),Z3578⟩,⟨Z521,(R Z1311 u58 58),Z2466,Z3831⟩,⟨Z716,Z1562,(R Z2880 u64 64),Z3951⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 (R Z1844 u34 34) 36) u44 44),Z3300,Z4059⟩⟩,⟨⟨Z287,(R u85 Z1167 85),(R u124 Z2268 124),Z3653⟩,⟨Z546,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R u50 (R Z2566 u34 34) 50) u58 58),Z3879⟩,⟨Z768,Z1591,(R u57 Z2920 57),Z3977⟩,⟨Z944,Z1957,Z3331,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4101,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u115 Z971 115),(R u37 Z1970 37),Z3340⟩,⟨Z334,Z1187,(R u101 Z2304 101),Z3663⟩,⟨Z554,Z1399,(R u115 Z2639 115),Z3885⟩,⟨Z775,Z1598,(R u57 Z2925 57),(R Z3984 u90 90)⟩⟩,⟨⟨(R u65 Z66 65),Z1015,(R u36 Z2023 36),Z3467⟩,⟨(R u65 Z437 65),Z1218,Z2395,Z3724⟩,⟨(R Z588 u44 44),Z1501,(R u37 (R u21 Z2710 21) 37),Z3914⟩,⟨Z793,Z1641,(R u57 Z3117 57),Z4016⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1066 85),(R u57 Z2076 57),Z3547⟩,⟨Z486,(R u57 Z1245 57),Z2425,Z3783⟩,⟨Z645,Z1540,Z2815,Z3936⟩,⟨Z815,(R u115 Z1808 115),Z3257,(R Z4040 u90 90)⟩⟩,⟨⟨Z178,(R u21 Z1131 21),Z2203,Z3589⟩,⟨Z531,Z1347,Z2484,Z3841⟩,⟨Z724,Z1573,(R Z2885 u64 64),Z3961⟩,⟨Z883,(R u101 Z1892 101),(R Z3314 u126 126),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4128,(R u65 Z25 65),(R u65 Z25 65)⟩,Z983,(R u101 Z1986 101),Z3412⟩,⟨Z385,Z1195,Z2370,Z3675⟩,⟨Z558,Z1406,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3897⟩,⟨Z781,Z1605,(R (R u57 Z2929 57) u58 58),Z3988⟩⟩,⟨⟨(R u1 Z91 1),(R Z1036 u92 92),(R u36 Z2030 36),Z3509⟩,⟨Z460,Z1222,Z2406,Z3758⟩,⟨Z598,(R u62 Z1510 62),(R u101 (R u85 Z2736 85) 101),Z3920⟩,⟨Z797,(R Z1655 u92 92),(R u62 (R (R Z3183 u46 46) u58 58) 62),Z4020⟩⟩,⟨⟨Z149,(R u21 Z1078 21),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3566⟩,⟨Z513,Z1293,Z2435,Z3824⟩,⟨(R Z670 u69 69),Z1554,(R u115 Z2839 115),Z3942⟩,⟨Z819,(R u36 Z1828 36),(R Z3261 u125 125),(R Z4046 u90 90)⟩⟩,⟨⟨(R Z190 u100 100),(R u21 Z1143 21),(R Z2218 u105 105),Z3614⟩,⟨Z538,Z1365,(R u50 Z2542 50),Z3868⟩,⟨Z749,Z1583,Z2906,Z3965⟩,⟨(R u50 Z899 50),(R u101 Z1898 101),Z3320,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,(R u101 Z1996 101),Z3433⟩,⟨Z401,Z1201,Z2385,Z3712⟩,⟨Z562,Z1447,(R u50 (R u36 Z2659 36) 50),(R Z3901 u90 90)⟩,⟨Z785,Z1612,(R u124 (R u122 Z3089 122) 124),Z3998⟩⟩,⟨⟨(R u1 Z104 1),(R Z1040 u92 92),Z2051,Z3515⟩,⟨Z471,Z1226,Z2413,Z3762⟩,⟨Z613,Z1514,(R u50 Z2765 50),Z3924⟩,⟨Z807,Z1659,(R Z3232 u64 64),Z4028⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1104 85),Z2170,Z3572⟩,⟨Z518,Z1302,(R (R Z2460 u44 44) u64 64),Z3828⟩,⟨(R Z697 u46 46),Z1559,Z2859,Z3946⟩,⟨Z823,(R u36 (R Z1841 u34 34) 36),(R u124 Z3297 124),Z4052⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1157 85),(R u124 Z2255 124),Z3619⟩,⟨Z543,(R (R Z1388 u89 89) u92 92),(R (R u50 (R Z2562 u34 34) 50) u58 58),Z3876⟩,⟨Z762,Z1587,Z2910,Z3971⟩,⟨(R (R Z934 u90 90) u114 114),(R (R Z1931 u34 34) u46 46),Z3325,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4155,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1011,Z2011,Z3439⟩,⟨Z405,Z1213,Z2389,Z3718⟩,⟨Z566,(R u85 Z1481 85),(R u124 (R u115 Z2678 115) 124),Z3905⟩,⟨Z789,(R Z1630 u64 64),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z4007⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1060 85),(R Z2060 u100 100),Z3522⟩,⟨(R u42 Z475 42),Z1230,Z2418,Z3776⟩,⟨(R Z617 u92 92),(R u62 Z1519 62),(R u62 (R u50 Z2771 50) 62),Z3930⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),(R Z3236 u64 64),(R Z4034 u90 90)⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1108 85),(R Z2193 u44 44),Z3579⟩,⟨Z522,(R Z1312 u58 58),Z2471,Z3832⟩,⟨Z718,Z1563,(R Z2881 u64 64),Z3952⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),(R u124 Z3307 124),Z4060⟩⟩,⟨⟨Z288,(R u85 Z1168 85),(R (R Z2271 u100 100) u106 106),Z3654⟩,⟨Z547,(R (R Z1393 u89 89) u123 123),(R (R u50 (R Z2567 u34 34) 50) u58 58),Z3880⟩,⟨Z771,Z1592,(R u57 Z2921 57),Z3980⟩,⟨Z953,(R u37 Z1959 37),Z3333,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4102,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u115 Z972 115),(R u37 Z1972 37),Z3341⟩,⟨(R Z349 u69 69),Z1189,(R u101 Z2317 101),Z3665⟩,⟨Z555,Z1400,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3886⟩,⟨Z777,Z1601,(R u57 Z2926 57),Z3985⟩⟩,⟨⟨(R u65 Z69 65),Z1016,Z2025,Z3500⟩,⟨(R u65 Z443 65),Z1219,Z2399,Z3733⟩,⟨(R Z589 u44 44),Z1503,(R u37 (R u21 Z2716 21) 37),Z3917⟩,⟨Z794,Z1642,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),(R Z4017 u90 90)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1068 85),(R u57 Z2080 57),Z3560⟩,⟨Z496,(R u57 Z1248 57),Z2427,Z3820⟩,⟨Z647,(R (R Z1548 u90 90) u126 126),(R Z2829 u51 51),Z3939⟩,⟨Z816,(R u115 Z1811 115),(R (R Z3258 u123 123) u125 125),(R Z4041 u90 90)⟩⟩,⟨⟨Z179,(R u21 Z1133 21),Z2205,Z3598⟩,⟨Z532,Z1362,Z2485,Z3854⟩,⟨Z730,Z1577,Z2889,Z3962⟩,⟨Z894,(R u101 Z1894 101),Z3317,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4129,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,(R u101 Z1987 101),Z3424⟩,⟨Z391,Z1197,(R (R Z2376 u106 106) u126 126),Z3707⟩,⟨Z559,Z1408,(R (R u115 Z2645 115) u123 123),Z3898⟩,⟨Z782,Z1606,(R u57 Z3011 57),Z3989⟩⟩,⟨⟨(R u1 Z92 1),(R Z1037 u92 92),Z2031,Z3510⟩,⟨(R u42 Z463 42),Z1223,Z2409,Z3759⟩,⟨Z600,Z1511,(R u101 (R u85 Z2742 85) 101),Z3921⟩,⟨Z804,Z1656,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z4021⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1080 21),(R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58),Z3568⟩,⟨Z515,Z1294,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3825⟩,⟨Z671,Z1556,(R u115 Z2849 115),Z3943⟩,⟨Z820,(R u36 Z1837 36),(R (R Z3263 u123 123) u125 125),(R Z4049 u90 90)⟩⟩,⟨⟨(R Z191 u100 100),(R u21 Z1144 21),(R (R Z2219 u105 105) u123 123),Z3615⟩,⟨Z539,Z1366,(R u50 Z2545 50),Z3873⟩,⟨Z756,Z1584,Z2907,Z3966⟩,⟨(R u50 Z901 50),(R u101 Z1901 101),Z3321,Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4137,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1003,(R u101 Z1997 101),Z3434⟩,⟨Z402,Z1202,Z2386,Z3713⟩,⟨Z563,(R u21 Z1449 21),(R u50 Z2660 50),Z3902⟩,⟨Z786,Z1627,(R u124 (R u122 Z3090 122) 124),Z3999⟩⟩,⟨⟨Z113,(R Z1041 u92 92),Z2052,Z3517⟩,⟨(R u42 Z472 42),Z1227,Z2414,Z3763⟩,⟨(R Z614 u92 92),(R u62 Z1515 62),(R u50 Z2766 50),Z3925⟩,⟨Z808,(R u37 (R u1 Z1672 1) 37),(R Z3233 u64 64),Z4029⟩⟩,⟨⟨Z158,(R u85 Z1105 85),Z2188,Z3574⟩,⟨Z519,Z1305,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3829⟩,⟨Z703,Z1560,Z2862,Z3947⟩,⟨Z830,(R (R u36 (R Z1842 u34 34) 36) u44 44),Z3298,Z4055⟩⟩,⟨⟨Z284,(R u85 Z1159 85),Z2256,Z3620⟩,⟨Z544,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R u50 Z2563 50) u58 58),Z3877⟩,⟨Z763,Z1588,Z2911,Z3972⟩,⟨Z936,(R u101 Z1933 101),Z3327,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4160,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1012,(R u36 Z2016 36),Z3443⟩,⟨(R u1 Z408 1),Z1215,Z2390,Z3719⟩,⟨Z577,(R u85 Z1487 85),(R u115 Z2680 115),Z3908⟩,⟨Z790,(R Z1631 u64 64),(R u62 (R u57 Z3106 57) 62),Z4009⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1062 85),(R u57 (R u42 Z2067 42) 57),Z3524⟩,⟨(R u42 Z478 42),Z1231,Z2420,Z3778⟩,⟨Z618,(R u62 Z1520 62),(R (R Z2804 u114 114) u126 126),Z3931⟩,⟨Z812,Z1765,Z3237,(R Z4035 u90 90)⟩⟩,⟨⟨Z172,(R u85 Z1111 85),(R Z2194 u44 44),Z3583⟩,⟨Z524,(R Z1313 u58 58),Z2472,Z3833⟩,⟨Z719,Z1566,Z2882,Z3956⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),(R u124 Z3308 124),Z4061⟩⟩,⟨⟨Z290,(R u85 Z1170 85),Z2276,Z3656⟩,⟨Z548,Z1395,(R u115 Z2626 115),Z3881⟩,⟨Z772,Z1595,(R u57 Z2922 57),Z3981⟩,⟨(R Z959 u51 51),(R u37 Z1960 37),Z3335,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4124,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u115 Z980 115),(R u37 Z1974 37),Z3378⟩,⟨(R Z352 u69 69),Z1191,(R (R Z2325 u105 105) u125 125),Z3668⟩,⟨Z556,Z1402,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3895⟩,⟨Z778,Z1602,(R u57 Z2927 57),Z3986⟩⟩,⟨⟨(R u65 Z70 65),Z1021,(R u36 Z2028 36),Z3505⟩,⟨(R (R Z455 u89 89) u105 105),Z1220,Z2400,Z3752⟩,⟨(R Z590 u44 44),(R u62 Z1504 62),(R u37 (R u21 Z2719 21) 37),Z3918⟩,⟨Z795,(R Z1653 u92 92),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4018⟩⟩,⟨⟨Z139,(R u85 (R Z1075 u69 69) 85),(R (R (R (R u42 (R Z2138 u34 34) 42) u44 44) u46 46) u58 58),Z3563⟩,⟨(R (R Z510 u90 90) u106 106),(R u57 Z1251 57),Z2429,Z3821⟩,⟨Z648,(R (R Z1551 u90 90) u126 126),(R u115 Z2837 115),Z3940⟩,⟨Z817,(R Z1813 u100 100),(R (R Z3259 u123 123) u125 125),(R Z4044 u90 90)⟩⟩,⟨⟨Z181,(R u21 Z1140 21),Z2214,Z3610⟩,⟨Z533,Z1363,Z2486,Z3861⟩,⟨Z734,Z1580,Z2892,Z3963⟩,⟨(R u50 Z896 50),(R u101 Z1895 101),Z3318,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4132,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,(R u101 Z1988 101),Z3427⟩,⟨Z398,Z1199,Z2382,Z3708⟩,⟨Z560,Z1411,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3899⟩,⟨Z783,Z1608,(R u57 Z3012 57),Z3991⟩⟩,⟨⟨(R u1 Z102 1),Z1038,Z2045,Z3512⟩,⟨(R u42 Z469 42),Z1224,Z2411,Z3760⟩,⟨Z606,Z1512,Z2753,Z3922⟩,⟨Z805,(R Z1657 u92 92),Z3211,Z4024⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1085 21),(R (R (R u42 (R Z2142 u34 34) 42) u46 46) u58 58),Z3569⟩,⟨Z516,Z1299,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3826⟩,⟨Z683,Z1557,(R u115 Z2850 115),(R Z3944 u90 90)⟩,⟨Z821,(R (R u36 (R Z1839 u34 34) 36) u44 44),(R u124 Z3295 124),Z4050⟩⟩,⟨⟨Z247,(R u21 Z1145 21),(R (R Z2220 u105 105) u123 123),Z3616⟩,⟨Z541,Z1367,(R u50 Z2548 50),Z3874⟩,⟨Z757,Z1585,Z2908,Z3967⟩,⟨(R u50 Z903 50),(R u101 (R Z1904 u69 69) 101),Z3322,Z4078⟩⟩⟩,⟨⟨⟨⟨Z35,Z4140,Z35,Z35⟩,Z1007,(R u101 Z1998 101),Z3436⟩,⟨Z403,Z1205,Z2387,Z3715⟩,⟨Z564,Z1470,(R u50 (R u36 Z2663 36) 50),Z3903⟩,⟨Z787,(R Z1628 u64 64),(R u124 (R u122 Z3092 122) 124),Z4000⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1057 21),Z2053,Z3519⟩,⟨Z473,Z1228,Z2415,Z3764⟩,⟨(R Z615 u92 92),(R u62 Z1516 62),(R u62 Z2767 62),Z3926⟩,⟨Z809,(R u37 (R u1 Z1677 1) 37),(R Z3234 u64 64),Z4030⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1106 85),(R Z2191 u44 44),Z3575⟩,⟨Z520,(R Z1310 u58 58),Z2464,Z3830⟩,⟨Z708,Z1561,Z2863,Z3948⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u36 Z1843 36) u44 44),Z3299,Z4056⟩⟩,⟨⟨Z285,(R u85 Z1166 85),(R u124 Z2259 124),Z3652⟩,⟨Z545,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R u50 (R Z2565 u34 34) 50) u58 58),Z3878⟩,⟨Z765,Z1589,(R u57 Z2919 57),Z3976⟩,⟨Z941,(R u101 Z1934 101),Z3328,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4161,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1013,Z2019,Z3454⟩,⟨(R u1 Z411 1),Z1216,Z2392,Z3721⟩,⟨Z582,(R (R Z1496 u89 89) u125 125),(R u124 (R u115 Z2682 115) 124),Z3909⟩,⟨Z791,(R Z1632 u64 64),(R u62 (R u57 Z3111 57) 62),Z4010⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1064 85),(R u57 (R u42 Z2070 42) 57),Z3525⟩,⟨(R u42 Z479 42),(R u57 Z1239 57),Z2421,Z3780⟩,⟨Z622,Z1521,Z2806,Z3934⟩,⟨Z813,(R u36 Z1770 36),Z3245,(R Z4036 u90 90)⟩⟩,⟨⟨Z173,Z1128,(R Z2195 u44 44),Z3586⟩,⟨Z528,(R Z1314 u58 58),Z2479,Z3835⟩,⟨Z720,Z1571,(R Z2883 u64 64),Z3957⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),(R u124 Z3309 124),Z4064⟩⟩,⟨⟨Z291,(R u85 Z1171 85),(R u37 Z2291 37),Z3658⟩,⟨Z550,Z1396,(R u115 Z2627 115),Z3882⟩,⟨Z773,Z1596,(R u57 Z2923 57),Z3982⟩,⟨(R u115 Z969 115),(R u37 Z1961 37),Z3337,Z4095⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
