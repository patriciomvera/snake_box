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
private def s2569932 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 69823350956063) (lf 3408193) (lf 9518817198302440767492)) (node (lf 30238650327059) (lf 132506252353743) (lf 15771762704) (lf 30238650327059)) (node (lf 417827) (lf 130857387475110) (lf 1925283) (lf 417827)) (node (lf 62126769446959) (lf 25502367852) (lf 15436873830) (lf 62126769446959))) (node (node (lf 11074084997) (lf 11806208975238779568176) (lf 3375461) (lf 11074084997)) (node (lf 720660063086346376) (lf 14967087323) (lf 1925272) (lf 720660063086346376)) (node (lf 88859811084653856798556166) (lf 909419) (lf 139649252048936) (lf 88859811084653856798556166)) (node (lf 7084346957107568115856) (lf 140754603065534) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 92918464454791) (lf 1630279) (lf 3482023) (lf 92918464454791)) (node (lf 10478020867438799912972) (lf 140202699612375) (lf 131951865233436) (lf 10478020867438799912972)) (node (lf 89464347826477860678565896) (lf 9372026984762365821102) (lf 15033876534) (lf 89464347826477860678565896)) (node (lf 93696104730989123407757334) (lf 3293443) (lf 93696104730989123407757334) (lf 93696104730989123407757334))) (node (node (lf 7674566190327676371080) (lf 1925339) (lf 3408255) (lf 7674566190327676371080)) (node (lf 35736342732817) (lf 195720049868836) (lf 11275624488) (lf 35736342732817)) (node (lf 1925295) (lf 974947) (lf 1835075) (lf 1925295)) (node (lf 12819325083) (lf 3522857) (lf 12819325083) (lf 12819325083)))) (node (node (node (lf 1597573) (lf 106115691405495) (lf 3375433) (lf 1597573)) (node (lf 100615582834835) (lf 132506252353681) (lf 1245219) (lf 100615582834835)) (node (lf 1351717) (lf 7047274537) (lf 17046986878) (lf 1351717)) (node (lf 62126769446953) (lf 25502253116) (lf 17047486590) (lf 62126769446953))) (node (node (lf 4764917767) (lf 11806208974138999439392) (lf 3506533) (lf 4764917767)) (node (lf 87971199107208) (lf 123709890977949) (lf 10469269532) (lf 87971199107208)) (node (lf 127004935774343) (lf 893005) (lf 1597492) (lf 127004935774343)) (node (lf 3959857203) (lf 17249067233) (lf 3959857203) (lf 3959857203))) (node (node (lf 92919001391241) (lf 1035941177349128326) (lf 3424627) (lf 92919001391241)) (node (lf 8117414157133615890572) (lf 140202699579551) (lf 92369580261406) (lf 8117414157133615890572)) (node (lf 128104984289417) (lf 13577312605488510992464) (lf 139650191573046) (lf 128104984289417)) (node (lf 12752183462) (lf 3277079) (lf 12752183462) (lf 12752183462))) (node (node (lf 10403094675) (lf 15906611405) (lf 10201726992) (lf 10403094675)) (node (lf 88521223381137) (lf 108203214782563847118798918) (lf 12215148598) (lf 88521223381137)) (node (lf 4094042157) (lf 1007667) (lf 1925187) (lf 4094042157)) (node (lf 4362575925) (lf 3391797) (lf 4362575925) (lf 4362575925)))) (node (node (node (lf 1335443) (lf 140200686117047) (lf 3293515) (lf 1335443)) (node (lf 118208171548823) (lf 679955) (lf 12215058486) (lf 118208171548823)) (node (lf 3557138469) (lf 925801) (lf 11274838056) (lf 3557138469)) (node (lf 106114751783057) (lf 14093884496544902398014) (lf 16107044971) (lf 106114751783057))) (node (node (lf 13355835527) (lf 1153027620231151776) (lf 3424615) (lf 13355835527)) (node (lf 50029859676187) (lf 69825364451359) (lf 100066027552796) (lf 50029859676187)) (node (lf 26940786663461) (lf 69826572574767) (lf 876596) (lf 26940786663461)) (node (lf 11363446580124630417428) (lf 141304358772929) (lf 11363446580124630417428) (lf 11363446580124630417428))) (node (node (lf 95117487743109) (lf 1695949) (lf 3391869) (lf 95117487743109)) (node (lf 122608365609119) (lf 1153045214564942032) (lf 13087522846) (lf 122608365609119)) (node (lf 1044931881915957384) (lf 13577312604388730732592) (lf 15033958464) (lf 1044931881915957384)) (node (lf 35737953558581) (lf 3408159) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 3556941843) (lf 16040730831) (lf 92368640737296) (lf 3556941843)) (node (lf 123708011454621) (lf 131407277777095) (lf 1753123) (lf 123708011454621)) (node (lf 4228259887) (lf 13651140118577370775602) (lf 17046683715) (lf 4228259887)) (node (lf 4094074909) (lf 3522869) (lf 4094074909) (lf 4094074909)))) (node (node (node (lf 1409359877) (lf 9371806279240076607646) (lf 3539285) (lf 1409359877)) (node (lf 118209782145171) (lf 14899929238) (lf 1753240) (lf 118209782145171)) (node (lf 30239321546759) (lf 16175145191) (lf 126455112319016) (lf 30239321546759)) (node (lf 132504104607917) (lf 141304358887647) (lf 139654083887216) (lf 132504104607917))) (node (node (lf 1122313) (lf 581699) (lf 3375473) (lf 1122313)) (node (lf 981886983818403986) (lf 140202833862871) (lf 14362574876) (lf 981886983818403986)) (node (lf 89464347826477860678582308) (lf 140203907735727) (lf 105565330604086) (lf 89464347826477860678582308)) (node (lf 93694038668630720082395158) (lf 141303419248833) (lf 93694038668630720082395158) (lf 93694038668630720082395158))) (node (node (lf 43432789811215) (lf 1695939) (lf 3506557) (lf 43432789811215)) (node (lf 1318945) (lf 1153045214430625952) (lf 15771877406) (lf 1318945)) (node (lf 1532077) (lf 132506789224625) (lf 131954281152576) (lf 1532077)) (node (lf 1531963) (lf 3375401) (lf 1531963) (lf 1531963))) (node (node (lf 86321931657363) (lf 13893165199) (lf 9664225296) (lf 86321931657363)) (node (lf 123708011454609) (lf 130857454854342) (lf 15435874339) (lf 123708011454609)) (node (lf 12819226767) (lf 2105577) (lf 1753195) (lf 12819226767)) (node (lf 103916332482716) (lf 3473719) (lf 103916332482716) (lf 103916332482716))))) (node (node (node (node (lf 1106053) (lf 34638576148511) (lf 3440961) (lf 1106053)) (node (lf 30238650327047) (lf 123709085573265) (lf 131951059927056) (lf 30238650327047)) (node (lf 811043) (lf 1908841) (lf 16107044899) (lf 811043)) (node (lf 62125695672361) (lf 208915397443644) (lf 1835115) (lf 62125695672361))) (node (node (lf 10000375941) (lf 11806208975238779568160) (lf 3391845) (lf 10000375941)) (node (lf 720660063086346376) (lf 14832853147) (lf 16107372656) (lf 720660063086346376)) (node (lf 100617059377319) (lf 1941739) (lf 12214255668) (lf 100617059377319)) (node (lf 8855301943827497320616) (lf 140754602934462) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 92919001325703) (lf 127008023109831) (lf 3539313) (lf 92919001325703)) (node (lf 88521223397525) (lf 122610245099679) (lf 139648446742556) (lf 88521223397525)) (node (lf 97318121824393) (lf 9372022478413690945710) (lf 126456051843126) (lf 97318121824393)) (node (lf 93696104730988573316399126) (lf 3416479) (lf 93696104730988573316399126) (lf 93696104730988573316399126))) (node (node (lf 7674638256168252833928) (lf 1053962173398220994) (lf 3441023) (lf 7674638256168252833928)) (node (lf 88521357631641) (lf 195720318353444) (lf 426019) (lf 88521357631641)) (node (lf 1532067) (lf 974899) (lf 1835203) (lf 1532067)) (node (lf 1548349) (lf 3244331) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1204359) (lf 140200686117051) (lf 3408201) (lf 1204359)) (node (lf 118207768879251) (lf 1008921229322190992) (lf 1335448) (lf 118207768879251)) (node (lf 29140078370853) (lf 7584161895) (lf 11274715176) (lf 29140078370853)) (node (lf 62125695639569) (lf 2089087) (lf 15772467302) (lf 62125695639569))) (node (node (lf 10134560903) (lf 106115691323553) (lf 3539301) (lf 10134560903)) (node (lf 87971199090824) (lf 123709890863261) (lf 10940022812) (lf 87971199090824)) (node (lf 8486285992611741450374) (lf 892973) (lf 1753140) (lf 8486285992611741450374)) (node (lf 33538930286629) (lf 17249067201) (lf 33538930286629) (lf 33538930286629))) (node (node (lf 756683911430455428) (lf 663623) (lf 3252619) (lf 756683911430455428)) (node (lf 52229017165847) (lf 141302345490653) (lf 10603626526) (lf 52229017165847)) (node (lf 792726454291169416) (lf 13577312605488510992432) (lf 12885450816) (lf 792726454291169416)) (node (lf 12752183446) (lf 3391773) (lf 12752183446) (lf 12752183446))) (node (node (lf 10403111059) (lf 14832738445) (lf 85771570872336) (lf 10403111059)) (node (lf 106113677893785) (lf 108203214782563847118798886) (lf 12885426211) (lf 106113677893785)) (node (lf 11879686285) (lf 811091) (lf 1925315) (lf 11879686285)) (node (lf 4362575917) (lf 3424565) (lf 4362575917) (lf 4362575917)))) (node (node (node (lf 1597587) (lf 140200686117039) (lf 3424597) (lf 1597587)) (node (lf 100615582834823) (lf 22817685524) (lf 12886147136) (lf 100615582834823)) (node (lf 94569074278532) (lf 7584161833) (lf 13087604776) (lf 94569074278532)) (node (lf 132504104607919) (lf 14093884496544365527102) (lf 16108052592) (lf 132504104607919))) (node (node (lf 11208417415) (lf 1153027620231053472) (lf 3457383) (lf 11208417415)) (node (lf 837756402579759250) (lf 123710025195735) (lf 105563585773596) (lf 837756402579759250)) (node (lf 31339370061861) (lf 69826438291535) (lf 1925172) (lf 31339370061861)) (node (lf 11363464594523139899412) (lf 17248952545) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 112710479093893) (lf 1679555) (lf 3416479) (lf 112710479093893)) (node (lf 105014031999119) (lf 1013431976714698912) (lf 14362591262) (lf 105014031999119)) (node (lf 1044931881915941000) (lf 132507192074449) (lf 126456722931776) (lf 1044931881915941000)) (node (lf 31339772813353) (lf 3440927) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 29139004465157) (lf 14027448463) (lf 9664102416) (lf 29139004465157)) (node (lf 106113677861009) (lf 131407277777063) (lf 1753251) (lf 106113677861009)) (node (lf 16040468655) (lf 8523800679) (lf 17047249022) (lf 16040468655)) (node (lf 4094009373) (lf 3359031) (lf 4094009373) (lf 4094009373)))) (node (node (node (lf 2483200005) (lf 1581121) (lf 3391835) (lf 2483200005)) (node (lf 118209782210711) (lf 14430027926) (lf 1835160) (lf 118209782210711)) (node (lf 56628540153895) (lf 15638257833) (lf 11275165736) (lf 56628540153895)) (node (lf 106114751733905) (lf 141304358887615) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 2751537159) (lf 680003) (lf 3408241) (lf 2751537159)) (node (lf 981886983952621714) (lf 123710025162911) (lf 15033663516) (lf 981886983952621714)) (node (lf 89464347790445215167578120) (lf 140203773452495) (lf 12214362166) (lf 89464347790445215167578120)) (node (lf 93696104730989123407855654) (lf 3227907) (lf 93696104730989123407855654) (lf 93696104730989123407855654))) (node (node (lf 927837191354310790) (lf 1794255) (lf 3539325) (lf 927837191354310790)) (node (lf 18144022470673) (lf 843875) (lf 131951999451166) (lf 18144022470673)) (node (lf 1925293) (lf 9445818464107210014928) (lf 139650862661696) (lf 1925293)) (node (lf 4228358203) (lf 3408169) (lf 4228358203) (lf 4228358203))) (node (node (lf 86321931657349) (lf 16040845519) (lf 13087408144) (lf 86321931657349)) (node (lf 1335331) (lf 130857454854310) (lf 15436374118) (lf 1335331)) (node (lf 16040583343) (lf 2097384) (lf 1925334) (lf 16040583343)) (node (lf 1564735) (lf 3506487) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 1204357) (lf 34638307647519) (lf 3522881) (lf 1204357)) (node (lf 1252017190627065862) (lf 132506252353741) (lf 139647641436176) (lf 1252017190627065862)) (node (lf 1351843) (lf 7584161895) (lf 16107462768) (lf 1351843)) (node (lf 62126769446957) (lf 25502367804) (lf 1925344) (lf 62126769446957))) (node (node (lf 11074183301) (lf 11806208975238779502624) (lf 3424613) (lf 11074183301)) (node (lf 87971199107220) (lf 14967070875) (lf 17046896766) (lf 87971199107220)) (node (lf 100616656707719) (lf 1958123) (lf 12885426228) (lf 100616656707719)) (node (lf 8855234388183685070992) (lf 140203706269886) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 84122371432581) (lf 127008023044231) (lf 3359091) (lf 84122371432581)) (node (lf 6936696433977169445004) (lf 140202699579599) (lf 10603487262) (lf 6936696433977169445004)) (node (lf 128104984289447) (lf 1974385) (lf 15772074038) (lf 128104984289447)) (node (lf 105015642742935) (lf 3547567) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 1543675923) (lf 1679437) (lf 3473791) (lf 1543675923)) (node (lf 106113677910169) (lf 1892455) (lf 1335348) (lf 106113677910169)) (node (lf 1925307) (lf 1007715) (lf 15435874371) (lf 1925307)) (node (lf 4094124085) (lf 3309867) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 1335431) (lf 106115691372719) (lf 3490121) (lf 1335431)) (node (lf 87421443301511) (lf 1080978823360118928) (lf 11275534376) (lf 87421443301511)) (node (lf 3020234789) (lf 62129454243881) (lf 100066832859176) (lf 3020234789)) (node (lf 62126769446929) (lf 14093884496544902529118) (lf 131956831289446) (lf 62126769446929))) (node (node (lf 11208302727) (lf 141300197744817) (lf 3359079) (lf 11208302727)) (node (lf 17044376608787) (lf 121510666272924) (lf 92369446043676) (lf 17044376608787)) (node (lf 8486322024707295297670) (lf 1957999) (lf 1835060) (lf 8486322024707295297670)) (node (lf 11363464596172608782372) (lf 141304358904033) (lf 11363464596172608782372) (lf 11363464596172608782372))) (node (node (lf 24740957921293) (lf 1477237857751449608) (lf 3449251) (lf 24740957921293)) (node (lf 86441664369572614550798358) (lf 123710025212065) (lf 105563719991326) (lf 86441664369572614550798358)) (node (lf 1044931881915957412) (lf 111225344864161882050265136) (lf 13087801408) (lf 1044931881915957412)) (node (lf 12282282134) (lf 3440925) (lf 12282282134) (lf 12282282134))) (node (node (lf 1220629) (lf 14027448519) (lf 9663963152) (lf 1220629)) (node (lf 123705863938201) (lf 108203214755541699262988326) (lf 12886237248) (lf 123705863938201)) (node (lf 12684992653) (lf 811059) (lf 16107044931) (lf 12684992653)) (node (lf 4362575901) (lf 3473717) (lf 4362575901) (lf 4362575901)))) (node (node (node (lf 873787397950718084) (lf 140200686117023) (lf 3473749) (lf 873787397950718084)) (node (lf 118207768879239) (lf 14899929286) (lf 1245251) (lf 118207768879239)) (node (lf 1368103) (lf 860201) (lf 14362673192) (lf 1368103)) (node (lf 106114751766697) (lf 14093884494345342271550) (lf 17046683755) (lf 106114751766697))) (node (node (lf 13355901063) (lf 1153027620096835744) (lf 3539303) (lf 13355901063)) (node (lf 981871590655615122) (lf 140202833862875) (lf 10469531676) (lf 981871590655615122)) (node (lf 31338833158153) (lf 69826438291503) (lf 16107044916) (lf 31338833158153)) (node (lf 11363464596172608667668) (lf 17248952513) (lf 11363464596172608667668) (lf 11363464596172608667668))) (node (node (lf 17043571204103) (lf 1794253) (lf 3441021) (lf 17043571204103)) (node (lf 8191075032088930599054) (lf 1153045214564941984) (lf 15033679902) (lf 8191075032088930599054)) (node (lf 10994736881380318609442) (lf 132507192074417) (lf 12885778496) (lf 10994736881380318609442)) (node (lf 35737953558569) (lf 3490079) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 3557007381) (lf 14966972615) (lf 100065222246416) (lf 3557007381)) (node (lf 123705863905425) (lf 128108608413863) (lf 1835043) (lf 123705863905425)) (node (lf 12819226791) (lf 8523800631) (lf 1835222) (lf 12819226791)) (node (lf 106115557187741) (lf 3408183) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 9463472261) (lf 35738356260913) (lf 3318163) (lf 9463472261)) (node (lf 118209782145159) (lf 122060220711062) (lf 15436284006) (lf 118209782145159)) (node (lf 56628540203047) (lf 16175145129) (lf 15771959336) (lf 56628540203047)) (node (lf 132504104607913) (lf 141304358756543) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 2751602697) (lf 811075) (lf 3441009) (lf 2751602697)) (node (lf 1286173) (lf 140202833862863) (lf 126454307012636) (lf 1286173)) (node (lf 89464347826474012186542088) (lf 9372026984762366017742) (lf 13087719478) (lf 89464347826474012186542088)) (node (lf 93696104730989123407855638) (lf 3252619) (lf 93696104730989123407855638) (lf 93696104730989123407855638))) (node (node (lf 1187857) (lf 1925327) (lf 3359103) (lf 1187857)) (node (lf 35736342749213) (lf 195720318353506) (lf 139648580960286) (lf 35736342749213)) (node (lf 1433763) (lf 9445818464107209818288) (lf 1753155) (lf 1433763)) (node (lf 12819341499) (lf 3424553) (lf 12819341499) (lf 12819341499))) (node (node (lf 85771907383428) (lf 1712209) (lf 14362476560) (lf 85771907383428)) (node (lf 303139) (lf 1071984270166769830) (lf 1925155) (lf 303139)) (node (lf 1450033) (lf 1040507) (lf 16107880560) (lf 1450033)) (node (lf 35738356211743) (lf 3522871) (lf 35738356211743) (lf 35738356211743))))) (node (node (node (node (lf 1335429) (lf 69823216672799) (lf 3547567) (lf 1335429)) (node (lf 87421443301523) (lf 123709085556881) (lf 10470227996) (lf 87421443301523)) (node (lf 1368227) (lf 860263) (lf 17046683683) (lf 1368227)) (node (lf 35737416572945) (lf 208915397443644) (lf 16107962480) (lf 35737416572945))) (node (node (lf 2617434119) (lf 11806208975238511067168) (lf 3457381) (lf 2617434119)) (node (lf 84122707067016) (lf 122060556427418) (lf 86871887822876) (lf 84122707067016)) (node (lf 127005875314855) (lf 925805) (lf 548916) (lf 127005875314855)) (node (lf 3691421747) (lf 17249067249) (lf 3691421747) (lf 3691421747))) (node (node (lf 92919001325701) (lf 963883583311200390) (lf 3391859) (lf 92919001325701)) (node (lf 8117288054694580748428) (lf 122609976598687) (lf 10940039198) (lf 8117288054694580748428)) (node (lf 128104447402121) (lf 62129856946225) (lf 131953610063926) (lf 128104447402121)) (node (lf 104465886920854) (lf 3383707) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 10134659219) (lf 14832771277) (lf 3539327) (lf 10134659219)) (node (lf 123705863954585) (lf 61029808136231) (lf 12214255651) (lf 123705863954585)) (node (lf 1053944579064430754) (lf 1007699) (lf 15436636262) (lf 1053944579064430754)) (node (lf 35738221977629) (lf 3375413) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 1597575) (lf 106115691372703) (lf 3539273) (lf 1597575)) (node (lf 100615985504407) (lf 745555) (lf 1245236) (lf 100615985504407)) (node (lf 3557105701) (lf 7047274537) (lf 105564391079976) (lf 3557105701)) (node (lf 106114751783081) (lf 14093884496544902529086) (lf 139653412798566) (lf 106114751783081))) (node (node (lf 13355786375) (lf 1153027620231151792) (lf 3408231) (lf 13355786375)) (node (lf 32437673631771) (lf 1826911) (lf 10469408796) (lf 32437673631771)) (node (lf 1384489) (lf 69826572574823) (lf 15435874356) (lf 1384489)) (node (lf 11363464596172608782356) (lf 141304358904001) (lf 11363464596172608782356) (lf 11363464596172608782356))) (node (node (lf 86321394720901) (lf 12175328519692063703106) (lf 3375485) (lf 86321394720901)) (node (lf 86441664369572614550765582) (lf 141302345490593) (lf 10603749406) (lf 86441664369572614550765582)) (node (lf 1044928033423917192) (lf 13577312605488242360368) (lf 14362869824) (lf 1044928033423917192)) (node (lf 104465886920854) (lf 3522845) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 29139004465171) (lf 14966989007) (lf 10939924496) (lf 29139004465171)) (node (lf 123705863938193) (lf 108203214782563847118569510) (lf 1335363) (lf 123705863938193)) (node (lf 3288719399) (lf 679987) (lf 16107724912) (lf 3288719399)) (node (lf 4094074925) (lf 3506485) (lf 4094074925) (lf 4094074925)))) (node (node (node (lf 1089541) (lf 9371810785588751483038) (lf 3490133) (lf 1089541)) (node (lf 118209782161559) (lf 122060220711062) (lf 1597592) (lf 118209782161559)) (node (lf 30239724216359) (lf 7584161833) (lf 15033761832) (lf 30239724216359)) (node (lf 106114751766673) (lf 115457101795695841518534718) (lf 17047576702) (lf 106114751766673))) (node (node (lf 13356032135) (lf 1597507) (lf 3285391) (lf 13356032135)) (node (lf 981886983952629915) (lf 123710025162959) (lf 13087506460) (lf 981886983952629915)) (node (lf 57728186064937) (lf 140203907735783) (lf 17046683700) (lf 57728186064937)) (node (lf 1499191) (lf 17248821441) (lf 1499191) (lf 1499191))) (node (node (lf 25840603766799) (lf 1925325) (lf 3473789) (lf 25840603766799)) (node (lf 8191210140627843072142) (lf 1153045214564843680) (lf 126454441230366) (lf 8191210140627843072142)) (node (lf 1433773) (lf 141303419314353) (lf 15772155968) (lf 1433773)) (node (lf 35737953542185) (lf 3309863) (lf 35737953542185) (lf 35737953542185))) (node (node (lf 3556941829) (lf 16040714439) (lf 105562780467216) (lf 3556941829)) (node (lf 123708011454617) (lf 131407143297191) (lf 1835171) (lf 123708011454617)) (node (lf 16040452263) (lf 7986798647) (lf 15436791910) (lf 16040452263)) (node (lf 106115557073053) (lf 3424567) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 10000343173) (lf 96716463925156082222497824) (lf 3514795) (lf 10000343173)) (node (lf 7896026205551422750854) (lf 12765696389844703002650) (lf 1245291) (lf 7896026205551422750854)) (node (lf 56628540137479) (lf 131957033582760) (lf 131952670539816) (lf 56628540137479)) (node (lf 132504104607889) (lf 140754603065566) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 84122371432583) (lf 1630403) (lf 3457393) (lf 84122371432583)) (node (lf 10478020867438799962132) (lf 140202833862815) (lf 15771861020) (lf 10478020867438799962132)) (node (lf 89464347826477860678582280) (lf 8855513644349823500462) (lf 14362787894) (lf 89464347826477860678582280)) (node (lf 93696104703966975552176150) (lf 3260675) (lf 93696104703966975552176150) (lf 93696104703966975552176150))) (node (node (lf 6493974569610265067656) (lf 1794243) (lf 3383707) (lf 6493974569610265067656)) (node (lf 35736342749201) (lf 1603340847951921188) (lf 11274616867) (lf 35736342749201)) (node (lf 1532079) (lf 1007735) (lf 1753283) (lf 1532079)) (node (lf 12685107355) (lf 3457321) (lf 12685107355) (lf 12685107355))) (node (node (lf 1237015) (lf 7583965201) (lf 15033565200) (lf 1237015)) (node (lf 319523) (lf 127558852591782) (lf 1335403) (lf 319523)) (node (lf 62125695688745) (lf 1007675) (lf 17047404670) (lf 62125695688745)) (node (lf 69823350956087) (lf 3375425) (lf 69823350956087) (lf 69823350956087))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166e01f80450029 0x81c2cec37d0721 0x84c0b3459f86ea 0x114c21145a18416) (w 0xa522d2c43b0b47 0x117c1f945a7858a 0x16ae22984508b53 0x2ea2d6c32f071d)) (q (w 0x31e06380c903be 0x77e15e82b504c5 0x117215ac0910531 0x16c622785af88be) (w 0x21e043808d0029 0xe04046c5ab0875 0x2a22dac3490b67 0xb6c17445b781ca))) (q (q (w 0xf2e22983ca8b73 0xdc22ddc4530801 0xfaa1e3c3c7088a 0x16a41f34445889a) (w 0x16fe09382fe8b7b 0x104a2e0c5bb07d1 0xaec14c4413889a 0x17160ff83908b87)) (q (w 0x59a2e3c45f089d 0x117c21c45c9832a 0xf9420e84108b97 0x732127c155049e) (w 0x8541194411824a 0xdb417045cd81ca 0xb2616482b48b9f 0xfba2e8c45307d1)))) (q (q (q (w 0x71a2e9c417083e 0x170411445d58246 0x17661b782928baf 0x107c20b45db8366) (w 0x14b407b8524882f 0x15d407b854e8bbb 0x3b407585508bbf 0x3b407184d48bc3)) (q (w 0x179615d82968bc7 0x10842f3c45f0859 0xf961f281548bd3 0xb5a2f5c2ab03bd) (w 0x11722f6c0e7057e 0x17be1c785cb8b96 0x522f8c12902a1 0x522f9c0950116))) (q (q (w 0x22c263c4c709a2 0x134a268c091012a 0x1344279855f010e 0x41c0e684e8810f) (w 0x17d6222845489a3 0x113a2fbc44d08a9 0xdd41c281bb0b52 0x522fcc37d03fe)) (q (w 0x2942fdc07b00f2 0x16ee2dd84508bfb 0x7a42fc45ff8446 0xfa422983da8c03) (w 0x62418981ad0272 0x1ec05543e9821e 0xf7422684028c07 0xfde22683f687bb))))) (q (q (q (q (w 0xe440dd840388c6 0x181e01e84688c0b 0x41f1844b0775 0xf0c22883848897) (w 0x18260d381ac8787 0x744305c1a70375 0xb82307c3750c1b 0xdac16e4611821e)) (q (w 0x185608781388c27 0x7fc30746178626 0x18660ff86048c1f 0x43c30dc31505c1) (w 0x187e10482308c3b 0xdea310c44f0709 0x8fc123462385ea 0x18961938546848f))) (q (q (w 0x88a313c5ff0709 0xe0a314c1af0b82 0x107c206462b8b76 0x18b61a38382881b) (w 0x2317c41308a9 0x6c21ddc3bd0776 0xc9c1c043bd821e 0x1fc15782988c63)) (q (w 0xf861e283e08c67 0x147a1fec3c507f9 0xf141f846358c3a 0xfc60cd8062878b) (w 0x552225c44b02a9 0xdb40dd415587c6 0x1484093854887c7 0x18e61b282dc8c6f)))) (q (q (q (w 0x10fa31dc5bb0711 0x1fc14c443f8882 0x18fe0c486168c7b 0xf7a320c5a307b5) (w 0x8441d046438882 0x7041b181b88c8b 0x7060d381be8373 0xd8e1be81ff0c4d)) (q (w 0x4f2313c3270705 0xe12323c10f062a 0x11641f781af06d2 0x14540eb854e88b3) (w 0x18602280608c93 0x18660d383750c31 0x192e1f9845f07b1 0x1802326c1fd0c19))) (q (q (w 0x13c0304601834e 0x193e1938388809f 0x115a328c1f10965 0xda41ef83830882) (w 0xc9c0f483e90c7e 0xfa604b829887bf 0xd2a329c10f0a29 0xe7a32ac38d0b96)) (q (w 0x11541c446578572 0xfae0f483eb089a 0x29402385f30afd 0x1d426180ed0156) (w 0x69c1f581af00da 0xc9c29081270a92 0x4540f484a507be 0xedc2ad823f020e)))))) (q (q (q (q (q (w 0x188c2c483b30b32 0x75c31b45f38a6e 0x156c2f9853703a2 0x17ce3118589076e) (w 0x49c2a081d10a59 0x17cc1d483ab0aa2 0x75c29646378c46 0xeac2a886370a2e)) (q (w 0x18de31185f30752 0x18dc08a83df0a59 0xeac2a883a70b0e 0x18de31185f30752) (w 0x1094326836105b9 0x1154229844d07ea 0x117c210465988a2 0x183416e83f30cb7))) (q (q (w 0x19641c1835f06ca 0xb2426a831103fa 0x4542ba81e9064e 0x18dc28b81270a82) (w 0x154429683a70b0e 0x188c2f983a90756 0x188c2f983a90936 0x17ce04781ca87e7)) (q (w 0x6c4311c36d05bd 0x25c2f085fc8c6f 0x17be2f7834a8bfb 0xe3232cc2950a55) (w 0x2c4127438d865e 0x196c22e465d815e 0x196e226846288bb 0x148a32fc1c90a45)))) (q (q (q (w 0x7342914661841e 0x17de2fb84248cc7 0x199e17186658706 0x7e2334c2b70529) (w 0xa52335c23301e2 0x26414d466d8566 0x84415c83a28cdf 0x7d40fb81668ce3)) (q (w 0x19d615f83a28ce7 0x31406482a90175 0x316078823502d6 0xbac1c185c70859) (w 0x14aa0b5c2db064e 0x7322e3c3b70ce2 0xd0233bc035006e 0xcd4127467984ee))) (q (q (w 0x113421e424f8666 0x4aa199c4310696 0x74c292433582ea 0xccc175443d8a72) (w 0x19ee01680a88667 0xcd233ec0970535 0xa6c0e681cb0cee 0x3b403e4335812e)) (q (w 0xc01680a9014e 0x72c0ba812b0016 0xcbc0b5467f839a 0xcd42a7416b86fa) (w 0x4bc29281d30a72 0xcca340c49309da 0xcce16d832f064e 0xfe41cb83690385))))) (q (q (q (q (w 0x10cc226844108c6 0x16941a546838862 0x1a1e1db837a8d0b 0x176a344c30305c1) (w 0x19ca2edc07503e2 0x1a2e1198235041a 0x64c0b386730c3d 0x3c430fc68b0332)) (q (w 0x122c1db85db090e 0xcbc1a5468d8942 0xfb434684a3064e 0x114c220843b082a) (w 0x12943448423084e 0x43c24884990ce2 0xedc24782db03a6 0xbaa344c6870606))) (q (q (w 0x2c414f46838d06 0xa4c3178386853f 0x1a3622684248c5f 0x4341c385f705bd) (w 0x196c218410d8656 0x10ce22084328cb7 0x14ac347c2bb05ad 0xb8409a824d04fa)) (q (w 0x10b422f84090842 0xa52348c2db05da 0x1a4e120852b0576 0x45408d86610cbd) (w 0x148c2e385368cbf 0x1a422e3c37706e6 0x197e1db86930cbe 0xae4291859f0a6d)))) (q (q (q (w 0x14ac16b8335055e 0xb8409a824d04fa 0x1134204842108c6 0x4bc216843108be) (w 0x4d616d84e501ee 0x46c29183350a55 0x1394097813505da 0x7cc086413585b6)) (q (w 0x106c22983d0821b 0xa3c058829f019a 0x76406d810d049e 0x6640cf816708e6) (w 0x9a41ae84af0326 0x1a0c16c832d0556 0xdf41038265050a 0x1fc08d853704c6))) (q (q (w 0xabc15c82b3056e 0xcd414a829b0a46 0x132c09a82410a56 0x14c416d85c70cbe) (w 0x14a429984e30a4e 0xedc07b812f09ca 0x12ac19a84b88163 0x25c26841358962)) (q (w 0xb5a19ac335053f 0x98c204c281056e 0x106e19a853d0a8a 0x13cc2bd861f0a7d) (w 0xa1415582d8885b 0xacc15482d488bf 0x10b422f841b0b8f 0x10541f685db026a))))))) (q (q (q (q (q (q (w 0x43c30e84270882 0xc7c0e980f7025e 0xc0c05882db025e 0x2c609783b7063e) (w 0xb5c1ae827b0685 0x1a240588686826b 0x74c29b441b8d02 0x15c225442d8a92)) (q (w 0x33c05780ad00aa 0x15da02ac0db019a 0x14bc0e98543066a 0x106c24e80ad825e) (w 0xcb412083008837 0x4ec1a6824d022a 0xe0209dc03d04fe 0x17ac16c465f86fa))) (q (q (w 0xcb41cf45eb85ae 0xa1c1a681df0cc3 0x197c21685eb04fa 0x176c258813b08ea) (w 0x10ec22a841507da 0x113422083db0816 0x108c212842708a6 0x14f42a2862505c6)) (q (w 0x77e0e9810f0a8e 0xd361cf82f10cb1 0xd342f5c2b90a55 0xdf42d98350869b) (w 0xc0c1a6842d0b67 0x132c15d852a869b 0x114422984610b3e 0xabc193837d0702)))) (q (q (q (w 0x11442f5842c88a3 0xc9c1a6827d05ae 0x3dc0ef85350a46 0xedc1bd83190606) (w 0xe8417981c883bf 0xc9c33342f38422 0x78c1be810f069b 0x25c295857d0afe)) (q (w 0xc0c07b82310396 0xdec0ef82f30632 0x65c3454451876e 0x176c24284c30ccf) (w 0x10ec20a83ed0276 0x114c22083db0816 0x59c1718423084e 0x14242cb810f064e))) (q (q (w 0x115432f413b8b32 0xc9c1718425089a 0x59a212c10f0847 0x10942c9465f8cce) (w 0x10541f685da8ccf 0x174e2e982928d03 0x18d41b6836b0366 0x1d43408441084e)) (q (w 0x4bc08784250982 0xa6c17a81cc8c6b 0x18d2341c09705eb 0x197c31ac4c103e2) (w 0x141232fc667084a 0x7c0254689884a 0x2a405281cd005a 0x18d621286348d23))))) (q (q (q (q (w 0x96411f83410601 0x19cc06246938ad6 0x199c31a85fb02ce 0x22404981c50d26) (w 0x4ec344865f0d22 0x82410780f7025e 0xbcc18c8303041a 0xedc1bd81df08a2)) (q (w 0xdec0ef86830a56 0x110421340c5876e 0xb8c0e2c6810277 0xa6c33b85fd0966) (w 0x13b42a6854f012e 0x106c0628327021e 0x2a400f80a483bf 0x114618c837a841f))) (q (q (w 0x77c29245fb8766 0x3142fd85590626 0x106c062843d0836 0x128c21284a4818b) (w 0xedc181831905e6 0xdec24781d30922 0x106c0628493076e 0x826104816683bf)) (q (w 0xe8220dc2110391 0x10962d0823302e6 0x2fc060804d0cb9 0x5ec1ae404d81b6) (w 0x132060c1930466 0x16402b865d03e6 0xf341e980cf019a 0x7ec118404d81b6)))) (q (q (q (w 0xcdc095405783c6 0x1661d081c90672 0xa62066c2db05d5 0xc04f40cf8572) (w 0x7ec0e341f3800a 0x61c2414339822a 0x101c20243cd8312 0x101613f835087a7)) (q (w 0x128a21ec37d0709 0x10c22fec4690316 0x9fc2344431889a 0x19760db829e8c6b) (w 0x2a4107802d0029 0x55c0af81f88cbf 0xc9c31d822482bf 0x17ec05880ac83f3))) (q (q (w 0x18ee1be834c815b 0x6dc1bd86830669 0x3740f681f88ccf 0x73432f8079095e) (w 0xb3c26580a50402 0x14d41f481890576 0x199c1d483b30a6e 0x1494294852b012e)) (q (w 0x7c41a641f9825e 0x11dc2cd80790966 0x294054837d0316 0xecc167855b0ab2) (w 0xfa409981370752 0x3142a680970cce 0x4bc0fc81d70c92 0x15fc31d857c83f3)))))) (q (q (q (q (q (w 0x8d410881e3015a 0x5f409981370466 0xedc062837b0cce 0x4bc0fc821b01ee) (w 0x17ec058852e83f3 0xd3629283b706f6 0xae414a82f1073d 0xc7c31d842d08ef)) (q (w 0x78c295834d0a6a 0x4dc1db823506f6 0x1774292817d0266 0x4bc29181d5018a) (w 0x2c42a1434d83f2 0x14e41db837b0bf6 0xe3a058c1d703a6 0x7dc258459b86fa))) (q (q (w 0x10b422085a10d02 0x1894171863b084e 0x8d40f180b10a8e 0x4dc07b83b70466) (w 0x14e42a2817d0266 0xd340eb81d3018a 0x31624780b183f2 0xb6c340813b0c39)) (q (w 0x121c0fcc5fb093a 0xd3607c80f10bfa 0x121c0fc863b0945 0xd3411a868b03c6) (w 0x4dc24c8671094a 0x12441db817d0266 0x74c24981df0942 0x2c605880c503ae)))) (q (q (q (w 0x78c056863b0a09 0x106c1bd82350a12 0xedc0be8133026e 0x77c24584e901ee) (w 0x13940eb81d309da 0xe8a056c0b1020e 0xc941a140b183f6 0x4ce192833c818b)) (q (w 0x92209bc325067d 0x41c09641df847e 0x4ae083812a825b 0x44a0fcc3250681) (w 0xc9433c4113820a 0x48607f81208493 0x16b2027c0e9009d 0xdd42e2433d86e6))) (q (q (w 0xd060eb863e867f 0x5aa199c3050665 0xc4431d416b860a 0xd361ba86048687) (w 0xcd2127c321049d 0xf040004335836e 0x61df80008783 0xdc21dfc44706e1)) (q (w 0x114c1df43718892 0xdc62268370877f 0xf3a1eac41f07a9 0x10dc00043cf880e) (w 0xf0620e83c08003 0x52203c56b0029 0x8dc00a425984b2 0x8fe11f8014846f))))) (q (q (q (q (w 0x52129c2530029 0x144c00a425f84be 0x107e2a68014883b 0x52213c5730029) (w 0x157c00a44378ade 0x111e29e80148883 0x52224c5670029 0x158c00a444d892e)) (q (w 0x125e294801488a7 0x5223dc47b0029 0x4c1314015896e 0x2600482628027) (w 0x101a007c00f04c5 0x13bc11b42638a02 0x101e270841c846f 0x109a20ec4ed083d))) (q (q (w 0x141421b441f8a12 0x10de2798440884f 0x1122220c4e9088d 0x122c226444789f6) (w 0x113627b84528893 0x11ea229c4e5092d 0x12ac00a446f88de 0xf7e0eb83de802b)) (q (w 0x5aa199c3730665 0x43c31b416b86e6 0x125e08782e288f7 0x168c08785cf0359) (w 0x188c0d644b78ba2 0x116c22a83c50d1a 0x43c18983270706 0x634193840489d3)))) (q (q (q (w 0x14d4197852e880b 0x7a40f684ae89db 0x24c04484068a03 0x24c04484528a27) (w 0x14f609382fa8a53 0xd941f6813b05bd 0x43c18984e9035a 0x84c119454d864e)) (q (w 0x158e2eb81ac8abf 0x8c40c881970411 0xda42a64209846a 0x16ac1c444e989d2) (w 0x65c0c881668a9b 0x159e08d80cc832f 0x4e22b5c1890451 0xbb22b7c0ff01fa))) (q (q (w 0x4c20e45738236 0x107a2e2c009001e 0x173e2cb8009001e 0x175e16d832f05d1) (w 0x181607e810305bd 0x188e11e832705b9 0xbb2312c37d0c4d 0xb72014c0270052)) (q (w 0x18e41c1463785b6 0x73e04d81ce8c77 0x16622e2c5570b89 0x10da31fc485033e) (w 0x15ec0098009001e 0x89c1ee813e8c93 0xe541af83928cbf 0x159a1cac65b0727)))))))) (q (q (q (q (q (q (q (w 0x16841d0456786ee 0x4f21d7c3af0332 0xb6c08d82e10c82 0x19c62fb82dc8ccf) (w 0x10f233cc241052d 0xff421a45ff8bfe 0x18ae3158222886b 0xb821eec3dd043d)) (q (w 0x4c2e746898c82 0xdd41c745cf8b2e 0x6640c981668d23 0x6662d182dc8327) (w 0x164c009800f084d 0xffc2d481bc8d27 0x197e08d865e8d2b 0xb7234bc17b026d))) (q (q (w 0x47c0df43298652 0x1a6e16082948d33 0xe2c17c83f305f5 0x1a7e0f483828d3b) (w 0xbc6178827703bd 0x16d2350c06b0175 0x11822dac32f06fa 0xdf432a46a3877e)) (q (w 0x189a32ac373065e 0xdf42f746a58b56 0x7cc03e45ef864e 0x17ba0f9c0ab0152) (w 0xbd419a46a7865e 0x1454355c0970d53 0xdec28581d10a1a 0x1002356c0f70a1e)))) (q (q (q (w 0x8040c682250d4a 0xecc290851f06fa 0x143c0f686ad0752 0x3dc26484ad08e2) (w 0x36407380ed01ea 0x1a3430982928d5b 0x184e1c484550826 0x17ec28f8311064e)) (q (w 0x144c052806d0cfe 0x144e28581e909c2 0x83c33fc0970a29 0x142c0e8850d0a26) (w 0xdac31745138d5a 0xd9c1c3462f86ca 0x4ec20b84570526 0x184a357c2dd0852))) (q (q (w 0x101c03d84ad03e2 0x19c2858515012a 0x1ab405580a900da 0xa4a358c51f064e) (w 0xd9c21486b3882e 0x1ad6317838705ba 0x6ae17181ab0a15 0x1ac435bc3030d0d)) (q (w 0x1a1a358c5130a1e 0x144c28783af06aa 0xe7a35cc51d09c2 0x1aee15c829505e2) (w 0x19c03e81f30006 0x19cc34380ab0152 0x8cc11a82110426 0x138428e86b90b9a))))) (q (q (q (q (w 0x143c35883b90d5a 0x24428a41f38a26 0x14522e6c1dd0432 0x57c03d8407012a) (w 0x8d411981f30b9a 0x144c28786b10772 0x1ab405580a900ce 0x173635680a90cfe)) (q (w 0x44408e811f0895 0xdc42ed81c30522 0x1116209844507ee 0x69c2568265009a) (w 0x5c03d8009040e 0x143420384c90a16 0x25c04a8091056e 0xb6c15782a10a2a))) (q (q (w 0x146416b82d906e6 0x137c34385fb06b2 0xdf41dc851b0a22 0x64c0ec819f08e2) (w 0x1b428784e10a3a 0x1ac4289807f00ce 0x2ac2e681f30a42 0x77a0f9c6ad0152)) (q (w 0xa6c15b8359805e 0x76422245cd8532 0x4d403a8193009a 0xaac13484ad0182) (w 0x1474132828505b2 0x138428d851109be 0xb6c0d3837d0716 0x2209ac2070a32)))) (q (q (q (w 0x1322222c1df0cda 0x10240488445026a 0x101c00b804508e2 0x173403f802b0116) (w 0x189a09ac51d063e 0xc9c2d185ab0356 0x111604885c28357 0x14340d584610b3d)) (q (w 0xdf42fd86830a3e 0x143c22284c90d0e 0x14320d5c5150a26 0x1ab40d58335026a) (w 0xedc285868703e6 0x4d628a85130a1e 0x101c2fd80450519 0x99c136808b03be))) (q (q (w 0xa5416b8299006a 0xdcc28c45c385aa 0x170c15781ab026a 0x144c28786ad076e) (w 0x12a09ac51503e6 0xa24142800f0012 0x143c35b81348097 0x1d425641358a26)) (q (w 0x145415c85c28357 0x1ab409a85210762 0x4d60f985130a1e 0x7ce0e6802d014d) (w 0x7a419386710711 0xdf41e184608a27 0x1ec02280aa8787 0x24c0bb812a8b87)))))) (q (q (q (q (q (w 0xdec0e581c905e6 0xdea338c3ab0c8a 0x1094339467f874e 0x9d40ef442583ee) (w 0x1ab614d86838532 0x2aa358c32f0725 0xe8a35bc0a50056 0x1ec20346b98756)) (q (w 0x11405046bd80f2 0x4d428b40a180f6 0x4de13d81368d7f 0xe32360c0330255) (w 0x172c1a4438d86e6 0x12322e5c32f071a 0xc1416f46bf8d7e 0x4040dd46c385b6))) (q (q (w 0x7a427446c581fe 0x1b261db82d48d8f 0xea4365c5ff0ae1 0x1b341d186ca8d9b) (w 0x1b22365c1fd03da 0x37436546c981ee 0xa9405e80b303c2 0xecc14640b3899e)) (q (w 0x2ac16a82d3008a 0x2cc25a807b01da 0x95412d86c90a96 0x180a059c2a3054a) (w 0x1b242b0428d808e 0xa8e15182a5092a 0x111405981d10a4d 0xa640358237092a)))) (q (q (q (w 0x14ec151854b0ac2 0xc6c0ef406b854a 0x884316838e8167 0xf1c2008461089e) (w 0x69c0e881e9077e 0x7fc1be823d0476 0x1572301c5270547 0xf1c310406b80d6)) (q (w 0x8f411d81a703d2 0x14e02980c68c43 0x31e07680e70169 0x8de0098009046d) (w 0x1d40d7462d8502 0x8f411c85728d97 0x18b6142862c8ae7 0xb5a366c23d0c21))) (q (q (w 0xf1421546cf8506 0xa6a369c1b10da3 0x29236ac29904ea 0xf9c0d746d781ee) (w 0x117416e46d9878e 0x1d42e981ae8db7 0xc3c2b945d38476 0x69c1e346dd86ee)) (q (w 0x1a5634a82228dbf 0x15b2370c0eb0149 0x61c11346e38c46 0x174e0f885d2844f) (w 0x18b2372c0d90151 0x7841d1462d8ad2 0x17b407680b70dcf 0xcfa05bc62d05ae))))) (q (q (q (q (w 0xdd4310433f86fa 0xdea2f6c52706fa 0x17b42b886218752 0x1ba618186870a96) (w 0xcfa375c2b90ab9 0x15c41ba837d0d46 0x8f411d82af0dd6 0x144c29346a3834e)) (q (w 0x8f41d480b70ada 0x14ec03585610dd2 0x196e32d82e8816f 0x14ec05b85ed0ae1) (w 0x17b60f48626816f 0x14ec05b86a30a4d 0x1a436b40b78ac2 0x1b9c10a86a10176))) (q (q (w 0x1a61db86eb0d72 0x188c29386df0841 0xe3205dc23d0476 0x8f411c832f0cb6) (w 0x10bc2b9465b86fa 0xc741df85650a22 0x149c2b681a70bf6 0x15c41ba837d0176)) (q (w 0x152c343830300d2 0x14ec11e823b016e 0x2ea034c56100d6 0x168c311406b86fa) (w 0x2ee2f48572816f 0x8e42f3866105d1 0x43c36942e9847a 0x1a424a43bf8d9a)))) (q (q (q (w 0xa5401a829880d3 0x12c1d982d88ae7 0xaac054856d0086 0x15c405a800f0cb6) (w 0xae406382bb056e 0xabc04a800b0ad2 0x15cc1818561054a 0x15c42cf84ce8097)) (q (w 0x15842d782b90576 0xc642b686230842 0xabc181804b0aca 0x1a429d84950ae6) (w 0xc2405d86cc8097 0x30c03e40b58a4e 0x25402180a70152 0x2c05a8511092a))) (q (q (w 0x2d6034853b0006 0xa6a05dc24505fd 0x30e12282ff0066 0x1a402580b50aca) (w 0x2d605b840a8097 0x15c42b082b90ae5 0x1a429d804b06ea 0xb742d283488097)) (q (w 0xdec181806a80d3 0xe7c34b83a280d7 0x69c0e881ae816f 0x12e025855c818f) (w 0x8da122c00f0c59 0x15a41224237801e 0x15a411b42458502 0xa9615982b7046f))))))) (q (q (q (q (q (q (w 0x180a205c5d30969 0x152c2b8856d06ea 0xb4436483a90766 0xedc07b82d6899f) (w 0x69c2e981d10a96 0x133c15584b50a4e 0xc0c18e86e2899f 0x4d420a837b0276)) (q (w 0x1d42e98293015a 0x12d4293823b034e 0x4d626782ab0596 0x15b42a583750545) (w 0xea41d983b70ae2 0x3dc351854a8477 0x4d4293823b05b2 0x4d629d8495099e))) (q (q (w 0x175c2b886eb05d1 0xa8e2f3823906ee 0xb5c152c2a50ab9 0x1d424a84b501da) (w 0xc6c28880ad077e 0x149c0d382a30aca 0x4d618181350a76 0x102a151c1ff0379)) (q (w 0x4d41bd42e98552 0x10841828622826b 0x187429343bf826a 0x159418d85110817) (w 0x4d4210837b077e 0x168c2054135847a 0xc7428886dd085e 0x15b42fd856506f6)))) (q (q (q (w 0x4d629d823d026a 0x4d411dc23b0a4d 0x2d412641358a76 0x8f618b80b5807a) (w 0x914141856d08f2 0xefe13e8239046e 0xa9c29381a705d1 0x4d4025853b077e)) (q (w 0xdea025c2a5015a 0xba61d982a7863a 0x2dc19385b50ae1 0xdec181831b0aca) (w 0xba42b6825b04fa 0x12c2888135054a 0x15c2152c53b0476 0x15941bb806b073e))) (q (q (w 0x8ec1dfc37b0636 0x91413782710ada 0x4d429d82a5046e 0x15c2025c04b0a22) (w 0x1594375837700d6 0x15b429d837b0636 0x1ae09a804b050a 0x8e4035823d0a21)) (q (w 0x11e4142856d04fa 0x1ae09a804b050e 0x4ca05ac2390169 0xefc1bd831b016e) (w 0xc5c05a40b78ada 0x14ec03580b70a22 0xa142b6825104fa 0x4d4025828708f2))))) (q (q (q (q (w 0x6b2025c53b0476 0x12c2b0406b83d2 0x2d60ef82948097 0x25c0e681270b99) (w 0x24c0f940b78096 0xf7c05b85108267 0xb3c2a5856d0152 0xa641bd86870766)) (q (w 0x73408a85270ac2 0x1aa205bc04b012e 0xadc33b80b70166 0x25c2b082990536) (w 0x73205bc55d0096 0xbc33e4135824e 0x5ce0b981f883e7 0x112211bc18f0b91))) (q (q (w 0x1284004800f0026 0x2e60f080b88473 0x7862c980090d25 0xe1205cc0b901a9) (w 0x25c14b40d583e2 0x3f4080806a8477 0x8f61db84f480d7 0xf4c11481e709c5)) (q (w 0x11b402484de848b 0x1ab2138c18d0312 0x189a152c31b0086 0x12a40f6824508b6) (w 0x29413880d901da 0x140c283837d014e 0x13ac27a83b30752 0x13c2122c06d047a)))) (q (q (q (w 0x13c2138c4e7012e 0x174403543bf8122 0x3fc0fe81b907ea 0x1fc1df84c504e2) (w 0x914271823d09d6 0x9160b584f8847b 0xc9c30285f70701 0x27604e841084e3)) (q (w 0x40e08180fd05c1 0x49609280930399 0x88a0c5c18b0add 0x7cc054438181ba) (w 0xe561ca82ea877f 0x91a1efc3270c09 0x1aa123c2fb04ee 0x193a205c4e303ae))) (q (q (w 0x1a72208c3c508b6 0x78c1174479866e 0x15bc0d681fb02fa 0xff41f083c50d8a) (w 0x138c0e980fd0202 0x6c411e8488896b 0x8f627180fd0202 0x11e2262c26f05b1)) (q (w 0x1b4420544798632 0xc0c18e84df0206 0xc5408144cf8cfe 0x14ee22d843c89eb) (w 0x73413a812703bd 0x27404b82990536 0x102c27384df0912 0x116c1fe83c50c1e)))))) (q (q (q (q (q (w 0x133c283837d070a 0x13c427180ff03d2 0x9d61da82a6813b 0xdea153c09d09d6) (w 0x133e04e84eb076a 0x122225ac3770969 0x10ac25a84e7066a 0xc0c18c84f909ea)) (q (w 0x13ac1da84f1099e 0x27615384df013a 0x40a153c1e90711 0x40e04e85030622) (w 0x49c0f482450a0d 0x72c14c81cd073a 0x12d61be8630848b 0x40e1f6813b0205))) (q (q (w 0xeac283837d04e1 0x133e181809d0a06 0x29c03681e90365 0x122426f8097054a) (w 0x13ac0e881d709ce 0x3f4080823d099e 0x133e08184e309e2 0x1b404b82a5014d)) (q (w 0x7440d984df09ce 0x122403581e90816 0x138c27880fd0202 0x52411a406b8206) (w 0x1b428380ab084a 0x3ec08081b30686 0x176c25480eb09fa 0x133c1ef8429082e)))) (q (q (q (w 0x40c181809d0a06 0x1ac27584e301fa 0xccc10585068367 0x8d4118817d046e) (w 0x12a407581b303c6 0x3fc18d84f90bb6 0x138c07e84fd01f6 0xf7c21484170206)) (q (w 0xc0c04e8503099e 0x8d207dc06b09d6 0x78c0be846d01e6 0x74c0d681390316) (w 0x3ec26f86ab09ce 0x3fc1ef842b07c2 0x140c27880fd0202 0xc0c08184e3013a))) (q (q (w 0x122403584eb099e 0xdf4188827080d7 0x140c1bd83ab0a0e 0x91207dc06b013a) (w 0x75c27384df012e 0x138c07f823d03a2 0x1224081809d0a06 0xdec27880fb09d6)) (q (w 0x11c055406b80d6 0x3d414482d6813b 0x3f60f1823481f7 0x125207fc1f304a5) (w 0xc142eb40b7816e 0x40e18884048203 0x199a0c5c00b0d59 0xc242b341b38612))))) (q (q (q (q (w 0x4061b981008417 0x184211ec3730729 0xaf41cf424585b6 0xa422542718676) (w 0x6b40b881db00ca 0x182c0df81390362 0x69c1fe83e1078a 0x5c6035811b06ee)) (q (w 0x5c409c81690359 0x46c0d383e1078a 0x5c62d182e082d3 0xc2408782db0d11) (w 0x5a400c81b083b7 0x6dc02581a7078a 0x6421582e08033 0xc240ed813d02d3))) (q (q (w 0xc8408782db0236 0xc840b441db8416 0x46c184813d0416 0x1b44170416985b6) (w 0xbaa152c1b10417 0x22c20f42bd87c6 0xc03e42e1812a 0x4c237400b8016)) (q (w 0x1f6240800f0012 0x19d2190c4c505a9 0x9c0424215842a 0xa5a042c1bd0376) (w 0x8820ddc02b005e 0x22199c45b07a6 0x152141c2870506 0x1ac026405580d6)))) (q (q (q (w 0x93e035824e809b 0xeea000c06b0001 0x1ac1e0439580d6 0xf0603583e48777) (w 0x482035c06b02a9 0x1afa090c3bb07ae 0xeec1e0415583ae 0xf0604b81348777)) (q (w 0x52a1ebc0970399 0x16ac21e414b8092 0xcbc182823c87bf 0x124054423d85b6) (w 0xf9602180a887c7 0x4c004800f0899 0x26414c44058b0a 0x544010814c8133))) (q (q (w 0x102e31a84a28043 0x28a212c0f705b1 0x17a051c0950376 0x146022819700a2) (w 0x1b2a02fc1290175 0xd413140bb83ce 0x2ac054807b00f2 0x45401c83010942)) (q (w 0x1a0430b8141097e 0x10ac09d80ad07c2 0xc9c08784970b0a 0xc6418d85930a3a) (w 0x5f4299837b0606 0xd6116822b064a 0x4a62a282110b2d 0x2aa0cbc10f0281))))))))) (q (q (q (q (q (q (q (q (w 0x4fa033c0a900ce 0x74c08d860b0c96 0x5f401c81490a3a 0x15ea09fc3770606) (w 0x2a40338263012a 0x162c11581fb027e 0x8b41bd8533006a 0x2240498262827f)) (q (w 0xb40a4812a8377 0x15140dd80a9039a 0x8ac0b0837b027e 0x15ea09fc035045a) (w 0x8ac09f820f012e 0x7c419386ae8293 0x53c18182db0377 0x12fc055806d004a))) (q (q (w 0x67414680470b26 0xc0b0812d0456 0x162c0a48533027e 0xc0c30a4263806a) (w 0xfe4321811b02fa 0xddc0d381d3037a 0x14741bd820f00fe 0x4fc0a4854504c6)) (q (w 0x162c116822b03f6 0x182a01ac533006a 0xdf42d6413f8236 0xddc1b981288293) (w 0x1674158824e8253 0xd411c422b871e 0xd612b825d04c2 0xe82116c67905dd)))) (q (q (q (w 0x98e01a83250756 0xac61ec85e703b5 0x5840e486c10395 0x4e2177c2e5006a) (w 0x46c0e983a18562 0x14cc08782ef0a8a 0xbbe28e830902fa 0xd3c21d85ab0969)) (q (w 0x5f4197830b04fe 0x98412e819b00fa 0xbbc0ce859304ae 0x8e203ec2630b2e) (w 0x66e130825d04ae 0x14ca0cec6870809 0x2b411881e309d2 0x14740798405076e))) (q (q (w 0xc6418d8593034a 0xd40b0815b033a 0x95c12e82610336 0x165a01ac07d0b16) (w 0x2b435f407d874a 0xce019867a8337 0x182c0f486a507e9 0x6761be853303a2)) (q (w 0x16141d9828906b5 0x2a20d2c323064a 0x6940d04261812e 0x58401a815b0346) (w 0x5840ad81a30632 0x98e18d81a5806a 0x1f2177c3250a79 0x1f619281fb03fe))))) (q (q (q (q (w 0xdd42fd819d0b25 0x1a7417d8597022a 0x155c192807d0636 0x1f62c281a5006a) (w 0x6762a2831b05dd 0xd3203ec1a500fa 0x14cc1be81d1034e 0xbec08a83f303fe)) (q (w 0xd42ab832504c6 0x6940ce807d055e 0xc9413182fc80fb 0x6740a282f8833b) (w 0x1f603e81a5064a 0x144a0cec3250cad 0x14cc0d2c30505b6 0x162c1bd83a70b26))) (q (q (w 0x98e01a855700fa 0x1a9a17ec5c10441 0xf7c200434d860a 0x7a40ff81d10442) (w 0x7340478216869f 0xd6e0b281610392 0xe961b9817d0699 0x5f41ad834f0a89)) (q (w 0xd413185970aae 0x1512131c4a10a66 0xd6e0fd81ff0392 0xc2408d810f0741) (w 0xf660fd81c88743 0x15ea1efc3a90b09 0x16141ef844b833a 0x11b60aa853287bf)))) (q (q (q (w 0x1514244c097038d 0x14cc15d83a1042e 0x162c0be816501f6 0x68428e83df00fa) (w 0x68c1ab846d0b0a 0x155c131816102b6 0x686250857b006a 0x68418e83a50b25)) (q (w 0x162c1ef859704c6 0x73c2a241a180fa 0x7ec10081ff09b2 0xd42ab81a1039f) (w 0xa720d0c3df0b2e 0x6842bd409b8136 0xb40a1812a8343 0xde01b81de8287))) (q (q (w 0x7440be81e90451 0xca131c0350aae 0x4b405d84bf01c6 0x10042e881b702c2) (w 0x162c1bb864d09b2 0x69c1ff85a900fa 0x14cc0e881a1022a 0xca14ec0350aae)) (q (w 0x4b414e826301b2 0x68403e8161036e 0x34410b412d8a66 0x2a40e58299073a) (w 0x50c01a8165012e 0x15140d0816100fa 0x5141bd857b025a 0x1852068c4a10342)))))) (q (q (q (q (q (w 0x5f418182450c82 0x68408a807d0b16 0x155c06881550a3a 0xecc2c2407d806a) (w 0x584068815b0346 0x14cc03e837b006a 0x1f61db8584806b 0xdf42f640d186f6)) (q (w 0x52423085ab025b 0x454307414383fe 0xc9417782fb0a8a 0x52408a835a828b) (w 0x5142c5837302d6 0x113c2d7845b07fa 0xea42cb837d0c4e 0x3442ab853303d2))) (q (q (w 0xdec2c283b30b26 0x14740aa84e8828b 0xdec1d98593028a 0x155c2c2853303d2) (w 0x19142a240d181a2 0xd0c0d68597034e 0x12fc078823503c6 0x10ac09d83c50d02)) (q (w 0x164c087832705c6 0xc9418d83190a3a 0xedc0688303006a 0x15ea0a2c5330b0a) (w 0x9042a284a10cfa 0xf4206824d0366 0x91408784810852 0xd7428e827d0512)))) (q (q (q (w 0xc8c1928593063a 0x5860688303006a 0x15ec0ce81490b2d 0x10842d781fb0252) (w 0x4a616d832705ba 0x5940ad866b045d 0x162c0b08129006a 0x16141db8533028a)) (q (w 0x14ca0a2c0d10606 0x56e108854503a6 0x34418d819b0b09 0x56c28e4165828a) (w 0xd7414580f30466 0x66c12e8323064a 0x34412b8145063a 0xe120adc035076a))) (q (q (w 0xc0c29982450bee 0x78c28e81650b16 0xd7414580f3046a 0x95c12e8323064a) (w 0x165c1be83b5006a 0x34418e819b02b6 0x5162508593028a 0x5942c583030251)) (q (w 0x3dc11980d1028a 0x1f425080350b0a 0x1f62258584806b 0x189c1a5821d0679) (w 0x10cc2d5843908ca 0xcbc193842f0bce 0x1b6c0a4412986fa 0x3342bd8115039e))))) (q (q (q (q (w 0x165c1b9832f0252 0x155c181832700fa 0xb6c18e8593006a 0xde4068831b0b16) (w 0x14ca03ec0d10a3a 0x155c236858502c2 0x162c03e812f006a 0xde406885930632)) (q (w 0x1b1c29940d181a2 0x4bc01a855708da 0x6b201ac0d100fa 0x7fc32f407d821e) (w 0x50e1b9814281a3 0x77a0a2c3330c4d 0x6a40d640318062 0x6c03283ba82b7))) (q (q (w 0x1ac08c839482c3 0x5ae0c4822082cb 0x6160f581850441 0xe340cec36505d5) (w 0x4c40d641a1865e 0xff41e282210c16 0x41e441a387a6 0x6409e4001810a)) (q (w 0xe5200cc10f05b6 0x79c0da408580ee 0x5fc03541a9821e 0x7940ad417f8306) (w 0x1664075861e82b7 0x129428484c30a92 0x39c2534183806a 0x7ae10883a2839f)))) (q (q (q (w 0x59a10ec0350b41 0xd43394167806a 0x95e01a868a845f 0x822004c0350011) (w 0xd40074209806a 0x4e01a8012801f 0x64a12ec035075d 0xd430f4193806a)) (q (w 0x8de01a823684c7 0x142141c0350505 0x5f409c4035806a 0x3ac07b84ba80a3) (w 0xa2e00484528273 0x110214ec18906a1 0x111a175c0090026 0xbbe0048013001e))) (q (q (w 0x4c145c00f0515 0x8d40ca821c8647 0x4c20341958462 0x8dc11942318012) (w 0x7b4256421d843a 0x121c03a848e846f 0x178c0e784ba864b 0xcce02480aa839f)) (q (w 0x87219ec32705c5 0xec40ca81f503ee 0x1e403d844c83eb 0x7d607881f483ef) (w 0x87607b80ed0965 0x11aa1a8c277073d 0x8c21abc0ed01ea 0x3c1754231801e))))))) (q (q (q (q (q (q (w 0xcc6198838e85d7 0xeea1adc3b904c5 0x5321bcc07100ee 0x292089c0210226) (w 0xbfa1c6c08f01ce 0xbea123c31b048e 0x19dc17f439d8492 0x3b40524247848e)) (q (w 0x2360468626874b 0x18c21d7c3b306f5 0xf4c22143b98c72 0xaa415580128777) (w 0x91e09382468793 0xa2e15483c90515 0xa9a1a3c3470d3d 0x16ac15343df88b6))) (q (q (w 0xfae1f580ba854f 0xdea206c2ab0471 0xc6c12344298636 0x6561178194848f) (w 0x10be0f8862f0375 0x8bc11a443980ea 0x3ac0ca444b81d6 0x84c0c78232832b)) (q (w 0x48c09b418f832a 0x48e20d81eb0c8a 0x4de08281070299 0x18c20a6c0eb031d) (w 0x744151418f8b62 0x179c0b44195834e 0x43c16d82a483d7 0xa8e0e981a70427)))) (q (q (q (w 0x10ac21083e103d5 0x7ae16d810f05be 0x11ea12ec35504b9 0x106420a83c50276) (w 0x190c219816886ab 0xbfa20ac10f07f2 0x105409f439d873a 0xa8a20dc1ff0833)) (q (w 0x1a1436142a38612 0x23e04780a888d7 0x6b2236c0ed05b1 0xbf40d7410b8216) (w 0x91217ec1a703fe 0xec410a42458612 0x6561ba8194842b 0xd3223dc1d10c01))) (q (q (w 0xc14094434d86e6 0x5261b981488253 0xe8209fc377027d 0x3c41ad43a183a6) (w 0x76e0e981da86b7 0xac201ac0070069 0x74c20a42b183a6 0x6ee03a81ba882b)) (q (w 0x7aa0d0c3730341 0xc1423541eb8612 0xbf60e882fc88d7 0x3420b4c10f02d1) (w 0x75c36340d183aa 0x4fe0e9813e8903 0x5a201ac0f30069 0xc3c2c6416983a6))))) (q (q (q (q (w 0x16f409f4317862e 0x179c3218168892b 0xbb621a82ec82d3 0x10d629180750961) (w 0x2a250c0750979 0x61c0a044a781da 0xa7613e829c8953 0x12fe0c4818d08e1)) (q (w 0x76a262c1a700f9 0x74c35f41db8bd2 0x136623c84fa899f 0x62035c0af00d5) (w 0x12a200cc3e10236 0x52c23744a9807a 0x1c0068105020e 0x79c1c041058022))) (q (q (w 0xe0614282388297 0xa640fd82af0725 0x45c0b2446f838e 0x116c1a3838e822f) (w 0xbf41f383c50b5e 0xdd41be81a7035e 0xa6c16381de82cb 0xc7433f42c78532)) (q (w 0x6bc2fa838685fb 0xb8a1a3c1f100ea 0x15cc0ef42e38626 0x137e2d18636870f) (w 0x5422380750545 0x254203844108a6 0x3c0ef40158116 0xadc36742a384da)))) (q (q (q (w 0x42e0f7810a89c7 0x107a273c23f0529 0xcde1968337071e 0x5160ff837d0289) (w 0x2c411082a70801 0x51420f82b90752 0xe437240b1864e 0xf41ee8140854f)) (q (w 0x129c01943dd830e 0x7340ba812b0266 0x4da099c2e90396 0x12042824137863a) (w 0x2c605884f682eb 0xc24087820b00f9 0xbf426c840705b6 0x82e00680070022))) (q (q (w 0x2c217ec4df0875 0x74400680070022 0x63408240b183d2 0x120427080b102fa) (w 0x7440f4820b0a0a 0x114c32e8441034e 0x340038011083a 0xba420d84068163)) (q (w 0x7441ba8143084e 0x44003800d08a6 0x13ec2fd839c820b 0x122427b8441020a) (w 0x58c0ae8107042e 0x4420e80b10a12 0x482082c00d000e 0x6e01380650036)))))) (q (q (q (q (q (w 0x18240d7813102de 0xff41e28221032a 0x11ec19b846707a6 0xdd40ff81a703a2) (w 0x13bc00680070022 0x92427d81e906fa 0x41c27d82ff05f6 0xd3a032c50902ba)) (q (w 0x46c270813702fa 0x1940a1842708f6 0x114c082809109a2 0x340038011083a) (w 0x1822032c0b10a12 0x1102082c1ff092a 0x340038011053e 0x101c0878104820f))) (q (q (w 0x440a18427063a 0x7440f4800d000e 0xc6c0ba8406820b 0x4408284fb0632) (w 0x194272800d000e 0x340038011083a 0x13cc08380b10a12 0x2c60f4822080cb)) (q (w 0x2032c0650915 0x4160d3807100ee 0x912042c0710109 0x9b40ef412183b6) (w 0x16bc10381488263 0x18dc2228421098e 0xc0c2828327086e 0x1c24580650d0e)))) (q (q (q (w 0x2aa09bc011001a 0x43c01c82a500da 0x46c16d82b10c8e 0x4dc18e8407099e) (w 0x4434380f70606 0x1940d3800d000e 0x4de28484f70916 0xae416b81310529)) (q (w 0xeac27b843701ee 0x340038011026e 0x4de17280650916 0x1c220865d09e5) (w 0x4dc2458011001a 0xae416b413789ca 0x5a41f6415d8762 0x45c028416387ce))) (q (q (w 0x79403b8071046a 0x18240d8810b03c6 0x122c21b8107034e 0xf1434084ab01e2) (w 0x125c215813b07c2 0x13bc0568453021e 0xc9c18883b709fe 0x34003801109ee)) (q (w 0x1a1c18d84fa80a3 0x13dc02884e1026e 0x99c16a405180ca 0xdf4046834a80cb) (w 0x2361938305065e 0x139a083c0910bc9 0x654229416980a2 0x110419f846707fa))))) (q (q (q (q (w 0x8e414d807f012e 0x5a415782b9083e 0x94c12c823f04be 0x96412f840500a2) (w 0xa520b4c05104a6 0x5be028823f0572 0x5d60d381e90d29 0x10120d8c67d0881)) (q (w 0x97c129825902de 0xc9c31b416f80a2 0x11020edc4470606 0x21e04b8087040e) (w 0x21c028823f0535 0xbe40bb81f8810f 0x21c224417785fe 0xa6c04b8448810f))) (q (q (w 0x76a0f2c051047e 0x168c0de819b0636 0x69c233846107fa 0x1fc34384530b3a) (w 0x8fc14a82af0536 0x97c12c81690b8a 0xdd4043805104a6 0x96420281e50882)) (q (w 0x21e028825f04a6 0x21e043816f083d 0x19220b7c3b10245 0x97c1298259010e) (w 0xacc2b9408780a2 0x224049843683b7 0x11401f843683cb 0x7840048086807f)))) (q (q (q (w 0xe242dd856a8417 0x61c06f8228842f 0x10602085f08473 0x8ba0e0c11b0381) (w 0x5f411a41918322 0xbe413d8294845f 0x97e121866884b3 0x3860f680e10451)) (q (w 0xb42114c2b30531 0xd8a13dc2810766 0x89a14fc1ed03a2 0x140410b422781be) (w 0xa96045829a842f 0xa8413782670645 0x23402b834c84df 0xe0c2d8814880af))) (q (q (w 0x8d411981e303f6 0xdf4193805702fa 0x236222852a80af 0xbe628083c3067d) (w 0x14a17fc54d0875 0x2aa029c2550556 0x1ec07680c9003a 0xc8c12f852a803b)) (q (w 0x140400e82ab0552 0x25c295401d83c6 0x62400e81450a46 0xa34257401d815a) (w 0x7f411280d901ba 0x111404b84cb0a46 0x3d405540c98a56 0x6340a98473004a)))))))) (q (q (q (q (q (q (q (w 0x322112c04702fa 0xc9c1c1845b07a6 0xa32064c22506fa 0x142c064850101da) (w 0x763438525003a 0x7600e86210a6d 0x7600e85fb0a69 0x83c16782990a55)) (q (w 0x17ba00ec01d06f6 0x46c0c4852307b2 0x149409480cd022a 0xecc29a83050d0e) (w 0x11aa064c37306f6 0x11c112814f0212 0x33408a80c90a16 0x13b419383050252))) (q (q (w 0xdcc1bd83b30a6a 0x1a1c29286210a6e 0x14ba00ec01d0a5e 0xeec11340c98cbe) (w 0x32418c85350206 0xc0c0c3803d01be 0x14c14540c983fa 0x18a066c00500f6)) (q (w 0xa24112c0ab0046 0x61c23980f5008a 0x9560be82e90a16 0xa2622a868d0c6d) (w 0x14bc14685010712 0x142c239831b01ea 0x14d41938189031a 0x62600e830304aa)))) (q (q (q (w 0x1b403d85010c25 0x23413880cc84ab 0x14dc07083a9095e 0x9fc22185b307a6) (w 0x11cc0cd831f0206 0x6240558045008e 0xc0c1938255068a 0xbfc0814255803a)) (q (w 0x3d407684730a02 0x196212ac32704aa 0x74001839f05e2 0x8042ff42718766) (w 0x140413885370517 0x66c06c80ed059a 0x14d404684cb05d2 0x14042ff42ff84aa))) (q (q (w 0xa0423980cd01be 0xba40cd82d701f6 0xecc04684cb0402 0x11cc2e18500866f) (w 0x119c1e982270442 0xdcc19b82af0722 0x66c285837d0402 0x14bc04684cb05d2)) (q (w 0x17ac13843378bf6 0xbfc19b853704e3 0x6260c482550a6a 0xf54030805508e5) (w 0x43406083fb00b6 0x12bc13582690372 0x334191811b040e 0x149c19a82b70a46))))) (q (q (q (q (w 0xc0c00b80030a62 0x1774107807f003a 0x14941db808d0996 0xb6c174819b0a16) (w 0x14dc1be85fb0a5e 0x9bc157818904e2 0x14ac20480b50542 0x14941db80030bf6)) (q (w 0x862030c1890bba 0x8d4119815f03ba 0xe7c29b85b302fa 0x97c14a80cd05e2) (w 0x83c1818003012e 0xc9c046801d0a56 0xb5c13e80610a6a 0x6242ee8525076e))) (q (q (w 0x5bc34d809e816b 0x15c1468537055a 0x2d4297831f0262 0xc00282d704ce) (w 0x2342ee820f003a 0x14d40c48525076e 0x63c2cf409f80c2 0x148c066c37d016b)) (q (w 0x14ac0ae80970a6e 0x14d404f82af04de 0x83c04684cb00c2 0x1860c485250bba) (w 0x3b406c82170bb9 0xb4c14e8524813f 0x18400e83030d92 0x10fc0568327013e)))) (q (q (q (w 0x4361be863108ae 0x29410380970a45 0xabc15d83910996 0xa4c036852b021a) (w 0x1a3416e836106d6 0x113c22a85af0826 0x74181837d0c62 0x4360568327013e)) (q (w 0x14dc1d485eb05a9 0x184056809f021a 0x1aec295409f864e 0x43600e80030752) (w 0x18dc098c45d0291 0x14ac11d852303fe 0x149409481010482 0xc9c03083030d92))) (q (q (w 0x14dc00e831b0a5e 0x52604f850b021a 0x5f423980f50449 0x172c32a827d04fe) (w 0x14dc1be8149055e 0xc6c023852f021a 0xc0c193809f0a16 0x7b4145409f803a)) (q (w 0xb6425780d90bba 0xacc191828508da 0x66c030852b056e 0xecc04684cb05d2) (w 0x14aa086c09f0a6a 0x11cc06485230476 0x9ec07d852503be 0x184001810d0d92)))))) (q (q (q (q (q (w 0x66c285801d0632 0xecc04684cb05d2 0xe7a064c09f0a6a 0x14dc2f582d106a6) (w 0x27c29a83b30192 0x14da00ec01d00c2 0x173405440618bd6 0xba418c8015013f)) (q (w 0x5405a8534802b 0x132c166801d036e 0x1841bd837d0576 0xadc19182ab055e) (w 0x5629582cb0542 0x148c04b82f5013d 0xb34295837b002a 0xbd40ef40158596))) (q (q (w 0x14a40f984530cde 0xa6c05986aa813f 0x14a404f80a70016 0x14ba04fc2b7003a) (w 0x17fc11e819b026a 0x140406e8535022a 0x14941d986630402 0x132c04f868706f6)) (q (w 0xabc03084af0576 0x14ac00e85230a52 0xc8c159852a813f 0x33429a80b3850a) (w 0xc8404682d90996 0xbe429285dd076e 0x5403082af013e 0xb6419080b2813f)))) (q (q (q (w 0x5607680150766 0xabc066808d0995 0x18404f80150a6a 0x114c0f9852a802b) (w 0x14a41d280a900f2 0x27c07680150a46 0x17ec0994015803a 0x15cc045845280c3)) (q (w 0x14ac00a801d0532 0x760948100802b 0xaf2046c0790749 0x123a04fc3fd0862) (w 0xc1431b4015802a 0x157c22540b3864e 0x27c23140b581d6 0x27e1ba838f08ce))) (q (q (w 0x44a064c3b508a1 0x64410440fb82ae 0x54296410184ae 0x4361c3869a802b) (w 0xf8a089c1ff0d21 0xa434c412981ea 0x40c19382fc8053 0x67c0314133860e)) (q (w 0x3e41f8406381e6 0x1ac419c81a081f3 0x16e0bc805a826b 0x10ec2d185ab0c75) (w 0x52619383110692 0x14a0abc17b03f1 0x14e076800500f6 0xa6a0aec0910b6d))))) (q (q (q (q (w 0x109a0b7c6d506b2 0x1442824179810e 0x11fc06f84d480a3 0x23e073808e82f7) (w 0xad20c4c09703c9 0x8342ea418f8586 0xd60ac80348323 0x6a20acc1d303d5)) (q (w 0x90c12c41a183ae 0x6e604983be8353 0x10620f2c3090425 0xddc20d41eb86ee) (w 0x7e6183828883db 0x62014c3770051 0x2dc08240198612 0x6c611f81b0820b))) (q (q (w 0x83604580950899 0x84e08781630c11 0x1a3a10bc3a90745 0xd02032c2bb00ca) (w 0xb5a10cc2b10236 0x18a2112c2d504ce 0xe1c14a423d83a2 0x95607a8332847f)) (q (w 0x65a11ec1a70479 0xdac3594197862a 0x96604580ce84af 0x99e0d384cf03c9) (w 0x8ea070c18d01c1 0xc2121c243056e 0x844338403184f2 0x5f407e82128423)))) (q (q (q (w 0x69c0f240fd8742 0xb5c15082d883cb 0xb401581c684d7 0x2c42dd869e805b) (w 0x9be1b4869e838f 0xdea138c5f50d3d 0xbec13b81570736 0x49c18d81c90b7e)) (q (w 0x10a41db8540824f 0x49c2a04157824e 0x954036862e8393 0xb7408184750922) (w 0x115422b868d087e 0xc9c2a481e90c4a 0xc6c1bd83a9002a 0x97c17542778622))) (q (q (w 0x14e413b81c884f7 0x49e093854702ae 0x520abc28705b1 0x17641de41c98902) (w 0xd5424b842b078a 0x143400a83270626 0x14c13d42778336 0x22c1db81b10b8e)) (q (w 0x17841d285390d6e 0x1b400a84350902 0x151c028844504ee 0x49c29f84910a1a) (w 0x37425642778a82 0x7ec046837d0c56 0x83c0e581b10a42 0x1aac26480c3019e))))))) (q (q (q (q (q (w 0x66c0288445012e 0xdea061c277024e 0x1aac1f480c3059e 0x120419381270a2a) (w 0x1204246827703d2 0x6c2061c015024e 0x83c054808d03e6 0x33e04b821d0966)) (q (w 0x71608781c5092d 0x153c18980cf002a 0x49c028850f0926 0x30e13b80c3064e) (w 0x11f40be803d032d 0x10ac104823507c2 0x194c1a1833d03c6 0x3dc35585150afe))) (q (q (w 0x502067c3030336 0x3c408086070bfa 0x714215848707c2 0x33c246810f067a) (w 0xdec00a830305e6 0x14419380c3076e 0x30e093819b04ee 0xdbc1b38271035d)) (q (w 0x9bc0d740cf83d2 0x2a404680fe8203 0xf341ab84c10142 0x100411082390296) (w 0x1440f48201096e 0x18842ac8599012e 0x8a40f086ab0d0e 0x90c222809709b6)))) (q (q (q (w 0x128c2be851f0336 0x30c28f8015062a 0x161c028c277024e 0x286240854e811b) (w 0x1adc0448045010d 0x1b82044c0a50156 0x12ec04b81b903ee 0xc4c0e285750272)) (q (w 0x145c2408551064e 0x23413b849b002a 0x4f2028c12700a2 0x10041ed8223054e) (w 0x7a418a8115096e 0x25c0e581fb039a 0x4bc0aa810f0936 0x1542046c5750a82))) (q (q (w 0x236028808d0192 0x145c12383c10935 0x23600a8541011a 0x22028c5fb00a1) (w 0x1872061c2ab0552 0x6d409d83ef04ae 0x43c0f880750d02 0x146028808c81ff)) (q (w 0x236135840d05b1 0x49e14282ab08d9 0x10a209ec1e90029 0x49c2e74141876e) (w 0x16641d9825f0b8e 0x4ec2c4833d01da 0x191a093c57f07da 0x166401c833d0c82))))) (q (q (q (q (w 0x156c06480eb0156 0x1c403b81e9022e 0x1f4085815b00da 0x3fc2618127077a) (w 0x12c18a810f094a 0x74c0d38595036e 0x66420040eb80a2 0x7f40e380b106ca)) (q (w 0x111426e83270622 0x15fc0a0855b03a2 0x129402880eb0a42 0x940b440b18b12) (w 0x954020815300ce 0x129418d804901ea 0x15fc0c684850b12 0x2c40be80eb0a42))) (q (q (w 0x156c0a085888083 0x10607585210082 0x1042cc82e90b11 0x10600a80eb0a42) (w 0x43c1de86d10679 0x168c2d583b88163 0xcb40894127864e 0x113c08a85af05f6)) (q (w 0x5561be843d0bf2 0xf1a0b4c6870ae9 0x7c41c2844f0c5e 0xc6c0b4419980ea) (w 0x11e40aa8040836b 0x7440f481548397 0x17ec1d485590b32 0x14400a81a706f6)))) (q (w 0x8262ba81b50636 0x634036825508f9 0x1040ff814502ca 0xc6c24c837b0752) (w 0x15d40f4805103a2 0x6d42a780150412 0x28b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421969742433694077536582321153529541083140),(4,119860593524869),(5,10470203527),(7,119860593524871),(9,119860593524883),(10,52),(12,1072164276793168472551838883881),(13,252559716987521837670137520149),(14,572019281995808833),(16,1044931881915957381),(20,7261870192367526728186649626689543),(22,104465886683271),(24,15436669071),(25,91819959591047),(26,7121222419309793493125),(27,126457663250599),(31,963854442695893129),(32,17047543934),(37,1491011),(38,571691990604855458332577273115799808278545),(39,7674552683927042113669),(40,1892406),(41,8301958157964865118341),(42,389300641935207681905832873525591345864708),(43,9445602248436826906727),(44,633902378027301561432032952454),(45,927846537203146886),(47,1044962121572753543),(48,1085491217536589974),(49,72845455346594921403482248),(50,9445746393866707402911),(51,87971199082632),(52,4169459615997977444432),(53,119687567058781688916320283),(62,11363464596172608782377),(66,1787965339506745350),(67,80273342496881),(68,6752228991040647995505),(70,77379554427031419408851096),(71,1013410532143865992),(76,122060220588179),(77,999917328065290399),(78,761196308224704645),(79,2576168110282645202702860428959782),(80,963875880957288489),(81,8191322730618124664967),(86,15099961385),(88,34155991579111325318848532),(89,23891681383),(90,77380661164105355031191705),(91,67),(92,4503234731599910820776388678795406),(93,11363487114170745634845),(96,77380144848943669407244448),(97,1013431426018943109),(98,1144045712428351662),(99,11363487116369903132692),(100,16175128769),(102,572019281391706143),(103,3984870554428221333524),(104,2576123542324171682469133957726216),(106,208915396993053),(112,11806425149669892136977),(117,1144041307401265193),(124,68009752068145200797679752),(125,1044931882318635174),(126,633883636688333111744723853353),(127,30789882683421),(128,940927521129788822255936380948),(129,202317723344913),(130,6287839149721705668258650346659846),(131,1013428126947205273),(133,11363446580124630491177),(134,9408875427566655824078),(137,14093884496544365289527),(139,2150098843603716459575852614696964),(144,56628540252201),(145,77380661375804226412142761),(146,100616656593031),(147,27985322088),(148,1013402835159793809),(149,1035923583082487942),(150,1711437684972986421),(152,1607854893543776318),(153,62129319714833),(154,7748766888976957276835357435682910),(155,1335399),(156,106113677860892),(157,3481957),(158,532541),(159,11437445230550093045801),(160,127008694083753),(161,4685981958109330333749),(162,15503900841),(164,62129789599804),(165,96716463925153882997776413),(166,77380661164101506740494489),(170,574473998380264954075145494578),(171,9445746396615486472337),(172,486445388296265769),(173,1387141124581662756),(174,968380033428299912),(175,12685009052),(176,2150098843603384418180325745795078),(177,1391668913397735465),(178,2576145813759972875033059848003604),(179,102266259734690),(180,15571009729),(181,96718234826099057001693225),(183,126458266828937),(184,229255154516004),(185,1144046262788145329),(186,292173496603566979559526236182),(187,9372026980913873797318),(188,131951194325124),(189,1008893187613794337),(191,14610330271413866733609),(193,77380624270589716465106972),(194,11806425149670295011373),(196,100615582834820),(197,126458266828947),(199,120410952949913),(200,869295345141883030),(201,1085473625552068770),(202,11437553318590417379350),(203,10920724722355467001864),(204,36876591416281428572651549),(205,15100870713),(206,108203399286036679835312166),(208,11363487112520672714772),(209,71946858757142748189193566066825379881),(210,62129319714869),(212,127558852731087),(213,756690502862307349),(216,64985740238497216365363254),(217,3800281511002621902856),(220,968374535937269895),(221,508963939074613277),(224,767558491468895913001538101270),(226,486445937917763613),(227,36876222287734175489761328),(228,7583834153),(229,596757225155779470012210143282),(231,88520953937948),(237,123709756727431),(239,126457663250566),(240,1080983771162443888),(242,3800281511003427250196),(245,3800308533151081603113),(246,38387195094808426260635689),(249,968374535467376775),(250,9408852893622244491421),(251,1008892638462648454),(252,25569362023),(261,8855419053362740609158),(262,1008924524299870340),(263,87971199107205),(264,1148524020133855385),(265,3800299525951826862121),(266,140202833617055),(267,140202833854654),(268,4169428067157797150761),(270,1013398437112578076),(274,1153045214564819104),(275,96716463925153882192470033),(276,123709756727446),(277,519972560624373214338937947006833887903775),(278,7261652348470038079608838326902822),(279,1153027620096704561),(280,981897982156013608),(283,756690503667785768),(285,999917328065290393),(286,19647332235249081842401300),(287,126458737123534),(290,195719982391337),(292,1144046262788087982),(295,314470321470415540720478142508),(297,923326993851793540),(298,1013402835159777425),(300,1148541614467260563),(302,9408924973208125710498),(303,127008694264015),(304,968374535937269896),(305,77380144655275139454468253),(307,6198569909768155373588),(314,16174817449),(321,1013429776952729733),(325,4685765761687112384543),(326,761196308493181061),(335,4685765758938131988509),(337,1035947775090065607),(338,118210788794515),(355,1035946122466738310),(356,140202162249881),(368,9371914347487110922366),(369,1603343596998959140),(372,16175079593),(373,981897982156128310),(374,93998336375069806460190758),(375,1035947774888738918),(395,131956831232041),(400,1153045214430617760),(402,10470227989),(404,195720049868877),(408,115457101795695841719599151),(410,1035946124077498521),(414,195720653897764),(415,1720444882952658999),(416,10920981434131632431142),(419,4501491973534769365021),(423,571992890495377456),(424,1153061707239252167),(427,1013398437112283152),(429,8892344059559316570269),(440,15532708014095745040434),(444,262463237744585288282276012038),(448,8892344073304957108376),(454,1013410532143866004),(457,1720444884026638398),(458,1787965337157812228),(471,16175136993),(477,3023169),(478,11363446580124630458388),(482,3547445),(484,1013431426018943123),(485,3416349),(486,1080943079768596521),(487,3547421),(489,3547457),(491,118209782268057),(494,2109531549725444889065969911332881),(495,237501759889461),(496,3547433),(498,761196308224721031),(500,122060220588185),(501,3984789484686924988445),(505,127006949040254),(507,3449143),(510,3547447),(513,3137847),(514,123159933731020),(515,756685010740740136),(516,9445818456958974943392),(517,131951597060177),(520,20737564732),(522,1400676112652476457),(523,3514709),(526,864771401797632064),(529,69826572517412),(530,9445746396615688069273),(534,1144014369366417449),(535,4169450606596276330516),(537,3481959),(539,117657543164036),(540,508966138500522013),(542,25502408764),(546,123709487833241),(547,1035908187637710950),(548,83572682702980),(550,123155101302916),(556,1927573629621936148),(559,9445818456958303469725),(567,115460348697398782632910958),(571,9445881511752878530775),(572,17114734823),(573,571992890495377446),(576,62126769479721),(587,1603340847951552553),(592,1035913683047718933),(596,89464347867014655371411473),(602,25502408817),(607,756683909819277361),(610,11363464596172743024681),(615,92362802389045),(625,9445746393866841620625),(628,508939747000229929),(649,508963939074711605),(669,28992069692),(678,27985281084),(689,160950341060667709701239373856),(693,96718234826097957221507104),(697,14899929223),(717,1720444884563640382),(719,1720444882952577055),(723,140202162643142),(724,3383607),(725,3416445),(727,3383679),(732,13208400242012188368966),(739,9445746396066401747101),(744,3416373),(751,117658549952576),(755,3383655),(761,104465886863513),(762,3121461),(763,3121509),(764,38385793119740826197835814),(765,16175128801),(767,4685765762786892644384),(773,93696104730989123407880230),(774,93696104744503220824875046),(775,11437553318590417379366),(778,89464347826480609927438374),(780,314473645684265486637397876774),(781,195719646748708),(787,208915397484604),(789,36876222287734175758221344),(791,59380272168980),(793,14429184023),(795,195720318353511),(798,14899929111),(799,9371815281487770419216),(801,3481897),(803,10920724722354997215240),(808,864776894657568821),(809,117659018895397),(818,196271013724220),(822,123709756727494),(827,13356163207),(830,118210789040281),(831,17114734824),(833,1035946125151092870),(835,15571099841),(838,3449189),(839,9445746393866908729503),(846,140203706351847),(858,1711427239008501780),(859,87971199090823),(862,6198813158030546354216),(863,11274756136),(868,1013431976714576025),(874,14430101654),(876,2474746155116483258299711521964052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2569932,get4 s2569932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2569932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1fc1c984030329 0x7fc14a829b055e 0x3640f48562831b 0x5f408480250156) (w 0x5e40238021029e 0xa5414c83f30116 0x10423c869d0732 0xdec02881d1034e)) (q (w 0x3ea010c31b00be 0x96124817305ee 0x7440d3831b02a9 0x3ee00a81e900a2) (w 0x102c24380ef05ad 0xc9c0a483eb04fa 0xcb424d83a90572 0x11e425181e90d3a))) (q (q (w 0x74407d80410042 0xc6c0288015034e 0x50424d4021828a 0x5da07dc0210926) (w 0x18cc2cf4025804a 0x81c1fa84610386 0x454093814986ea 0x10401282fb0622)) (q (w 0x17ec1d484cd0ab2 0x841bd8551088a 0xc6c00a81a70352 0x860a280fb00a2) (w 0x7dc146820d0149 0xc4421c84bb0272 0x5040648587064e 0x3ec00a805f0042)))) (q (q (q (w 0x108a010c31b028a 0xeac08780eb062a 0xdec00a85170b0e 0x9606480210d0e) (w 0x56c01c81170c8d 0xf841e280ab0216 0x4e4036807100ee 0x125c0e280b10856)) (q (w 0x540d384cf021e 0x160c28b8587064e 0x32402881b70096 0x78c117819680bf) (w 0xf14055807d0072 0x2c4215806d07c2 0x45a03ec10f067a 0x42c0ad808100ee))) (q (q (w 0xf1430581bd077a 0x69c0db804b07fa 0x2540bc4081821e 0x93412082a50536) (w 0x81c01e8081081e 0xa1c020848306ea 0x1b2421282b904fa 0x171c0f082ab00a6)) (q (w 0x1f42c884c109b6 0x32422283b701fe 0x14400a81a701ee 0xf24203405384be) (w 0x12b436485730186 0xc9c0668347055e 0xdf402984c90a3e 0x69c12f84770082))))) (q (q (q (q (w 0xedc222819b002a 0x144012830300be 0x5fa012c0c90042 0x191c30a803b010a) (w 0xf14085815b022e 0x1c403b842b07c2 0x12c19380b105c6 0xc5408781a7036e)) (q (w 0x10241c0808c8077 0x3c42e3803b0946 0xedc00a80ff090e 0x127c246849b015a) (w 0x960108051004a 0x54029c4cf0075 0x14401085830a2e 0x1f202fc0c90b0e))) (q (q (w 0x69c1bd83030336 0x3dc02883b7002a 0xec24640718a2a 0x14400a8071093e) (w 0x8402f819b004a 0xec2fd857c8077 0x126a012c05f004a 0x724251403b8bf6)) (q (w 0x8424684930076 0x17ec2ac403b804a 0x1334222854e80bf 0x1040ff82070aa2) (w 0xae42a7407180a2 0xeec0814077842e 0x120426d407d81c2 0x541d182bf0992)))) (q (q (q (w 0xea423c807703fa 0x161a03bc1fb00a2 0x154428b84790392 0xec03880770103) (w 0x202038c021004a 0x68a03bc021004a 0x20629d81a703aa 0x8428b8071002a)) (q (w 0x942a8805106ea 0x154409e80770082 0xf3410f4077804a 0x202042c0d901ea) (w 0xc02040c1e906ea 0x186a046c33b04da 0x8a42be40b186c2 0xb5c112808d03c2))) (q (q (w 0x23415c857c811b 0x18340de811500fe 0x4ec20080850162 0xf9c1f685d10b52) (w 0x69c0cd810f098a 0x10423c83a903d2 0x14403880210102 0x72a042c03b00ee)) (q (w 0x7a4042851f0632 0x1dc0cd8051034e 0x52042c0150042 0xcc400d408d825a) (w 0x16bc0ca860f035a 0x116c22783fd078a 0x7a40b28081011a 0xdd41be8015034e)))))) (q (q (q (q (q (w 0x1440db804b05ca 0x1c403b80850336 0x30c0d5401b8042 0x28c27182d5080e) (w 0x145403682b904b2 0x12fc06c83c5035e 0x189c0e3862b08b6 0xc9c0f481a70336)) (q (w 0x6040138160811b 0x18340de81ad035e 0xff41e28221030a 0x69c0db804b07a6) (w 0xd7c1bf83df03d2 0x66c28d8327011a 0x13a402883a9002a 0x6c020801503d2))) (q (q (w 0x840cd8071010a 0x143a00dc03b00ee 0x6c028855500a6 0x6c02f8021004a) (w 0x6e00a802500ee 0x143a010c1ff0101 0x3c1054025846e 0x3bc0ab40278026)) (q (w 0xa541a8823e8077 0x12e0e881748083 0xab2020c2b90081 0x94416882d701da) (w 0x3dc02b405184b6 0x7a42ff4053876e 0xc9c2a6405f83fe 0x6c18f837a80e3)))) (q (q (q (w 0xee155803a80ef 0x20627185c70462 0xed400d80410a2d 0x3dc24640858a2a) (w 0x93c1cb408d8a2e 0xa3c1f381d90b5e 0x1b640d7832b0326 0x1d40f8834706ba)) (q (w 0xaac06084ad018a 0x99414282d904d2 0xacc10381a70462 0x8fc1be850d055e) (w 0x14542048015066a 0x138435f8511091a 0x2142908373076a 0x23400d851905b6))) (q (q (w 0x111428a40858a2e 0x123428b80850992 0x21628b83b700ee 0x52040c0ef0101) (w 0xb04086404b8096 0x12407c408d84b6 0x16e069805a8093 0x4aa005c00b0d6d)) (q (w 0x2a40e68033028e 0x15f4029857e8067 0x6c2bb831d0246 0x3fc25c40a3876e) (w 0x15fc02b857d04c6 0x28c28a82110336 0x5a41db80150aee 0x86c27985df0036))))) (q (q (q (q (w 0x10440d740a38aea 0x672058c1e906d2 0x17dc35a40c186be 0x16ac08040c38c6e) (w 0x4c405940c58ba2 0x3261be822a8167 0x20e08c8083037d 0x94412d82ad0641)) (q (w 0x1ec03c8252819b 0xecc050857c81a7 0x3ae08d847a81c3 0xba4078c1bb0af9) (w 0x15dc16d81e50a2a 0xc0c051853f0036 0xb6c07840f982d2 0x12e407c84cf05d2))) (q (q (w 0xc0c036807b002a 0x28c0b4853f0156 0x6c2bb854f0bbe 0x954099847c81f3) (w 0x1ec0dd84b881f7 0xc2c00a82db01f6 0x15dc0cd82e90afa 0x6ea080c0f90036)) (q (w 0x12e4085c30b05b6 0xba42be807b002a 0x12e2086c01b0aee 0x954076847d00fa) (w 0xba42be810d0156 0x5203ec10101f2 0x2ac07684b901fe 0x40603e85150202)))) (q (q (q (w 0x6841f6813b0489 0x1b403d80150972 0x3e403e85150202 0x15fa03dc01b0aee) (w 0xf740fd820100b2 0x3840f4857d01be 0x153c05084d30ca6 0x13cc051838d002a)) (q (w 0x11f40cd801f0006 0x14541878005007e 0x6c2bb807b008e 0x5432981b28007) (w 0x6c2bb80030a7e 0x11c0cd85150072 0x7a4109400380f6 0x284030857c800b))) (q (q (w 0x1454002853f0312 0x86c001801b0aee 0x40c094847c800b 0x3ec03680c50876) (w 0x15dc0c481e9064e 0xba42be80030036 0x33c05886d8803f 0x7a419380fb00da)) (q (w 0xddc174857d05b6 0x14fc0d3801b0aee 0x1600a8005003e 0x3ec08580790971) (w 0xc00a8125086e 0xba42be801b0aee 0x14fc0e880148007 0xe002819b0006))))))) (q (q (q (q (q (q (w 0x1628a819b01f9 0x1417480530af9 0x177c00d8577002a 0x153c051853f076e) (w 0x3c425c40058006 0xb6c27981f505d2 0x5a4181801b0aee 0x80c1028378803f)) (q (w 0x7ac04181e50656 0x14540cd8159082a 0x69c10a84d3003e 0xddc002857f002a) (w 0xc2a780a30a7e 0x6c2bb855d0af2 0x27c21980c08007 0xc2ba400587f2))) (q (q (w 0x46c002813e8007 0x7e1d48520800b 0x22405481f30d79 0x540a1850d012e) (w 0x19b40ed81de807f 0x7a02cc01b04b6 0x11c40768081007e 0x6c28c8133091a)) (q (w 0x7e28b80850a1e 0xecc204845f0461 0x145c02c801f0a3e 0x145428b848d01da) (w 0xfe03a8014803f 0xd9c05d85f501a9 0x116420b829306de 0x12b435f8025002a)))) (q (q (q (w 0xfc042850f003e 0xbba00fc01f095a 0x54c00f40258036 0x18609b84fa807f) (w 0x1ee107804302f1 0x7a03ec3ab0b11 0x15c26140438086 0x5bc0334057897a)) (q (w 0x83c04340818116 0x6c04b81b90316 0x21620a813e8107 0x12c425e808783f6) (w 0x7c10880b50466 0x18400a8275033e 0x2261d580f30036 0x22403b814d0981))) (q (q (w 0x22600d80610756 0x8cc0c18087003d 0x166431f83b504ea 0x6c00a80890b1e) (w 0x16a02ec0f300ba 0x11401a806304e6 0x111a01ac0f3041e 0x5b401a81b104ce)) (q (w 0x774005808102ce 0x8cc05e807502be 0x67c02e801f046a 0x541a283b504ea) (w 0x3cc001801b00c2 0x16e1db807c806b 0xa340bc82e107c9 0x3dc08580810986))))) (q (q (q (q (w 0x542c785890b32 0xc02d80770036 0x12ec085858680bb 0x174020814d0b02) (w 0x6c030801500ee 0x12ea02ec00300b6 0x2d4267806381fe 0x184020825d0a82)) (q (w 0xcd400f837b002a 0x16c00d805d04ea 0xf40d9405b8006 0x10b42428549021e) (w 0x7c19a805b0b1e 0x6c02e8275006a 0x109201ac003002a 0x9401ec2ab050a))) (q (q (w 0x160425e80590812 0x133c07f81390242 0x7c1da80150036 0x12c2012c00304ea) (w 0x102407f82eb007a 0x150407b819b00b2 0xcd400f8015004a 0xc1da801b04ea)) (q (w 0x15040908580804b 0x4bc03b83b7066a 0x94001801b002a 0x5740c5807a807b) (w 0x16e00d80e50122 0x17600d808b0315 0x136a03ac09507c9 0x6c26b84d500a6)))) (q (q (q (w 0x126141804880ef 0x47c1ca806b017d 0x70c14883cb023a 0x1541fb837107a2) (w 0x124241804d01b6 0x30c15782650656 0x8c0f8823f004e 0x1fc26080cd00da)) (q (w 0x5c107828d013a 0xb6c183807502f2 0x164407b83b700b2 0x6c05b85870b1a) (w 0x540d3805d06fa 0x16c03b820706ea 0x94001803d003e 0x12842174017806a))) (q (q (w 0x1d40bc828d00ae 0x5407b83b700a6 0x9401a838b0036 0xf400f800300ba) (w 0x1602011c311064e 0x81c00b80230166 0x16c01a801b00ee 0xc012803d003e)) (q (w 0x42c09c8082802f 0x5401185810a82 0x8e00b80030036 0x161c07b80330d0d) (w 0x8c2a380970322 0x6c01e801f002e 0x131200bc0250006 0x74c00c402383a6)))))) (q (q (q (q (q (w 0x160e980048033 0x7a012c31d003d 0x54400f4027808e 0xce1b980c8803f) (w 0x113401ac025075d 0x58c011403d82f2 0x7a400181b10047 0x111c20e803d002a)) (q (w 0x112400d801700c2 0x127400b8552807b 0x7a406340478036 0x3c004803c8093) (w 0x24c01e40098026 0xf2007c0670152 0xf2007c00f005a 0x2a405281f300f2))) (q (q (w 0x12a009c20f012e 0x13c1bb81fd02f6 0x9e403f820d0a82 0x169c36a83e904da) (w 0x154400d8581058a 0xb616484d5002e 0x7f405580d90095 0x1504069802706ee)) (q (w 0x1fc04b8095041a 0x154400d858109ee 0x7f411e404b802e 0x1341eb8540809b) (w 0x1b400a80d903d2 0xdc02180a70152 0x1544025829b03be 0x101416484d5002e)))) (q (q (q (w 0xde00d808d005a 0x25c14d867703bd 0x190c1a0404b8036 0x160408d813f07f2) (w 0x15040fe80150036 0x154401680370096 0xb616484d5002e 0x7f41bd80850049)) (q (w 0x5c2a8801b0b02 0x25c36a804a806f 0xe9c01b85410097 0x13540168587002a) (w 0xb62ba849b0592 0x5c2a881d700c5 0x19fa01bc015005a 0x42c2c3804d804a))) (q (q (w 0x12ec01b801b0b02 0xb624d8015005a 0x11bc15781150459 0xcbc2f385af026a) (w 0xa5c01880d6806f 0x154400b849a809f 0x804113847e80a7 0x12ec0e780e900ab)) (q (w 0x29c054806d0342 0x15e029802d0b12 0x16e00d83070b01 0x74193824b00d1) (w 0x6c2c0832f05b6 0x76029802d0b12 0x5433e818d0a81 0xb42c482410aea))))) (q (q (q (q (w 0x17cc26a406180a6 0x7ec100854100c7 0x10cc232859b0226 0x16041b980610b72) (w 0x16241be80530036 0xbb43074061805a 0xd3c0be801f022a 0x542ba804b0a82)) (q (w 0x6c2c0837300a6 0x161c012802d0b12 0x186200ec05b003a 0x12c14a8541055e) (w 0x7412082e70aea 0x160416d8061002a 0x16241be80530036 0x15a00ec05b005a))) (q (q (w 0x10ac04b83d3078a 0x6c2c082450aea 0x5202bc015003a 0x7402b854103da) (w 0x162400d858100a6 0xfa42ba401d805a 0xdcc2d78391055e 0x1604016858906fa)) (q (w 0x14c0e885410036 0x15c227843c80af 0x7a400e802d0b12 0x804031405780a6) (w 0xb42c4805703f6 0x7402981d10a82 0xa6a00ec49b002a 0xae00e802f0056)))) (q (q (q (w 0x6c04b86830cf9 0x5ec04882c6805f 0x61c017854101a2 0x114013847f061e) (w 0x6c02e8581007a 0xe4029802d0b12 0x15d424d802b003a 0x2a402181f6803b)) (q (w 0x44416f402b814a 0x7bc19586650656 0xbe1408050805b 0xf201cc4090011) (w 0x22013c043004e 0x23401780ed044a 0xf2004c2b9075a 0x1e0088007001a))) (q (q (w 0x3a006c63d0381 0x7a4328400f841e 0xbe122858e8023 0x152021c0970025) (w 0xdc0e780e907fe 0x8642a080970086 0xc340eb80bd06e6 0x38c048802a808b)) (q (w 0x4240b881488057 0x9c00f803f022a 0x160416d805d060e 0xd3c0be81a70036) (w 0x1354012867f0b12 0x7e02585410056 0xae1da802506f5 0xd6a01fc0310135)))))))) (q (q (q (q (q (w 0xfc06b4007800e 0x25c11480e70172 0xc611d80310132 0x69c03780730001) (w 0x47c1fe83c50092 0x10f42fc80dd08b6 0x69c0f381ff053e 0xca000c37703a2)) (q (w 0x12d2019c201015e 0x154c01fc32703f2 0xfc25240518ab6 0xfe251801b093a) (w 0x74020c3a90081 0x2aa01fc03f0036 0x40c0cc806d06ae 0xdb41b0836b0c5e))) (q (q (w 0x1c419385130876 0x7a4188858f06fa 0x412028c051034a 0xcfc02f80290196) (w 0x7440ff81950092 0x2fa014c373034e 0x136c03684c10066 0x23c05380d901da)) (q (w 0xa42a3809704c2 0x179c2d7868d0652 0x11541fe83c5079e 0xe14016845b089e) (w 0xdf40f4830705b6 0x1442c685990ab2 0x9c05b80170036 0x6c00e804100ba)))) (q (q (q (w 0x7ec0074027807e 0xffc2b5816b01b2 0x15040f38097006e 0xdcc02282190976) (w 0x16042a8858903ae 0x6c18b805d002e 0xaec073804e801f 0x7ec10384cd0122)) (q (w 0x10a002c553000a 0xe140f88011043a 0x25c01b844f06fa 0xcbc1b980050a72) (w 0x1600b801b0aa6 0x41c34780650545 0x5c002855a8023 0x42002c01b062e))) (q (q (w 0x4c018401181ce 0x25c00d82bb01ce 0x3c24080048053 0x1632002c03f004e) (w 0x5c2ac801b01d6 0x3e01f8599004e 0x36406e80130981 0xa426d81e90516)) (q (w 0x161c0078547012e 0x142cc855903ae 0x16013803f002e 0x10424080170aa1) (w 0x1402085870036 0x16013803f0036 0x9401583af0aa1 0x1c243400f800a))))) (q (q (q (q (w 0x2b409080ff0922 0x3c00280470936 0xebc24d40078926 0x684243400f804a) (w 0x3bc01c4025864a 0x1641d980250076 0xf1425484690936 0x43c122842b07c2)) (q (w 0x3c0eb849d061e 0x1e00380050036 0x63c00d83b30021 0x42a0400f803a) (w 0x154400f804b0976 0x6c01a85890b02 0x2a2000c0b7002e 0x25c0b780ff043a))) (q (q (w 0x154405681210a72 0x4600b801b0aa6 0x52c06c80130979 0x135c04b82010516) (w 0x116c1e9801b0a86 0x1a3412281e9087a 0x7a421e84550042 0x4007801103ae)) (q (w 0x2c107803c801f 0x152407a80970026 0x179c2548019090a 0x10ac210810f07c2) (w 0x16542c4830f005e 0x440eb800f0b1e 0x602e801b0002 0x2b420a83770019)))) (q (q (w 0x154c2a885390572 0x2407f84bc8017 0x12c00581d70b02 0x36026801b002e) (w 0x150407f80090961 0x75c00681e90046 0x4026804b0016 0x1400380170036)) (w 0x400184988003 0x2a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h36 h42 h44 h46 h50 h62 h64 h92 h122 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u43 := (R u44 (R u42 (R u36 Z2225 36) 42) 44)
  have u48 := (R u44 (R u42 (R u36 Z2234 36) 42) 44)
  have u12 := (R u44 (R u42 (R u36 Z2238 36) 42) 44)
  have u114 := (R u50 Z2541 50)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569932 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1563,Z3615,(R (R u1 Z18 1) u5 5)⟩,⟨Z524,Z2045,Z3913,Z524⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2646 u113 113) u123 123),Z4008,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1191,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),(R Z4134 u48 48),Z1191⟩⟩,⟨⟨(R u65 Z64 65),(R Z1628 u64 64),Z3775,(R u65 Z64 65)⟩,⟨(R Z612 u92 92),(R u101 Z2304 101),(R Z3935 u12 12),(R Z612 u92 92)⟩,⟨Z959,(R u37 (R u21 Z2716 21) 37),Z4033,Z959⟩,⟨Z1229,(R (R Z3259 u123 123) u125 125),Z1229,Z1229⟩⟩,⟨⟨Z173,Z1765,Z3830,Z173⟩,⟨(R Z697 u46 46),Z2420,Z3957,(R Z697 u46 46)⟩,⟨Z1015,Z2856,(R Z4056 u48 48),Z1015⟩,⟨Z1366,Z3325,Z1366,Z1366⟩⟩,⟨⟨Z401,(R u101 Z1901 101),Z3882,Z401⟩,⟨Z791,(R (R u50 (R Z2565 u34 34) 50) u58 58),Z3982,Z791⟩,⟨(R u85 Z1068 85),(R u57 Z2920 57),(R Z4085 u48 48),(R u85 Z1068 85)⟩,⟨(R u85 Z1487 85),Z3515,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1580,Z3652,(R u65 Z23 65)⟩,⟨Z541,Z2057,(R Z3920 u12 12),Z541⟩,⟨Z883,(R u50 Z2651 50),Z4016,Z883⟩,⟨Z1200,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R Z4140 u48 48),Z1200⟩⟩,⟨⟨(R u1 Z103 1),(R Z1632 u64 64),Z3782,(R u1 Z103 1)⟩,⟨(R (R Z616 u92 92) u108 108),Z2359,Z3941,(R (R Z616 u92 92) u108 108)⟩,⟨Z972,(R u62 (R u50 Z2770 50) 62),(R Z4037 u90 90),Z972⟩,⟨(R u57 Z1242 57),(R u124 Z3296 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z184,(R Z1814 u100 100),Z3837,Z184⟩,⟨Z723,Z2427,Z3963,Z723⟩,⟨Z1034,(R Z2880 u64 64),Z4064,Z1034⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3427,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1939 101),(R Z3895 u12 12),(R u65 Z437 65)⟩,⟨Z814,Z2615,Z3986,Z814⟩,⟨(R u21 Z1078 21),(R u57 Z2925 57),Z4092,(R u21 Z1078 21)⟩,⟨(R u62 Z1513 62),Z3564,(R u62 Z1513 62),(R u62 Z1513 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1586,Z3668,(R u65 Z31 65)⟩,⟨Z545,(R u57 (R u42 Z2074 42) 57),(R Z3924 u12 12),Z545⟩,⟨(R u50 Z901 50),(R u50 (R u36 Z2659 36) 50),Z4020,(R u50 Z901 50)⟩,⟨Z1216,(R Z3234 u64 64),Z4154,Z1216⟩⟩,⟨⟨(R u65 Z127 65),(R Z1655 u92 92),Z3787,(R u65 Z127 65)⟩,⟨Z622,Z2398,Z3945,Z622⟩,⟨Z990,Z2815,(R Z4044 u90 90),Z990⟩,⟨(R Z1312 u58 58),Z3300,(R Z1312 u58 58),(R Z1312 u58 58)⟩⟩,⟨⟨Z285,(R u101 Z1889 101),Z3874,Z285⟩,⟨Z760,(R Z2482 u108 108),Z3968,Z760⟩,⟨(R Z1040 u92 92),(R Z2885 u64 64),(R Z4070 u48 48),(R Z1040 u92 92)⟩,⟨Z1395,Z3462,Z1395,Z1395⟩⟩,⟨⟨(R u42 Z469 42),(R u101 Z1987 101),Z3900,(R u42 Z469 42)⟩,⟨Z819,Z2626,(R Z3997 u43 43),Z819⟩,⟨(R u21 Z1131 21),(R (R u57 Z2929 57) u58 58),Z4101,(R u21 Z1131 21)⟩,⟨(R u62 Z1519 62),Z3570,(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1605,Z3715,(R u1 Z37 1)⟩,⟨Z554,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z3930 u12 12) u43 43),Z554⟩,⟨Z944,(R u124 Z2678 124),Z4027,Z944⟩,⟨Z1223,Z3245,Z4164,Z1223⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1672 1) 37),Z3826,Z141⟩,⟨(R Z669 u69 69),Z2414,(R Z3951 u43 43),(R Z669 u69 69)⟩,⟨Z1011,Z2841,Z4050,Z1011⟩,⟨Z1362,Z3310,Z1362,Z1362⟩⟩,⟨⟨Z309,(R u101 Z1894 101),Z3878,Z309⟩,⟨Z777,(R Z2487 u108 108),Z3976,Z777⟩,⟨(R u85 Z1062 85),Z2904,Z4075,(R u85 Z1062 85)⟩,⟨Z1447,Z3508,Z1447,Z1447⟩⟩,⟨⟨Z486,(R u101 Z1997 101),Z3904,Z486⟩,⟨Z823,(R (R Z2641 u113 113) u123 123),Z4003,Z823⟩,⟨(R u85 Z1169 85),(R u124 (R u122 Z3089 122) 124),(R Z4127 u43 43),(R u85 Z1169 85)⟩,⟨(R (R Z1551 u90 90) u126 126),Z3577,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1565,Z3616,(R u65 Z19 65)⟩,⟨Z529,Z2046,Z3914,Z529⟩,⟨(R u21 (R u1 Z849 1) 21),Z2647,Z4009,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1195,(R (R u62 (R Z3180 u58 58) 62) u64 64),(R Z4135 u48 48),Z1195⟩⟩,⟨⟨(R u65 Z66 65),(R Z1629 u64 64),Z3776,(R u65 Z66 65)⟩,⟨(R Z613 u108 108),(R u101 Z2311 101),(R Z3936 u12 12),(R Z613 u108 108)⟩,⟨Z967,(R u101 (R u85 Z2736 85) 101),(R Z4034 u90 90),Z967⟩,⟨Z1230,(R (R Z3260 u123 123) u125 125),Z1230,Z1230⟩⟩,⟨⟨Z175,Z1808,Z3832,Z175⟩,⟨Z698,Z2421,Z3960,Z698⟩,⟨Z1021,Z2858,Z4058,Z1021⟩,⟨Z1367,Z3331,Z1367,Z1367⟩⟩,⟨⟨Z405,(R u101 (R Z1904 u69 69) 101),Z3883,Z405⟩,⟨Z804,(R (R u50 (R Z2567 u34 34) 50) u58 58),(R Z3983 u90 90),Z804⟩,⟨(R u85 Z1069 85),(R u57 Z2922 57),(R Z4086 u48 48),(R u85 Z1069 85)⟩,⟨Z1500,Z3521,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1583,Z3653,(R u65 Z25 65)⟩,⟨Z542,(R Z2059 u100 100),(R Z3921 u12 12),Z542⟩,⟨Z894,(R u36 Z2653 36),(R Z4017 u90 90),Z894⟩,⟨Z1201,Z3211,Z4149,Z1201⟩⟩,⟨⟨(R u65 Z116 65),Z1640,Z3783,(R u65 Z116 65)⟩,⟨(R (R Z617 u92 92) u108 108),Z2370,Z3942,(R (R Z617 u92 92) u108 108)⟩,⟨Z985,(R u62 (R u50 Z2771 50) 62),(R (R Z4040 u43 43) u90 90),Z985⟩,⟨Z1299,(R u124 Z3297 124),Z1299,Z1299⟩⟩,⟨⟨(R Z190 u100 100),(R u44 (R u36 Z1823 36) 44),Z3854,(R Z190 u100 100)⟩,⟨Z731,Z2464,(R Z3964 u90 90),Z731⟩,⟨(R Z1036 u92 92),(R Z2881 u64 64),Z4065,(R Z1036 u92 92)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3452,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1940 101),Z3896,(R u65 Z443 65)⟩,⟨Z815,Z2616,Z3987,Z815⟩,⟨(R u85 Z1105 85),(R u57 Z2926 57),Z4094,(R u85 Z1105 85)⟩,⟨(R u62 Z1515 62),Z3566,(R u62 Z1515 62),(R u62 Z1515 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1588,Z3710,(R u65 Z32 65)⟩,⟨Z546,(R (R (R u42 (R Z2142 u34 34) 42) u46 46) u58 58),(R Z3925 u12 12),Z546⟩,⟨(R (R Z934 u90 90) u114 114),(R u50 Z2660 50),Z4021,(R (R Z934 u90 90) u114 114)⟩,⟨Z1217,(R Z3235 u64 64),Z4155,Z1217⟩⟩,⟨⟨(R u65 Z128 65),(R Z1657 u92 92),Z3789,(R u65 Z128 65)⟩,⟨(R Z665 u69 69),Z2409,Z3946,(R Z665 u69 69)⟩,⟨Z1000,Z2823,(R Z4045 u90 90),Z1000⟩,⟨(R Z1313 u58 58),(R u124 Z3307 124),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨Z291,(R u101 Z1890 101),Z3875,Z291⟩,⟨Z767,(R Z2483 u108 108),(R Z3971 u43 43),Z767⟩,⟨(R Z1041 u92 92),Z2891,Z4072,(R Z1041 u92 92)⟩,⟨Z1396,Z3463,Z1396,Z1396⟩⟩,⟨⟨Z476,(R u101 Z1988 101),(R Z3901 u90 90),Z476⟩,⟨Z820,Z2627,(R Z3998 u43 43),Z820⟩,⟨(R u85 Z1159 85),(R u57 Z3010 57),Z4102,(R u85 Z1159 85)⟩,⟨(R u62 Z1520 62),Z3572,(R u62 Z1520 62),(R u62 Z1520 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1606,Z3735,(R u1 Z43 1)⟩,⟨Z557,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3931 u12 12) u48 48),Z557⟩,⟨Z945,(R u124 Z2682 124),Z4028,Z945⟩,⟨Z1225,Z3246,Z1225,Z1225⟩⟩,⟨⟨(R u36 Z151 36),(R u37 (R u1 Z1677 1) 37),Z3827,(R u36 Z151 36)⟩,⟨(R Z670 u69 69),Z2415,(R Z3952 u48 48),(R Z670 u69 69)⟩,⟨Z1012,Z2849,Z4051,Z1012⟩,⟨Z1363,Z3321,Z1363,Z1363⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1895 101),Z3879,(R Z352 u69 69)⟩,⟨Z779,(R u57 (R u50 Z2490 50) 57),Z3977,Z779⟩,⟨(R u85 Z1064 85),Z2906,Z4078,(R u85 Z1064 85)⟩,⟨(R u21 Z1449 21),Z3509,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z496,(R u101 Z1998 101),Z3905,Z496⟩,⟨Z830,(R (R Z2642 u113 113) u123 123),Z4004,Z830⟩,⟨(R u85 Z1170 85),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),(R Z4128 u43 43),(R u85 Z1170 85)⟩,⟨Z1553,Z3578,Z1553,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1570,Z3619,(R u65 Z21 65)⟩,⟨(R (R Z534 u12 12) u43 43),Z2051,Z3917,(R (R Z534 u12 12) u43 43)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u50 Z2648 50),Z4010,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1197,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),(R Z4136 u48 48),Z1197⟩⟩,⟨⟨(R u65 Z69 65),(R Z1630 u64 64),Z3778,(R u65 Z69 65)⟩,⟨(R (R Z614 u92 92) u108 108),(R u101 Z2317 101),(R Z3939 u12 12),(R (R Z614 u92 92) u108 108)⟩,⟨Z970,(R u101 (R u85 Z2742 85) 101),(R Z4035 u90 90),Z970⟩,⟨Z1231,(R (R Z3263 u123 123) u125 125),Z1231,Z1231⟩⟩,⟨⟨Z178,Z1811,Z3833,Z178⟩,⟨Z718,Z2425,Z3961,Z718⟩,⟨Z1022,Z2859,Z4060,Z1022⟩,⟨Z1384,Z3339,Z1384,Z1384⟩⟩,⟨⟨(R u1 Z408 1),Z1905,Z3884,(R u1 Z408 1)⟩,⟨Z809,Z2594,(R Z3984 u90 90),Z809⟩,⟨(R u85 Z1073 85),(R u57 Z2923 57),Z4089,(R u85 Z1073 85)⟩,⟨(R u62 Z1507 62),Z3524,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1584,Z3658,(R u65 Z26 65)⟩,⟨Z543,(R Z2060 u100 100),(R Z3922 u12 12),Z543⟩,⟨(R u50 Z896 50),Z2654,Z4018,(R u50 Z896 50)⟩,⟨Z1202,(R Z3232 u64 64),Z4150,Z1202⟩⟩,⟨⟨(R u65 Z117 65),Z1641,Z3784,(R u65 Z117 65)⟩,⟨Z619,(R (R Z2380 u106 106) u126 126),Z3943,Z619⟩,⟨Z988,Z2806,(R (R Z4041 u48 48) u90 90),Z988⟩,⟨(R Z1310 u58 58),Z3298,(R Z1310 u58 58),(R Z1310 u58 58)⟩⟩,⟨⟨Z261,(R u36 (R Z1841 u34 34) 36),Z3861,Z261⟩,⟨Z747,Z2465,Z3966,Z747⟩,⟨(R Z1037 u92 92),Z2882,Z4066,(R Z1037 u92 92)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z3454,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z459,(R u101 Z1985 101),Z3898,Z459⟩,⟨Z816,Z2618,Z3988,Z816⟩,⟨(R u85 Z1110 85),(R u57 Z2927 57),Z4095,(R u85 Z1110 85)⟩,⟨(R u62 Z1516 62),Z3568,(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1589,Z3712,(R (R u65 Z34 65) u69 69)⟩,⟨Z547,(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z3926 u12 12),Z547⟩,⟨Z936,(R u50 (R u36 Z2663 36) 50),(R Z4024 u43 43),Z936⟩,⟨Z1219,(R Z3236 u64 64),Z4160,Z1219⟩⟩,⟨⟨(R u65 Z129 65),(R Z1658 u92 92),Z3792,(R u65 Z129 65)⟩,⟨(R Z666 u69 69),Z2411,Z3947,(R Z666 u69 69)⟩,⟨Z1003,Z2824,(R Z4046 u90 90),Z1003⟩,⟨(R Z1314 u58 58),(R u124 Z3308 124),(R Z1314 u58 58),(R Z1314 u58 58)⟩⟩,⟨⟨Z305,(R u101 Z1891 101),Z3876,Z305⟩,⟨Z772,(R Z2484 u108 108),(R Z3972 u48 48),Z772⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2892,Z4073,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1399,Z3465,Z1399,Z1399⟩⟩,⟨⟨(R u42 Z478 42),(R u101 Z1995 101),Z3902,(R u42 Z478 42)⟩,⟨Z821,Z2630,(R Z3999 u48 48),Z821⟩,⟨(R u85 Z1166 85),(R u57 Z3012 57),(R (R Z4124 u43 43) u48 48),(R u85 Z1166 85)⟩,⟨Z1529,Z3574,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1608,Z3756,(R u65 Z62 65)⟩,⟨Z558,(R (R Z2222 u105 105) u123 123),(R Z3933 u12 12),Z558⟩,⟨Z954,(R u124 Z2691 124),Z4029,Z954⟩,⟨Z1226,Z3247,Z1226,Z1226⟩⟩,⟨⟨(R u36 Z160 36),(R u37 (R u1 Z1678 1) 37),Z3828,(R u36 Z160 36)⟩,⟨Z671,Z2416,Z3954,Z671⟩,⟨Z1013,Z2853,Z4052,Z1013⟩,⟨Z1364,Z3322,Z1364,Z1364⟩⟩,⟨⟨Z353,(R u101 Z1896 101),Z3880,Z353⟩,⟨Z780,(R (R u50 (R Z2562 u34 34) 50) u58 58),Z3980,Z780⟩,⟨(R u85 Z1065 85),Z2909,(R Z4083 u43 43),(R u85 Z1065 85)⟩,⟨(R u85 Z1475 85),Z3510,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z2011,(R Z3908 u43 43),(R (R Z510 u90 90) u106 106)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2643 u113 113),Z4006,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1182,(R u62 (R u57 Z3106 57) 62),(R Z4129 u43 43),Z1182⟩,⟨Z1559,Z3579,Z1559,Z1559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1572,Z3620,(R u65 Z22 65)⟩,⟨Z539,Z2052,(R Z3918 u12 12),Z539⟩,⟨(R u85 (R u65 Z868 65) 85),(R u50 (R u36 Z2650 36) 50),Z4015,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1199,(R u62 (R (R Z3183 u46 46) u58 58) 62),(R Z4137 u48 48),Z1199⟩⟩,⟨⟨(R u1 Z102 1),(R Z1631 u64 64),Z3780,(R u1 Z102 1)⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z2325 u105 105) u125 125),Z3940,(R (R Z615 u92 92) u108 108)⟩,⟨Z971,(R u62 (R u50 Z2764 50) 62),(R Z4036 u90 90),Z971⟩,⟨(R u57 Z1239 57),(R u124 Z3295 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z181,(R Z1813 u100 100),Z3835,Z181⟩,⟨Z719,Z2426,Z3962,Z719⟩,⟨Z1025,Z2863,Z4061,Z1025⟩,⟨(R (R Z1388 u89 89) u92 92),Z3341,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1933 101),Z3886,(R u65 Z434 65)⟩,⟨Z810,Z2613,Z3985,Z810⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2924 57),Z4090,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1512,Z3563,Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1585,Z3660,(R u65 Z27 65)⟩,⟨Z544,(R u57 (R u42 Z2070 42) 57),(R (R Z3923 u12 12) u90 90),Z544⟩,⟨(R u50 Z898 50),(R u36 Z2657 36),Z4019,(R u50 Z898 50)⟩,⟨Z1213,(R Z3233 u64 64),Z4153,Z1213⟩⟩,⟨⟨(R u65 Z118 65),(R Z1654 u92 92),Z3786,(R u65 Z118 65)⟩,⟨Z621,Z2382,(R Z3944 u90 90),Z621⟩,⟨Z989,Z2811,(R Z4043 u90 90),Z989⟩,⟨(R Z1311 u58 58),Z3299,(R Z1311 u58 58),(R Z1311 u58 58)⟩⟩,⟨⟨Z284,(R u37 (R Z1888 u5 5) 37),Z3873,Z284⟩,⟨Z749,Z2471,Z3967,Z749⟩,⟨(R Z1039 u92 92),(R Z2884 u64 64),(R Z4069 u43 43),(R Z1039 u92 92)⟩,⟨(R (R Z1393 u89 89) u123 123),Z3458,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z465,(R u101 Z1986 101),Z3899,Z465⟩,⟨Z818,Z2619,Z3991,Z818⟩,⟨(R u21 Z1130 21),(R u57 Z2928 57),Z4096,(R u21 Z1130 21)⟩,⟨(R u62 Z1518 62),Z3569,(R u62 Z1518 62),(R u62 Z1518 62)⟩⟩⟩,⟨⟨⟨Z35,Z1603,Z3713,Z35⟩,⟨Z548,(R (R Z2218 u105 105) u108 108),(R Z3927 u12 12),Z548⟩,⟨Z941,(R u36 Z2666 36),(R Z4025 u48 48),Z941⟩,⟨Z1222,Z3237,Z4161,Z1222⟩⟩,⟨⟨(R u65 Z130 65),Z1659,Z3823,(R u65 Z130 65)⟩,⟨(R Z668 u69 69),Z2413,Z3948,(R Z668 u69 69)⟩,⟨Z1007,Z2837,(R Z4049 u90 90),Z1007⟩,⟨Z1341,(R u124 Z3309 124),Z1341,Z1341⟩⟩,⟨⟨Z308,(R u101 Z1892 101),Z3877,Z308⟩,⟨Z775,(R Z2486 u108 108),Z3974,Z775⟩,⟨(R u85 Z1060 85),Z2903,Z4074,(R u85 Z1060 85)⟩,⟨Z1405,Z3505,Z1405,Z1405⟩⟩,⟨⟨(R u42 Z479 42),(R u101 Z1996 101),Z3903,(R u42 Z479 42)⟩,⟨Z822,Z2639,(R Z4000 u48 48),Z822⟩,⟨(R u85 Z1168 85),(R u57 Z3014 57),(R Z4126 u43 43),(R u85 Z1168 85)⟩,⟨Z1540,Z3575,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1627,Z3763,(R u65 Z63 65)⟩,⟨Z564,(R Z2299 u46 46),(R Z3934 u12 12),Z564⟩,⟨Z956,(R (R Z2696 u100 100) u114 114),Z4030,Z956⟩,⟨Z1228,(R (R Z3258 u123 123) u125 125),Z1228,Z1228⟩⟩,⟨⟨Z172,(R u101 (R u65 Z1698 65) 101),Z3829,Z172⟩,⟨(R Z694 u46 46),Z2418,Z3956,(R Z694 u46 46)⟩,⟨Z1014,Z2855,(R Z4055 u43 43),Z1014⟩,⟨Z1365,Z3323,Z1365,Z1365⟩⟩,⟨⟨Z400,(R u101 Z1898 101),Z3881,Z400⟩,⟨Z785,(R (R u50 Z2563 50) u58 58),Z3981,Z785⟩,⟨(R u85 Z1066 85),(R u57 Z2919 57),(R Z4084 u43 43),(R u85 Z1066 85)⟩,⟨(R u85 Z1481 85),Z3512,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z512,(R u36 Z2030 36),(R Z3909 u48 48),Z512⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2644 u113 113) u123 123),Z4007,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1189,(R u62 (R u57 Z3112 57) 62),(R Z4132 u43 43),Z1189⟩,⟨Z1560,Z3614,Z1560,Z1560⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
