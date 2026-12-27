import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2676202 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 11363464594523139899412) (lf 16980484301) (lf 125358687682646)) (node (lf 3557007381) (lf 106115691405471) (lf 16980598971) (lf 3557007381)) (node (lf 105014166282395) (lf 5839167571) (lf 3506487) (lf 105014166282395)) (node (lf 11342766245) (lf 6510338079) (lf 136349106503696) (lf 11342766245))) (node (node (lf 11074183301) (lf 12282388647) (lf 15906709681) (lf 11074183301)) (node (lf 3691175943) (lf 55531042021381) (lf 991297) (lf 3691175943)) (node (lf 123705863954589) (lf 118761551708356) (lf 3244363) (lf 123705863954589)) (node (lf 12685025453) (lf 123709957996704) (lf 1294366) (lf 12685025453))) (node (node (lf 13355901063) (lf 136352328220840) (lf 2023635) (lf 13355901063)) (node (lf 1261056276323024916) (lf 1695949) (lf 3490067) (lf 1261056276323024916)) (node (lf 10773348923201055662084) (lf 9076798002144061571222) (lf 3318163) (lf 10773348923201055662084)) (node (lf 11745419407) (lf 130307497435301) (lf 100067638165556) (lf 11745419407))) (node (node (lf 113810124955783) (lf 139100906021045) (lf 16712130775) (lf 113810124955783)) (node (lf 1286173) (lf 14027448519) (lf 3162411) (lf 1286173)) (node (lf 56628540153895) (lf 136354006221012) (lf 3391859) (lf 56628540153895)) (node (lf 11879686289) (lf 1908841) (lf 123158187999296) (lf 11879686289)))) (node (node (node (lf 9798992004) (lf 11363716799950764670996) (lf 139104127590573) (lf 138553498501216)) (node (lf 5704687637) (lf 105015911309471) (lf 139105000063164) (lf 5704687637)) (node (lf 8191210140077751713934) (lf 6107586579) (lf 3408193) (lf 8191210140077751713934)) (node (lf 11342749833) (lf 123710025195735) (lf 100066027552796) (lf 11342749833))) (node (node (lf 1105927) (lf 12282405033) (lf 130857723101360) (lf 1105927)) (node (lf 47832447049751) (lf 125358554316997) (lf 3195139) (lf 47832447049751)) (node (lf 106113677893777) (lf 1761367) (lf 3375445) (lf 106113677893777)) (node (lf 15906218149) (lf 6913040483) (lf 125354929586206) (lf 15906218149))) (node (node (lf 2751537157) (lf 12685107355) (lf 2056371) (lf 2751537157)) (node (lf 1269787) (lf 1679437) (lf 3522841) (lf 1269787)) (node (lf 99517145063557) (lf 1777753) (lf 3375461) (lf 99517145063557)) (node (lf 35737416622121) (lf 1892455) (lf 123157382692916) (lf 35737416622121))) (node (node (lf 88520417992845) (lf 139101174472877) (lf 16577650871) (lf 88520417992845)) (node (lf 103914654638235) (lf 14966972559) (lf 3309867) (lf 103914654638235)) (node (lf 127005338443943) (lf 16846119067) (lf 3375481) (lf 127005338443943)) (node (lf 7084346957107568115856) (lf 66527500738601) (lf 1736788) (lf 7084346957107568115856)))) (node (node (node (lf 4630585349) (lf 12685058213) (lf 7449927727) (lf 4630585349)) (node (lf 117110136348821) (lf 4362592289) (lf 778303) (lf 117110136348821)) (node (lf 2214846481) (lf 1744981) (lf 3227973) (lf 2214846481)) (node (lf 1532079) (lf 123710025097375) (lf 117658213859356) (lf 1532079))) (node (node (lf 4764852231) (lf 16711606441) (lf 958515) (lf 4764852231)) (node (lf 100615985488007) (lf 56630687883271) (lf 3326211) (lf 100615985488007)) (node (lf 1351717) (lf 12617969311018801217558) (lf 3539285) (lf 1351717)) (node (lf 3288719399) (lf 57731139264549) (lf 100066832859176) (lf 3288719399))) (node (node (lf 95118293049477) (lf 35738221977645) (lf 8121131093) (lf 95118293049477)) (node (lf 87421711769747) (lf 15906513101) (lf 3178789) (lf 87421711769747)) (node (lf 125906229436549) (lf 8120901719) (lf 3359079) (lf 125906229436549)) (node (lf 11879702697) (lf 128108608413863) (lf 1490998) (lf 11879702697))) (node (node (lf 82814444134824463330082835) (lf 139100905906333) (lf 16712130777) (lf 82814444134824463330082835)) (node (lf 846764701413228684) (lf 15101206735) (lf 3391797) (lf 846764701413228684)) (node (lf 1384489) (lf 53332555767885) (lf 3539321) (lf 1384489)) (node (lf 3557187603) (lf 15638257833) (lf 1884262) (lf 3557187603)))) (node (node (node (lf 13221568645) (lf 1396149973036711974) (lf 16040714415) (lf 13221568645)) (node (lf 3691175955) (lf 12953559201) (lf 1024121) (lf 3691175955)) (node (lf 4362346525) (lf 102762089264516544363790356) (lf 3211591) (lf 4362346525)) (node (lf 4094042157) (lf 53332690051105) (lf 92369580261406) (lf 4094042157))) (node (node (lf 10134560903) (lf 16711688361) (lf 679987) (lf 10134560903)) (node (lf 963870385950048390) (lf 127008023044231) (lf 3547567) (lf 963870385950048390)) (node (lf 55528894308389) (lf 119311441649815) (lf 3539287) (lf 55528894308389)) (node (lf 7449600047) (lf 107598678076773038304280612) (lf 123156577386536) (lf 7449600047))) (node (node (lf 9961593105863934074886) (lf 33538661785629) (lf 7852564565) (lf 9961593105863934074886)) (node (lf 120409073901723) (lf 1695823) (lf 3375401) (lf 120409073901723)) (node (lf 1368103) (lf 136903762043093) (lf 3211631) (lf 1368103)) (node (lf 106114751766697) (lf 9076870068535266394278) (lf 138550679928886) (lf 106114751766697))) (node (node (lf 12013756563) (lf 4228341815) (lf 8389615707) (lf 12013756563)) (node (lf 86441664369572614550798358) (lf 123709085556881) (lf 3522869) (lf 86441664369572614550798358)) (node (lf 10920940892388331929636) (lf 105181121531399715726917660) (lf 3383707) (lf 10920940892388331929636)) (node (lf 12550856883) (lf 1941613) (lf 123159530176596) (lf 12550856883))))) (node (node (node (node (lf 1106053) (lf 11363716799950764785700) (lf 16980484269) (lf 136353804124246)) (node (lf 5704491029) (lf 106115691372719) (lf 138555311210682) (lf 5704491029)) (node (lf 8191210140627843104918) (lf 6107603027) (lf 3522871) (lf 8191210140627843104918)) (node (lf 11879653543) (lf 6376087639) (lf 86871887822876) (lf 11879653543))) (node (node (lf 13221666949) (lf 12282290327) (lf 15906513073) (lf 13221666949)) (node (lf 5838659591) (lf 1459212463857246212) (lf 794689) (lf 5838659591)) (node (lf 106113677910161) (lf 118761551708308) (lf 3260747) (lf 106113677910161)) (node (lf 15906250925) (lf 1013431976446263456) (lf 116558836432926) (lf 15906250925))) (node (node (lf 13356032135) (lf 4228358203) (lf 2023603) (lf 13356032135)) (node (lf 1261056275651919880) (lf 1794253) (lf 3375385) (lf 1261056275651919880)) (node (lf 10773348927599370608644) (lf 9076770979996205891734) (lf 3490145) (lf 10773348927599370608644)) (node (lf 16040452239) (lf 1062977070778040516) (lf 105565196386356) (lf 16040452239))) (node (node (lf 113811198828687) (lf 139100906021021) (lf 16712130743) (lf 113811198828687)) (node (lf 51131384602653) (lf 14966989007) (lf 3195179) (lf 51131384602653)) (node (lf 56627600613383) (lf 6376104027) (lf 3506547) (lf 56627600613383)) (node (lf 106114751733905) (lf 66527500755045) (lf 125357211287616) (lf 106114751733905)))) (node (node (node (lf 1089541) (lf 12685058227) (lf 139104127393965) (lf 138555109113976)) (node (lf 29139004465157) (lf 105015642808479) (lf 16980590780) (lf 29139004465157)) (node (lf 1318945) (lf 14430150867) (lf 3440961) (lf 1318945)) (node (lf 8560081976655523119240) (lf 123710025195679) (lf 105563585773596) (lf 8560081976655523119240))) (node (node (lf 1543577607) (lf 16711606453) (lf 130857454665904) (lf 1543577607)) (node (lf 47832446984199) (lf 116561924366468) (lf 3227907) (lf 47832446984199)) (node (lf 123708011454621) (lf 52232641372183) (lf 3391829) (lf 123708011454621)) (node (lf 15906349229) (lf 194620404039779) (lf 126454441230366) (lf 15906349229))) (node (node (lf 2751602697) (lf 12819325107) (lf 1859763) (lf 2751602697)) (node (lf 17044376608787) (lf 6241755205) (lf 3326235) (lf 17044376608787)) (node (lf 125906229469349) (lf 66526426882133) (lf 3391845) (lf 125906229469349)) (node (lf 35737416605737) (lf 56631493189671) (lf 125356405981236) (lf 35737416605737))) (node (node (lf 7674638247921714299016) (lf 139101174472861) (lf 1117028512710705334) (lf 7674638247921714299016)) (node (lf 103914654638229) (lf 16040714383) (lf 3326251) (lf 103914654638229)) (node (lf 127005875314855) (lf 1126021967331868826) (lf 3408249) (lf 127005875314855)) (node (lf 1466419) (lf 15638257893) (lf 1753174) (lf 1466419)))) (node (node (node (lf 2483200005) (lf 12685058197) (lf 1648378493358686254) (lf 2483200005)) (node (lf 117110136283269) (lf 4362477601) (lf 8255168575) (lf 117110136283269)) (node (lf 4362346527) (lf 51132995625029) (lf 3260741) (lf 4362346527)) (node (lf 12483674284) (lf 122610245099679) (lf 125354795368476) (lf 12483674284))) (node (node (lf 2617434119) (lf 12953493673) (lf 1007699) (lf 2617434119)) (node (lf 118209782210711) (lf 1468220762757849094) (lf 3350935) (lf 118209782210711)) (node (lf 29140078370853) (lf 12617996333166656798742) (lf 3359063) (lf 29140078370853)) (node (lf 4228259887) (lf 55531981545509) (lf 105564391079976) (lf 4228259887))) (node (node (lf 112710479093893) (lf 35738221977629) (lf 8121131061) (lf 112710479093893)) (node (lf 102815008792731) (lf 15906480325) (lf 3326245) (lf 102815008792731)) (node (lf 810742502202318980) (lf 6510288981) (lf 3457383) (lf 810742502202318980)) (node (lf 106114751783057) (lf 127008828350631) (lf 123157516910646) (lf 106114751783057))) (node (node (lf 10403094675) (lf 7084401006900703232156) (lf 136905708339416) (lf 10403094675)) (node (lf 846763051944411276) (lf 123709085573265) (lf 3424565) (lf 846763051944411276)) (node (lf 22542605918217) (lf 53332555767837) (lf 3187075) (lf 22542605918217)) (node (lf 3959873587) (lf 16712016101) (lf 2031736) (lf 3959873587)))) (node (node (node (lf 10000375941) (lf 1396149973036711958) (lf 131407076245678) (lf 10000375941)) (node (lf 5838659603) (lf 869299194305052832) (lf 1024097) (lf 5838659603)) (node (lf 6509830173) (lf 102762974726248130400632852) (lf 3227975) (lf 6509830173)) (node (lf 7315267629) (lf 106389051217826615441096736) (lf 98966650126366) (lf 7315267629))) (node (node (lf 13355786375) (lf 105565331554472) (lf 13651140117477859147826) (lf 13355786375)) (node (lf 1543675913) (lf 117661570228358) (lf 3383707) (lf 1543675913)) (node (lf 55528088969221) (lf 118211661586583) (lf 3178845) (lf 55528088969221)) (node (lf 7449468943) (lf 107598678058756990325784612) (lf 125355600674856) (lf 7449468943))) (node (node (lf 96216999387271) (lf 68723570810909) (lf 7852564533) (lf 96216999387271)) (node (lf 120409073868947) (lf 6375989319) (lf 3408169) (lf 120409073868947)) (node (lf 30239724216359) (lf 136904298930391) (lf 3285391) (lf 30239724216359)) (node (lf 11879686313) (lf 8781695141208057757862) (lf 1572928) (lf 11879686313))) (node (node (lf 1220629) (lf 4228309039) (lf 8389615675) (lf 1220629)) (node (lf 86441664369572614550765582) (lf 14027432081) (lf 3359031) (lf 86441664369572614550765582)) (node (lf 10920940888539839889416) (lf 1826911) (lf 3539327) (lf 10920940888539839889416)) (node (lf 12550824083) (lf 1639378441399271468) (lf 125358553464916) (lf 12550824083))))) (node (node (node (node (lf 1204357) (lf 11363716799950764785684) (lf 15906480301) (lf 125359358771296)) (node (lf 3556941829) (lf 106115691372703) (lf 2072701) (lf 3556941829)) (node (lf 8191210140627843104910) (lf 5704933395) (lf 3277117) (lf 8191210140627843104910)) (node (lf 11342766217) (lf 6376054863) (lf 92369446043676) (lf 11342766217))) (node (node (lf 13221798021) (lf 9076653868811560468630) (lf 130857723298000) (lf 13221798021)) (node (lf 5838921751) (lf 1459221259950268420) (lf 3162371) (lf 5838921751)) (node (lf 123705863954577) (lf 117112082825364) (lf 3293515) (lf 123705863954577)) (node (lf 12684992677) (lf 123709555343520) (lf 117658348077086) (lf 12684992677))) (node (node (lf 1122313) (lf 4094124083) (lf 2056419) (lf 1122313)) (node (lf 1261056276323024904) (lf 1794255) (lf 3408153) (lf 1261056276323024904)) (node (lf 99517413531813) (lf 9076798002144061472918) (lf 3514795) (lf 99517413531813)) (node (lf 8781505959783715618958) (lf 1062977070778040484) (lf 1474612) (lf 8781505959783715618958))) (node (node (lf 927837190414786694) (lf 106115557138589) (lf 16577781975) (lf 927837190414786694)) (node (lf 85835946946058649289785356) (lf 16040730831) (lf 3244331) (lf 85835946946058649289785356)) (node (lf 56628540137479) (lf 8255152219) (lf 3539315) (lf 56628540137479)) (node (lf 12953460905) (lf 57731273498665) (lf 136352327729216) (lf 12953460905)))) (node (node (node (lf 1409359877) (lf 12148170917) (lf 1135037413527748780) (lf 1409359877)) (node (lf 46732801187861) (lf 1581121) (lf 16980476092) (lf 46732801187861)) (node (lf 2214846493) (lf 14698586323) (lf 3506497) (lf 2214846493)) (node (lf 163831125229612) (lf 123710025162959) (lf 1277980) (lf 163831125229612))) (node (node (lf 2617319431) (lf 12953510057) (lf 129757943038128) (lf 2617319431)) (node (lf 100615985488019) (lf 125358017388676) (lf 3252619) (lf 100615985488019)) (node (lf 123708011454609) (lf 12617996333166656897094) (lf 3473749) (lf 123708011454609)) (node (lf 15906218125) (lf 15504023779) (lf 136350046027806) (lf 15906218125))) (node (node (lf 9740061023700435124228) (lf 1548349) (lf 1126035161941164210) (lf 9740061023700435124228)) (node (lf 32437673631771) (lf 7315497029) (lf 3490077) (lf 32437673631771)) (node (lf 125905424130181) (lf 5973401685) (lf 3457381) (lf 125905424130181)) (node (lf 11215908654132681342992) (lf 13208364209916567371814) (lf 138550545711156) (lf 11215908654132681342992))) (node (node (lf 7674638256168252850312) (lf 139100905971885) (lf 2039929) (lf 7674638256168252850312)) (node (lf 103914654638221) (lf 8781650092566125265038) (lf 3178801) (lf 103914654638221)) (node (lf 127005875364007) (lf 68725718605909) (lf 3449251) (lf 127005875364007)) (node (lf 3691421747) (lf 136904835916005) (lf 1835104) (lf 3691421747)))) (node (node (node (lf 4630683653) (lf 846776247694688404) (lf 16040911055) (lf 4630683653)) (node (lf 954862087519248530) (lf 11806208975238779502624) (lf 7449862207) (lf 954862087519248530)) (node (lf 6509830175) (lf 51132995510293) (lf 3293509) (lf 6509830175)) (node (lf 1417261) (lf 122609976598687) (lf 126454307012636) (lf 1417261))) (node (node (lf 4764917767) (lf 16711688373) (lf 811091) (lf 4764917767)) (node (lf 118209782145159) (lf 1468229558850871302) (lf 3416479) (lf 118209782145159)) (node (lf 55528357437477) (lf 119311441748167) (lf 3408215) (lf 55528357437477)) (node (lf 7449485359) (lf 57731139018789) (lf 1376296) (lf 7449485359))) (node (node (lf 918828891648401540) (lf 68723839311925) (lf 8389566549) (lf 918828891648401540)) (node (lf 120407194837147) (lf 13758931085) (lf 3211559) (lf 120407194837147)) (node (lf 1026919682631073957) (lf 8120901717) (lf 3178861) (lf 1026919682631073957)) (node (lf 12953460911) (lf 131407143297191) (lf 125356540198966) (lf 12953460911))) (node (node (lf 12013707411) (lf 1564735) (lf 2056315) (lf 12013707411)) (node (lf 846764701413179532) (lf 14027448465) (lf 3473717) (lf 846764701413179532)) (node (lf 57727112241161) (lf 68725718556749) (lf 3219847) (lf 57727112241161)) (node (lf 3691405331) (lf 15638241449) (lf 2064508) (lf 3691405331)))) (node (node (node (lf 11074117765) (lf 1396146124410372118) (lf 16040960209) (lf 11074117765)) (node (lf 3691241495) (lf 1613893) (lf 1024065) (lf 3691241495)) (node (lf 6509830161) (lf 102762974708232082422267924) (lf 3342663) (lf 6509830161)) (node (lf 4094009381) (lf 123709958062288) (lf 100066161770526) (lf 4094009381))) (node (node (lf 11208351879) (lf 136351657132200) (lf 2056439) (lf 11208351879)) (node (lf 2214780937) (lf 126457663250566) (lf 3326217) (lf 2214780937)) (node (lf 55528894341157) (lf 9076798002144061571270) (lf 3277149) (lf 55528894341157)) (node (lf 11879702695) (lf 107598678076773038304034852) (lf 126455112319016) (lf 11879702695))) (node (node (lf 96217938927759) (lf 95509714830349899919622172) (lf 7852433461) (lf 96217938927759)) (node (lf 837756402579759250) (lf 7449731143) (lf 3457321) (lf 837756402579759250)) (node (lf 56628003282983) (lf 136904298930389) (lf 3482023) (lf 56628003282983)) (node (lf 106114751766673) (lf 9076843046387410583718) (lf 116561118134336) (lf 106114751766673))) (node (node (lf 3556941843) (lf 4228309023) (lf 8255135803) (lf 3556941843)) (node (lf 88521357615255) (lf 15101206673) (lf 3408183) (lf 88521357615255)) (node (lf 10920940892388331929608) (lf 6510338135) (lf 105562780467216) (lf 10920940892388331929608)) (node (lf 837769598330101906) (lf 16980484325) (lf 136353669906516) (lf 837769598330101906))))) (node (node (node (node (lf 1204359) (lf 11363716796102272647188) (lf 139104127590605) (lf 136354475212896)) (node (lf 5704425477) (lf 106115691307167) (lf 16980590828) (lf 5704425477)) (node (lf 8191210140627843072142) (lf 5839151123) (lf 3350935) (lf 8191210140627843072142)) (node (lf 11879653541) (lf 6376054815) (lf 98966515908636) (lf 11879653541))) (node (node (lf 7231862348606289805445) (lf 12953510069) (lf 130857723297968) (lf 7231862348606289805445)) (node (lf 47832446984211) (lf 125908377247941) (lf 3187075) (lf 47832446984211)) (node (lf 123708011454623) (lf 118761551593620) (lf 3342667) (lf 123708011454623)) (node (lf 11611185293) (lf 1859683) (lf 123155906297886) (lf 11611185293))) (node (node (lf 2751537159) (lf 4228341787) (lf 2056403) (lf 2751537159)) (node (lf 1261056276323008520) (lf 14631420108) (lf 3490073) (lf 1261056276323008520)) (node (lf 125905692598437) (lf 9076798001593970114710) (lf 3342691) (lf 125905692598437)) (node (lf 1450033) (lf 1062975421309026468) (lf 117659824472116) (lf 1450033))) (node (node (lf 927837191354310790) (lf 139101174472885) (lf 16577781943) (lf 927837191354310790)) (node (lf 88521223397525) (lf 14027448463) (lf 3260715) (lf 88521223397525)) (node (lf 10847144907794660253702) (lf 6376087635) (lf 3252619) (lf 10847144907794660253702)) (node (lf 12953460881) (lf 66527500754985) (lf 138551351017536) (lf 12953460881)))) (node (node (node (lf 2483101701) (lf 12148170901) (lf 7449927759) (lf 2483101701)) (node (lf 117110136283283) (lf 35738356260897) (lf 1007711) (lf 117110136283283)) (node (lf 53328528793629) (lf 14698602707) (lf 3178821) (lf 53328528793629)) (node (lf 1433773) (lf 123710025162911) (lf 116558702215196) (lf 1433773))) (node (node (lf 4764803079) (lf 16711688375) (lf 958547) (lf 4764803079)) (node (lf 118209782145171) (lf 1630279) (lf 3293443) (lf 118209782145171)) (node (lf 864779649745649808) (lf 12617996333166656897046) (lf 3490133) (lf 864779649745649808)) (node (lf 1433647) (lf 15436906723) (lf 138549069316126) (lf 1433647))) (node (node (lf 24740957921293) (lf 33539064504349) (lf 8121131109) (lf 24740957921293)) (node (lf 10404369013426501156891) (lf 7315628109) (lf 3490079) (lf 10404369013426501156891)) (node (lf 125906229502117) (lf 6510288983) (lf 3539301) (lf 125906229502117)) (node (lf 106114751783081) (lf 13208337187768711561254) (lf 105565330604086) (lf 106114751783081))) (node (node (lf 1543675923) (lf 139100905971869) (lf 1693419988130267224) (lf 1543675923)) (node (lf 846764701413228692) (lf 1712209) (lf 3375413) (lf 846764701413228692)) (node (lf 819750800968704134) (lf 51133398294557) (lf 3506553) (lf 819750800968704134)) (node (lf 3959857203) (lf 16712016103) (lf 1867876) (lf 3959857203)))) (node (node (node (lf 4630814725) (lf 1499191) (lf 16040911023) (lf 4630814725)) (node (lf 1237015) (lf 12953575613) (lf 1720442135247568958) (lf 1237015)) (node (lf 2214830097) (lf 102762974726248130400632900) (lf 3342661) (lf 2214830097)) (node (lf 3288703013) (lf 1843297) (lf 138548935098396) (lf 3288703013))) (node (node (lf 4765048839) (lf 16711590057) (lf 811059) (lf 4765048839)) (node (lf 819742003734659206) (lf 127008023109831) (lf 3514795) (lf 819742003734659206)) (node (lf 29139809902597) (lf 122610110881991) (lf 3490135) (lf 29139809902597)) (node (lf 4228243495) (lf 107598678076773038304280644) (lf 117659019165736) (lf 4228243495))) (node (node (lf 918828892453707908) (lf 35738221912093) (lf 8389566517) (lf 918828892453707908)) (node (lf 120407194820755) (lf 1062963875027648652) (lf 3309863) (lf 120407194820755)) (node (lf 1026915284316102788) (lf 123709622509781) (lf 3342701) (lf 1026915284316102788)) (node (lf 11879702673) (lf 9076870068535266394310) (lf 126456051843126) (lf 11879702673))) (node (node (lf 10403111059) (lf 4362592311) (lf 1024123) (lf 10403111059)) (node (lf 1302559) (lf 15101206733) (lf 3506485) (lf 1302559)) (node (lf 57727112224777) (lf 51132995575837) (lf 3416479) (lf 57727112224777)) (node (lf 12282405043) (lf 16712016041) (lf 117661971955796) (lf 12282405043)))) (node (node (node (lf 13221601413) (lf 1396149973036613654) (lf 15906709713) (lf 13221601413)) (node (lf 5838725143) (lf 55531042086981) (lf 991329) (lf 5838725143)) (node (lf 106113677910173) (lf 102762974726248130400518164) (lf 3162443) (lf 106113677910173)) (node (lf 7315365933) (lf 123709958062240) (lf 105563719991326) (lf 7315365933))) (node (node (lf 13355835527) (lf 136352328237224) (lf 2023651) (lf 13355835527)) (node (lf 1261025489326342152) (lf 181425459019852) (lf 3211535) (lf 1261025489326342152)) (node (lf 55528894275589) (lf 8191327264458147414166) (lf 3342685) (lf 55528894275589)) (node (lf 12819226791) (lf 128108474179749) (lf 138549740404776) (lf 12819226791))) (node (node (lf 113810124972175) (lf 139101174472891) (lf 16712130791) (lf 113810124972175)) (node (lf 981886983952621714) (lf 5302181903) (lf 3522857) (lf 981886983952621714)) (node (lf 30239321546759) (lf 123159866687700) (lf 3359091) (lf 30239321546759)) (node (lf 12953460909) (lf 9076870068535266164902) (lf 117660629778496) (lf 12953460909))) (node (node (lf 5704425491) (lf 106115691405495) (lf 16980599003) (lf 5704425491)) (node (lf 88521357615247) (lf 1008921229322190992) (lf 3473719) (lf 88521357615247)) (node (lf 10920940892388331913224) (lf 6510338127) (lf 1179664) (lf 10920940892388331913224)) (node (lf 1482805) (lf 15906676941) (lf 138552693194836) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def p2676202 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152a306c301065d 0xb5402a454b8aee 0x117404482048c1f 0x15e4299461183da) (w 0x184e2bc84fa8a67 0x30410d86158986 0x86230bc08903da 0x5040c6827b02b6)) (q (w 0x129c25684d109ca 0x50600084a50956 0xf620e1c1c300c9 0x302221c4430896) (w 0xab2268c0a5069a 0xc8419183fd0046 0x1866186847f090e 0x1ce073807301b9))) (q (q (w 0xcbc073c5330985 0x187621c832e8c37 0x187e24384470645 0x188605481ed0435) (w 0xd120c4c1890429 0x81219fc33f0882 0x10f424343458102 0xa0414381928c47)) (q (w 0x16b409385e48503 0x15dc28445ad8c0e 0x12ec2af843a8a13 0x13ce2b684f28abf) (w 0x14aa2b6c61309dd 0x15142a1452b8aee 0xa5428484f08a87 0x13cc10445098402)))) (q (q (q (w 0x142414a84310a16 0x7660ec819289e7 0x81a284c4fb0431 0x10c4100450b83da) (w 0xff424642018412 0x12de25b84cc8413 0xafc27485410a49 0x126c30544cd831a)) (q (w 0x1896133848a8a4b 0xc6618c842f063d 0x39418fc24d0915 0x63425984ea81cb) (w 0x13c42bb856a89d7 0x18a618583228c4f 0x122a315c4370775 0x12040c9462d84de))) (q (q (w 0x18c62bb84f08c5f 0x13da319c4010919 0x18d6103852f0a8a 0xc742a6855d0a59) (w 0x151429746378776 0x18e61fc848c8a5f 0x154231dc52b0ad5 0x11fc1b545518af2)) (q (w 0x18f621c831c8af3 0x13f2274c4e90319 0x7b4278821b096a 0x7f225ac4530a16) (w 0x8e411a816f0322 0x190622f84728c7f 0x12aa321c34907a2 0x427286458ace))))) (q (q (q (q (w 0x98413681928c8f 0x4322852084c3 0x7b41014645857e 0x192e2b385208c93) (w 0x862326c0d506d5 0x9c40c9464f83da 0x12cc258426384c6 0x12ce0fc844c8963)) (q (w 0x18fc22683690905 0x41408380770676 0x151429b433b8086 0x8ea241c50106d3) (w 0xc7229bc20d0442 0x102c0c94651886a 0x122c23f8481058e 0xb1a205c263091a))) (q (q (w 0x10ac21382e1080a 0x10ac0d184248ca7 0x19561ac8472884b 0x5ba32bc4830665) (w 0x87232cc1bd0306 0x12e4264465b8906 0x161e04185868993 0x12ae25684ab0001)) (q (w 0xa6a256c4bb0a11 0x1032284c1bf037a 0x1036213842b05a2 0x169232ec04b0189) (w 0x137a1c0c37d0702 0x12e428144df8972 0x197e044850a8a07 0x63225cc4b909f1)))) (q (q (q (w 0x13940c644f98c8e 0x148629082be89cb 0x64c0b784810965 0x10ac21281bd0306) (w 0x13c42bb84c4884b 0x8440d281528967 0x13c61e18025091a 0x5ba29bc1810a6d)) (q (w 0x8d41178155031e 0x1431f41558302 0x884106853702a6 0x1004163420d8302) (w 0x834226847f0a6f 0x176a106c45f0352 0x13c40aa863f8946 0x11cc19a8181041a))) (q (q (w 0xf4c1e8804308be 0x18f41034155856e 0x836041858c8303 0x13c622e8089040d) (w 0x185e04e827d0c2d 0x4240818069004d 0x7ec1258009012a 0x167c23f80d9089a)) (q (w 0x185c15482c70326 0xb4417f840307fa 0x162c21284270236 0xce419a8183030a) (w 0x173c239840b066e 0x128c1888043072e 0xadc0b5816902aa 0xf441ea83d30c86)))))) (q (q (q (q (q (w 0x128c2e1402788be 0x9e11c8237004e 0x7f2034c0890b0d 0x45430b409580f2) (w 0x5560f582148213 0x87a0b5c4090789 0x6842464183813a 0xb1c0c984010ca6)) (q (w 0x884226847f0902 0xf4c1ea83d108be 0x11ca0c2c16d056e 0x117c0c281fb866a) (w 0x2541b5418587a2 0x10c0b78191046a 0x82c245409588fe 0x11fc22680950476))) (q (q (w 0xcdc2138401058e 0x6f415b83d508be 0x9c0c2804302de 0x117c23983d107a6) (w 0xf4422f81fb07a2 0x25629584c4804f 0x61625384a50001 0x7ee251822f0bcd)) (q (w 0x16ba105c1230675 0xffc17f820b0212 0x6f4213842b081a 0x63c0c881c1037e) (w 0x8e411a816f0b9a 0x7ec2ec8473066e 0xf44021839708be 0xadc32183d307aa)))) (q (q (q (w 0x60a084c4a30bce 0x9c084416f84fa 0x157426e40278936 0x117c1af84728213) (w 0x9c18883d1072e 0x13440738330804f 0x3020dec301014a 0x3120dfc31b012a)) (q (w 0x47c28441fb8142 0xb8415d420b84d6 0x17a423983590856 0x117c31f822f0cb2) (w 0x9c1ea83d10086 0x88604280c6804f 0x92e25d84fb0439 0x16da154c07b0649))) (q (q (w 0x70403242ff86fa 0xcd62b6820480cb 0x81c19bc4370771 0x19e0e080668673) (w 0xf720dec34d0379 0x70622f83ed075a 0xcee18783890679 0x15fa057c0af0011)) (q (w 0x15742a943d18096 0xbc41c683a287a7 0xf561c4839e8747 0x15a21eec55d0a99) (w 0x18ec18d43ed8a66 0x102e1fe848887ff 0x17d2206c4990bfd 0x12c400044258932))))) (q (q (q (q (w 0x129e178842a894b 0xf32258c4990bcd 0xea41e744bb8752 0x9a412f819289bb) (w 0xafc325851089f7 0x11141e34509854a 0x2a42eb454d890e 0x69c0ab45538b56)) (q (w 0xbac0e1455d803a 0xbae00f860e8387 0x192033c03d00cd 0x118432a403d807a) (w 0x142e229850a80cb 0x22c3c45d0cbd 0x12a400044af895e 0x1c626080708003))) (q (q (w 0x632254c4e10319 0x139c0c644c189c6 0x138628f82be831b 0xafa271c523057d) (w 0x151c1d542bf8a4e 0x139e2b0843a8757 0x10ea28fc5650875 0x15dc273443b8ac6)) (q (w 0x131e2a284c689cf 0x1c2267c545099d 0x15cc25440718a8a 0x13862b984e08953) (w 0x1302000c5750001 0x159c28844c18aea 0x146e2b3851a8a23 0x632289c55b0a25)))) (q (q (q (w 0x156c271418d8ab6 0x14562a0851489c7 0x134a257c541095d 0x141c26544d38a0e) (w 0x12f628384bc8997 0xce2283c2c30c31 0x4e41de43398272 0x4e431582028a47)) (q (w 0x15061f485ee8a4f 0x15160f881ef09f1 0x151e1008205026e 0x116c318854b0a4d) (w 0x156e281821a8a4f 0x8122b0c27d0c41 0xb3426645638c4e 0x15961dc83bb0336))) (q (q (w 0xe722b3c34b0c19 0x114c2e5457385e2 0xa741924575889e 0x16be28782a28aef) (w 0x19122e5c55d01e9 0x8122ebc3050606 0x17fe318852b0c7a 0x123424581a30c5d)) (q (w 0x5740b184f88347 0x7740e9819282bb 0x77604c84aa82c7 0x1932307c1610975) (w 0xe4e23f8393061e 0x186604c81f50435 0x15a315c4810915 0x5841e7405785aa))))))) (q (q (q (q (q (q (w 0x57c10e462f8752 0x77605081dc8c77 0xaa231ec09d0435 0x2d405742a9853a) (w 0x8540fb823e815f 0x13842aa83fa816b 0x190e140829a83ef 0x12a427646478806)) (q (w 0x66c1fd41cd839a 0x556098815489db 0x12ea01ac035079d 0x31a0dac1b50362) (w 0x175a25dc049010e 0x192e18d8319053e 0x99613382650b2d 0x15c2019c0330069))) (q (q (w 0xb3c1de40358992 0x191c24645978596 0x854224848a8c8f 0xeda329c2670c9b) (w 0x5b411242cf859e 0x7ee02381fa8cab 0x191a009c01302f5 0x17d42bf85a103ce)) (q (w 0xef609883bc8c8f 0xbd420a82b705d9 0x13a202fc39500be 0xf620e4c1c90396) (w 0xd0215bc41702da 0xc5a057c469015e 0x12fc02c42ed8606 0x127c25185e480b3)))) (q (q (q (w 0x12fe24f85f2872b 0xf9430782dd079d 0x5ba16ec1610752 0x5be04e80c50c2a) (w 0x136230ac41707bd 0xd6419144ad895a 0x9bc31946598616 0x198626380be8cbf)) (q (w 0x77e0ef81d50325 0x198e25f82350c7d 0x872332c2d30559 0x139425781dd02ca) (w 0x21c18c416589d2 0x1dc06f43198542 0x19a61fe84868ccf 0x55a335c2ff0b71))) (q (q (w 0xa921dfc025077e 0xf62287c1850a1e 0xd0a013c3d7004e 0x112424343438616) (w 0x18a61ab862887af 0xd9e1b183670635 0xc8a336c0a50661 0x302011c3210046)) (q (w 0xd74191466f8102 0x6f604181bc8ce3 0x19ce25c831f0c21 0x157a33ac2fd0741) (w 0x234102447788ee 0x19de135848c811b 0xc9233cc26b0915 0x156c29c43c18782))))) (q (q (q (q (w 0x19ee224862c8ab7 0x81233ec4b90a9d 0x18f233fc55f09de 0xfbc239463d83da) (w 0x9f431e468188be 0xcf402083408c7b 0xcf623084728083 0xaaa341c4cf0a01)) (q (w 0xd6c23946858c66 0xff41e2468788c2 0xff420082ac8d13 0x7b422b82048d17) (w 0x1a3e124848a8d1b 0x372348c2690915 0x1a0c10d468f8d1e 0x7b427340f981f2))) (q (q (w 0x1a4e0f682048d07 0x11ba34ac3e908dd 0x15e234bc4510696 0x111c24345798712) (w 0x9bc10446998642 0x109e20c84268d37 0x8921a0c30f0681 0x187410e469d88d2)) (q (w 0x7660e781d88d3f 0x54a350c35d08e5 0xf0c0d286a3804a 0x8242438445078a) (w 0x9bc2c541a587fa 0x10c6218821a8d4b 0x11ba2bcc30f0af1 0x187410d46a788a6)))) (q (q (q (w 0x14cc30980a50c3b 0x1d410781fc8d53 0x83e086866e80eb 0x14cc10e80370661) (w 0x2ac2b885690a06 0x30401a846e8cdf 0xd601a80c68d57 0xcba356c04b018d)) (q (w 0x5a430a46af885e 0x1ac608b80c68c2b 0x18e20e3c1c70535 0x111c19246b3849a) (w 0x1ade17183a48d6b 0x1ae602d828b020d 0x10b235dc0250555 0x18ca35ec40105ee))) (q (q (w 0xf8c26e46bf84d6 0x9e22f802689bb 0x185234ac44f0d29 0x116c291461587e2) (w 0x17fe22e85fe8a47 0xf7a19cc45b0671 0x183a1edc3db087e 0xfcc0d243df87ca)) (q (w 0x4e422d83ba834b 0x111c1e0443f8752 0x9bc245848d0c9a 0x9433243c18122) (w 0x19342468447064a 0x246048826f0c5a 0x17fe35385ff0ad5 0x158e22985630d4d)))))) (q (q (q (q (q (w 0x90c037803309f1 0x5e410382030366 0x137c25c864f043a 0x13e60b081ed0a06) (w 0x13e40bc81990405 0x5840f684df0972 0x6e4256817889f3 0xf7c0b083e5036a)) (q (w 0xcc03784ae836b 0x81c1dd821d002a 0x1364318854b0c26 0xea40f6845b09b6) (w 0x560b083e50272 0x12e427c800d040d 0xc1428f403383da 0x13b425782a308f2))) (q (q (w 0xee42b28011059a 0xbc019854f0776 0x155400a817b02f2 0x116c27484a90a2a) (w 0x5841f283cf05ba 0x4e40f681b50752 0x11f4184851e802b 0xa8c2eb851e80df)) (q (w 0x14840fb851108f6 0xc0c2d741b5859a 0x11f4037851f030a 0xb340cd8015036a) (w 0xcc2a783bb0772 0xbc0bc82dd08b6 0x5841f283cf02f6 0xeac2af40338752)))) (q (q (q (w 0x61609f820680df 0x3d4002812101bd 0x37e2ae815701e6 0x1232079c47f0c59) (w 0x14cc34f415785a6 0x19f41dd41b58c26 0xe7a0dcc45b040e 0x39c30641f786c2)) (q (w 0x91410c40e78182 0x29406142198486 0x100c136848c8547 0x29c0fa821c84db) (w 0x50e0cb8142814f 0x29434a81b50ad1 0xfb434b419786a2 0xe7a181c56705a7))) (q (q (w 0xd5c19043098d6e 0x12e42a5833886c3 0x22435385710ad6 0x2a410f43ab86aa) (w 0x147415a43cf84fa 0xe0c1c284cc87db 0xbe417982c688f3 0x12bc26b816685f3)) (q (w 0xee416683fa88f7 0x4e422d83a9087e 0x11f605280e6859b 0x81a1e6c4370799) (w 0x2042c744a98272 0x6ac07a44ad8112 0xd3430641ad835a 0x44c04f80e6899b))))) (q (q (q (q (w 0x63c0c8827281cf 0x1174129808c89af 0x7b4052821a811b 0x148428d82b484a7) (w 0x13b60b0864e89d3 0x30a0c1c1610305 0x132406144f98112 0x65e0b081968a23)) (q (w 0x80c13c819f0029 0x184c31881ed09da 0x152c1dc84d90aa2 0xf941d4813909b6) (w 0x1366263820e802b 0xe92276c01502f1 0x2941994515825a 0xfb625283ec8a3b))) (q (q (w 0x19b228fc1310789 0xf0a21cc21d0872 0x14822aac3c50d46 0xd821b7c36f06ee) (w 0xc2c01143618616 0x1374195821e86ef 0x4e422d84ec8657 0x65a26ec3e502c2)) (q (w 0x15c428181610656 0xaf20cbc5690aa2 0x4c410040438086 0x4e422d82028657) (w 0x86010815289db 0x5fa28ec37d0a39 0xeea2aec1350396 0xafa09dc13b0542)))) (q (q (q (w 0x2242ff43bb870a 0x13940af84aa8acb 0x26c05184a48957 0xbc01684388b1f) (w 0x91c0674439814a 0x11c05180c2819f 0xbc01b817c848f 0x129415883308b5f)) (q (w 0xd8c17642b18b1e 0xbb628b82bf054a 0xb3e14f82cf062d 0x7dc3198391058d) (w 0x145e090826f01e6 0x138e271853d06f1 0x163c1b3853f06f1 0x15a42998331065a))) (q (q (w 0xc0418d831d0596 0xcc2196c56b0a56 0x16be2c784a50b5e 0x13a40b080a70c89) (w 0xd9c16582a10872 0x114418d831d0546 0x14ac2b884c90a06 0xc0433682db0ad6)) (q (w 0x14cc05284cd0696 0xfb22ebc6970ad2 0x17fe03f808705b6 0x183e2ec82270bcd) (w 0x1742322c2670d49 0x12842ed8695844e 0x15f433a85e08d3f 0x14ec16d84e08afb)))))))) (q (q (q (q (q (q (q (w 0xb2c1b38379065a 0x14ac180831b063a 0x11c061432d8ad6 0x5ea352c58f094a) (w 0x28c0238331006e 0x2d632280b48d6f 0x19142c4867b0429 0x89c2ec467b844e)) (q (w 0x12541ef45d98932 0x2942668551032e 0x65e34b85690a66 0x4d40d982cf08f1) (w 0x87c21b81f302fa 0x57c33780470d6e 0x140c22881970bfe 0x152c295857109be))) (q (q (w 0xc0433685d70ad6 0x14cc05284cd0696 0x4d634f86970ad2 0x16cc0bec2270b61) (w 0x1c20cbc1350942 0x7d408b8111019e 0x12f4252804d0c32 0xa8421c82bf0996)) (q (w 0x134415183670596 0xb6c228831b063a 0x13341a583010cda 0x4ac0fb40cf814a) (w 0xdec194866b0367 0x14ac06780830b0a 0x15c428184c90ad6 0x14cc05284cd0ade)))) (q (q (q (w 0x11b418886970ad2 0x128409a85b3032e 0x65e04d850e826b 0xb3e16582a38146) (w 0x5c25d829302fd 0xc742ed82cf0022 0x137c26484510636 0xd2c2b5852b0ae2)) (q (w 0xf7e18186970602 0x12c42f186450411 0x4d41ef80830942 0x89c1fe85d487bf) (w 0x2941338439891a 0xc0c05285d90606 0x13821efc13507be 0x12141bc853b070a))) (q (q (w 0xa4e14984b10732 0xa4c08c81170af9 0x137c00b817f06f6 0x12ec1cc810b0022) (w 0xd9c12382cb032e 0x15c42648135063a 0xc041a584510636 0xf7c34b856b0a56)) (q (w 0x1422149c0a50d2a 0xcc406182db0092 0xc741b382cb0526 0xd2c18084510636) (w 0x14ac2b884c9026a 0x1a5c2b485330ad6 0xe14176429387be 0x1144252856b0a56))))) (q (q (q (q (w 0x1a5c051808700fe 0x1ae402a42ed8696 0x34406980090326 0x2d4077801d034e) (w 0x179c090826f01ea 0x173c2cf85e10b16 0xdc40d3c4a1003b 0x11b417682c906ea)) (q (w 0x20c03d83df06f6 0x294149809f012e 0x12640d342ed826a 0x25c03d837b08da) (w 0xb241be80a5013e 0x114417683170546 0x14ac09a834b0602 0x20c1ef86970ad6))) (q (q (w 0x169a0d3c293010e 0x71a151c11f0256 0x53c08f817f0502 0x17542ce85890262) (w 0x99430782270cf6 0x15c426f8499051a 0x1ec09a81a70d2e 0x2ec04f80a50106)) (q (w 0x50c35b40bb8526 0x50e26985af094a 0x2c405a81510011 0x7600e85e7015a) (w 0x72056c217047d 0xe0c15f82c90932 0x173c2cf837b08da 0xcc416d808300f6)))) (q (q (q (w 0x1fc05d814307be 0x15a42998293010e 0x1a5c0ff857109be 0x4d42f1834b0602) (w 0x76250846d015a 0xe1c00e837d07bd 0x55435b401d87be 0x14cc2b884df0cde)) (q (w 0x12541e640ad8ad2 0xfb40b0821f043a 0x12641328695015a 0xcc416d85510a06) (w 0x1a5c2b885690a66 0x20c03d834b0602 0x2ec00e808700fe 0x142200ec3df0526))) (q (q (w 0xcc406182db0022 0x2d6052817c815b 0xb2c26683670159 0x2ee180831b063a) (w 0x114425085b3016a 0x15c426481350696 0x15a4299856b0a56 0x16ca09ac01d0d2e)) (q (w 0x2d600e80b50942 0x11b424c85170b7d 0xe1c2cc85b90622 0x14cc05a84cd0652) (w 0x20c2c286970ad2 0x133417f801d026a 0x1a5c2b48533016a 0x141200ec329003a)))))) (q (q (q (q (q (w 0x80205ac25d031a 0x74120413581c6 0x67c1fd414388da 0xeac09c814f8402) (w 0x155c2b884b90b8a 0xc7416583030b1e 0xc041a584510636 0xb3c34b856b0a56)) (q (w 0x114418d831d0606 0x15ac29583010696 0x77a0a8c4990d2e 0x9ac14d80ef01a6) (w 0x170414282a30b9a 0x22403484990b36 0x27c052815100f6 0x66405a41518606))) (q (q (w 0x13c410081ef01c6 0x6c424c828d0b8a 0xc7400b817b02fe 0x21c02484bb0636) (w 0xc04228814302a2 0x12e426f84c90696 0x1a5c2b5852b0ae2 0x1a941dd40e3803a)) (q (w 0x50e09c84f103e2 0x91c29981970159 0xc6c18e82cb06ce 0x50c2e240ad8602) (w 0xc7416583670972 0x14ac05683010636 0x15a42b884c90ad6 0x74228834b0d2e)))) (q (q (q (w 0x6cc2e140ad81c6 0xca4188846d0942 0x2242e4806906f6 0x2b6071801d015a) (w 0x11e200ec01d0b89 0x13c410081ef0332 0x5ec0bf81b1003a 0xc6c18e82cb002e)) (q (w 0x38c05680870092 0x137c1a5830108a2 0x15ac29585710972 0x16d400ec49f0d2e) (w 0xea423b832c815b 0x129415a811703e2 0x30c355802f009a 0x12f42c7851b0662))) (q (q (w 0x13241c282bf0a42 0xb2c2b485330ae2 0xc7415083670636 0x15ac29583010112) (w 0x136228834b0d2e 0x123432683f90779 0x4e006801281c7 0x50e09982510401)) (q (w 0x53e09c814f0671 0x4e40f681330281 0x14f428982a482a3 0x14820aac2cb06f2) (w 0x143a0bec37506da 0x63618d831d0596 0x8020cbc32b0a99 0x1ba0ccc13304b2))))) (q (q (q (q (w 0x87410d81610926 0x165c1b1837880df 0x69e22283c2833f 0x1a9a00ec1710039) (w 0x1a20d8c08907fe 0x6ce18885c90366 0xcc20e3c3a90771 0x8a40564251805e)) (q (w 0x59e1e581668453 0xd2c18082d30cd9 0x7440ed819284bb 0x33c05280ba83a3) (w 0x64a067c34b08a2 0x4ac2cf41db81a6 0x49c2ce42658242 0x27c08686aa8527))) (q (q (w 0x59e0b3855e8547 0xa2614582890325 0x8a611482330b9d 0x8a42e0822d0b85) (w 0x6c622881b08453 0x64a145c0a50605 0xfe41dc427f84fe 0xa4e14985d2854b)) (q (w 0x13242958533019d 0x15ac2b4856f0a06 0x33e00e86970ae2 0x61c02a82f300d9) (w 0x9ec0b34145828a 0x59e10d821d0926 0x7ac10a81890289 0xb24163806102ce)))) (q (q (q (w 0x129400082bf09aa 0x41a014c0090052 0x7ac031821b04ea 0x2e410a82c70326) (w 0xc0a4805300a2 0x34c06a80d10052 0x191413280f501de 0x20c03f80870b16)) (q (w 0x17842f3859f00f6 0x8cc052825d019e 0x7422883010652 0xe141c1838706f6) (w 0x15c428182170ad2 0x6cc06740298d2e 0x126411480290b86 0x2b4236832906f6))) (q (q (w 0xa2c1144029893e 0x9fa014c029015a 0x128401440518506 0x14ac2b586a68053) (w 0x11441808089063a 0xe82029c0290696 0x4d4110406185e2 0x2ec2c78011002e)) (q (w 0x741a58451009a 0xafc18a837d0052 0x13241c283830596 0x15ac29585710972) (w 0xd2c35385690a66 0xdf416584e30052 0x126402983850706 0xa41a583010362))))))) (q (q (q (q (q (q (w 0xfd41fe81a6803b 0x8b42ed40298cd2 0x13605685d10942 0xa2a029c1df0535) (w 0x138a00ec04d003a 0x51c0b5404d8596 0x21e20b83d880ff 0xc0418e809509a1)) (q (w 0x2b614f84e2812b 0xe8205cc39100c1 0x106421440cf85a2 0x131c1b480ba81a3) (w 0x34e27e85010a56 0x3561fe83f50789 0x86a09ac4090325 0x144429c414589fa))) (q (q (w 0x20c08c8094828f 0xe1401784e8812b 0x14d406184cd0662 0x2ea0a4c301098a) (w 0x13dc29984c70a5e 0x29430880bb89de 0x5ae25980c082cf 0xe920c3c3b30639)) (q (w 0x176a0c4c2c705ee 0x11740b341a7893a 0x126c2f041678112 0x2b418d41b1893a) (w 0x18c4295808d063a 0x5c0aa40ad88ba 0x234103831d0636 0x86c27e86310a56)))) (q (q (q (w 0x5e0f6845d0602 0x30a046c55b0c19 0x28c262853504a2 0x9dc05681448147) (w 0x7b418083850706 0xe0c13b8016815b 0x5160e781a2802f 0x64a073c38701cd)) (q (w 0x89422581f9010e 0xb1a043c4670512 0x12e4308415585ee 0x1334046828f0a72) (w 0x2940f6808908fa 0x6ce23f8678811b 0x5a05ac19d0169 0x49433a4017815a))) (q (q (w 0x73e11885d0815b 0xc0419786730a71 0x7e611c85da83d7 0xa8410ac5510065) (w 0x5410381b909de 0x7b422e81390752 0x4de09b81508443 0xc6a0a8c65b065d)) (q (w 0x137c10a42298c6a 0x4e41dc854f0a92 0x197210ac1ed0752 0x74c0d14251823a) (w 0xecc2dd41a38536 0x30c2c3831d02e6 0x10ec26484b90a56 0x11d429c853506d2))))) (q (q (q (q (w 0x7b40f5860d02a2 0x22422e8301014a 0x47608e86ac83a7 0x17120f5c1a50ba9) (w 0x74c2e8425d846a 0xc720e9c1ff034a 0x18c42978149053e 0x52609c858709ee)) (q (w 0x34c31881390b0d 0x1174052825309fa 0xc040a442658112 0x526052808908ba) (w 0x6942e883830bde 0x74e1e481ff03a6 0xeb41fe851f0b0d 0x74c2da427f8176))) (q (q (w 0x13240b980c283a7 0x2ec0a885390b0e 0xc0405281ed0c1a 0x18320a8c08908ba) (w 0x1bc2614147828e 0x4cc0b984eb0186 0x9e413d821d0b0e 0x7b413280d30176)) (q (w 0x22422e8301014a 0x2ee11781d280df 0x17c2037c06f02a1 0x1742099c5d10442) (w 0x2ec044813300de 0x7e412e822f0b6a 0x12e418f82008177 0x5460cc85468267)))) (q (q (q (w 0x12e42a583f90671 0xcbc29c8535091a 0x155c0a741d38602 0x2ee05d85da829f) (w 0x93429c84b90401 0x74e09c81d30c1a 0x7e610086b30671 0x81a132c45d0d05)) (q (w 0xed418e4137826e 0x14d425c852b0b0e 0xc04052860d0a72 0x522103c08908ba) (w 0x16d42e882070706 0x52403781ea8293 0x16ec052827e83d7 0x5240f585bd0b62))) (q (q (w 0x8d412e845d0112 0x2ec1f0822f0472 0x7ae1f285b48293 0x16d42e8806f0b89) (w 0x8e411a814903d6 0x1be2ed80bb045e 0xf1413482670d45 0x9a40ab40bb8786)) (q (w 0xf1401286a30556 0xeb41fe83eb0786 0x7ae27d829a8293 0x15020a2c1450535) (w 0x18120a4c5b50292 0xf0a11ac5b907d2 0x3541fe814d0d0a 0x18e419c40d5875a)))))) (q (q (q (q (q (w 0x17ca0a6c6310a96 0x5242f8427f80de 0x7fc0a4c3e702e2 0x172a141c01d0622) (w 0x5c42c986530256 0x127c2f6820907d2 0x171403d8083003a 0x29c21c428b8506)) (q (w 0x5d4281852b031a 0x14e429a8049008e 0x11441808567028e 0x7414185c507d2) (w 0xa0c11385c4828f 0xa2c0a380a50ba2 0x168409381f6828f 0x17b41c3837b0652))) (q (q (w 0x51c0bac31106fa 0x14e1408052828f 0x99c00e83110291 0x5262da8147828e) (w 0x81c141c22d0ba1 0x3542f7428b803a 0xf84188828b0be2 0x8242f740d5803a)) (q (w 0x740a480d507c6 0x8cc0a440d58b8a 0xec427340d581aa 0x123c12984b509fa) (w 0xc040f680a50922 0x3520a4c451003a 0x356037827f02ea 0x174400e82070b89)))) (q (q (q (w 0x5242e2401d845a 0x16d4116801d0ba2 0x59c2e2401d80d2 0x93400e85b50506) (w 0x3540a3826704d6 0x54200ec27f00de 0x742ed406f835e 0x356200842c803b)) (q (w 0x64a0a3c4a30039 0x11142408027082e 0x100c0c940278806 0x120415b848d0293) (w 0xa3411d848b088a 0x5462f9845f003a 0xb1a0b3c3ef0be5 0x49408181758716))) (q (q (w 0x30420083d1012e 0x92408c8487018e 0x98c0c9858d0902 0xaea081c417082a) (w 0x2e41ed80870162 0x21e131812102da 0x49433a80b902e9 0x31c24383d10802)) (q (w 0x163413981190902 0xa341448103010e 0xbf41e880c6810f 0x6842c6842d0232) (w 0x131c043840304e2 0x80407384f70b42 0xca4188835f0112 0x93400e85c50c82))))) (q (q (q (q (w 0x17bc09c81510476 0x7414685f30b8a 0xac40a7408782ce 0x14b40f884b907ba) (w 0xa8418d82290a62 0x4e41d48637053e 0xf94044830108ba 0x157c0a185448163)) (q (w 0x153c2a481af0972 0x11d424083b90326 0x123424583f90806 0x53431b80a30542) (w 0x17c409c83e50752 0x117418080890bde 0x40e2e28087003a 0xf74092c3e5038d))) (q (q (w 0x80424384f507f2 0x13ca0a1c45d0272 0x25c05e822504ea 0x9cc070819f03a6) (w 0x5fc0bc819502b2 0x14fc2ab81c9059a 0x7bc05882b1095e 0x4241ee80a303e2)) (q (w 0x18c4150867f0a66 0x11d424084ef09ea 0x50c10086370892 0xc0409c83e50752) (w 0x1174126828d090a 0x17c42f78089003a 0x40c0438463028e 0x171400e828d0476)))) (q (q (q (w 0x741468240810f 0x28c0d280870147 0x55c35d40878b6a 0x102c22283c3078a) (w 0x882051c3f307fa 0xe441ce40b187ca 0x3862408134817b 0x40e24384450aa9)) (q (w 0x123209ac483065d 0x386131848b01c2 0xdda02bc01f00ad 0xf9421f414386ae) (w 0x53e2298692829b 0x4ea0a8c45b0309 0xd3c28e413b88b2 0x9e1f7802682af))) (q (q (w 0x11f20b3c3550ac9 0xf9410a416d869a 0x5e622c864a82eb 0x242019c1390065) (w 0x116c00a40918782 0x5d622d8174802b 0xb1a0bfc22b010d 0x484079865f0172)) (q (w 0x17b407385a10b1a 0x13a2073c01d0946 0x6fc0b0815f0596 0x184c218821f012a) (w 0x5b416d84c30706 0x39c08c81bd09a2 0x174413b8301014a 0x16d4043817f003a))))))))) (q (q (q (q (q (q (q (q (w 0x12342408148812b 0x48613180e78916 0x2320a4c1cf0129 0x171405284a3002e) (w 0x8dc0a4801d090a 0xca00bc34d012a 0x51a046c5510212 0x5c2f94095869a)) (q (w 0x46608c80c0802f 0x17b20a3c24b0985 0x6a406f4095812a 0x3cc246864d0902) (w 0x83406fc62d04de 0x4d41e740f380f6 0x5a09ac3870152 0x256043809501e6))) (q (q (w 0x832079c2f30741 0x25404380170d36 0x95c14a4087869a 0x5c04485c4812b) (w 0x5e2f98087046e 0x72043c5410b69 0x5e00b834b0942 0x76130862b0325)) (q (w 0x5262f783e30be1 0x7e20b6c4450915 0x5fe09c86310a96 0x26c0c2c61b0181) (w 0x1bc27d409b860e 0x4840ea829a80df 0x9c245419584d6 0x9ec183847a804f)))) (q (q (q (w 0x14cc35481b5065e 0x76c082419f814a 0x41617282e3038a 0x4da0d4c45b0951) (w 0x9e4197842f060e 0x7b410e815f06fa 0xf5c20f8442826f 0x6f615382c682bf)) (q (w 0x6b417580510345 0x122c35a826b01ea 0x3d6135812b0cee 0x42c2c6826b0289) (w 0x5c423d802d018a 0x29410e84c906a2 0x94c13d827503da 0x55a016c5710a06))) (q (q (w 0x14cc0da819f006e 0x19da01bc37d014a 0x193a013c26b004e 0x18ea062c27b02b6) (w 0xcdc27640ab8156 0x121c30283f90272 0xaa429341458cd2 0x100c029415782fe)) (q (w 0x14e245848d0902 0x6a20cfc2ad0641 0x51c06041a38c62 0x51e05281ed02c2) (w 0x6b606084b3029d 0x18c429986af0409 0x20406084c50986 0x6fe0f680a50236))))) (q (q (q (q (w 0x19920e3c1ff0479 0x111c0e4c3210046 0x74e263811c839f 0x4260808b0331) (w 0x125c0dd84130ab2 0xcbc16f80310866 0xda42bd80fb0666 0x32c0668631099e)) (q (w 0x3e427e85010a06 0x7b413e80a90c42 0x94c26c85008063 0x46c0a3408b8152) (w 0x195c31040cd8102 0xc207cc27d0152 0x1872018c37d021e 0x15c42b485030a66))) (q (q (w 0x294128410f88de 0x10442078058828f 0x15ec24b800101f6 0x124023804b099e) (w 0x14042818433060e 0x5840c1813502de 0x13b202cc09f04fa 0x14332409f89de)) (q (w 0x1d603a81fd064a 0x3ee20181a10851 0x160a09ac1bf0b09 0x6fc2ca416f837e) (w 0x164c0da809e8333 0x4d40df8161014a 0x101c163409f83da 0x6ee0e484868343)))) (q (q (q (w 0x934135809f0331 0x22a04fc3290702 0x4c0d4408b84fa 0x4942a784df0972) (w 0x116c1f2813902ea 0x1582009c16103da 0xc42c941758c26 0x5d427784ed0063)) (q (w 0x27c09a816f0792 0xca41c0824d04d6 0x22c2c2409f83da 0x45402c408b8b32) (w 0xe04066858300b3 0x12cc0d440cd8652 0x7b42c68081041e 0x16a20b7c5a1014a))) (q (q (w 0x22c066816f0062 0x4c02c85a88063 0xfb202cc3290702 0x3040fd807d010a) (w 0x45416c86a90986 0x154c16380f904fa 0x11fc2da80590b56 0x1afc33b848b07f2)) (q (w 0x85c04f8031004e 0x1742013c3290702 0x6940138031845e 0x6dc0b28036804f) (w 0x184c0da86a902a2 0x30426284c30c62 0x96412780a50136 0x16ec09a80810236)))))) (q (q (q (q (q (w 0x7b419482ff0b0a 0x46c0b581a8806f 0x1aa202cc58d0102 0x18c43098533026e) (w 0x46c06084c50986 0x1642c9837d0102 0xde0f68037014a 0xdc08f826b00a5)) (q (w 0x17140d280270062 0x9e31f84bf069e 0x10f422084710375 0x9c11c863e806f) (w 0x11fc0de4027897e 0x9a014c6690052 0x111c0a240278cc6 0x152c2b884b902ae))) (q (q (w 0xa7429140598ad6 0x123422383f9064a 0x164045c24d0916 0x15ac2a5817f00f6) (w 0x1641a8846e80b3 0x181411a8453004e 0x9c2e486070b72 0xc24283815480b3)) (q (w 0xa94243409b874a 0x55c2768447086e 0x1ec04581390a96 0x17bc045c54b02fe) (w 0x11bc2b8856b0972 0x17cc1a485750a82 0xa6404d409f8b6a 0x12340e7848a8137)))) (q (q (q (w 0x16404f809b8136 0x111c19040598b8a 0x33633e8200813f 0x861e380210649) (w 0x97c27d81df01a1 0x840de82f101a3 0x9a4222844708fe 0xff42f6848d090e)) (q (w 0x86120802700b2 0x16622d86310115 0x43a045c0270bd9 0x2e207cc38704fa) (w 0x3e42cc80b9824e 0xbc420c842b07c2 0x77c1a880a5089e 0x16ec16385b1003a))) (q (q (w 0x189423f848104da 0x2a605480f8821f 0x111c32983bf0649 0x12c32340f98c4a) (w 0x29406080c30216 0x99c2bb80e2822b 0x452071c625088e 0x15c426484850152)) (q (w 0xa8a08ac35108de 0x14c2ce413586a2 0x4542c481350526 0x15ac2a580e300f6) (w 0x113c1f4835108de 0x1234200810f0122 0x612071c22704ce 0x16a209ac387021a))))) (q (q (q (q (w 0x45421781350172 0x10ac1f080f900f6 0xd4405282f10832 0x1754163801d03be) (w 0x9c08780e30b26 0x120413682270122 0x1234200862508fe 0x17cc045802104ce)) (q (w 0x9e25085da803b 0x9a00ec5f3003a 0x8400e820904ce 0x13ec073401d8be6) (w 0x74421381928043 0xff4222848100fe 0x5a41ed407f87ea 0xaec226846b07e2))) (q (q (w 0x1400183a703fa 0xc9414e82ad076e 0xfe4126820500f6 0x11fc18684870916) (w 0x10a2001c1910586 0xc163840105ee 0x1d4226400383ca 0x1623f830d090e)) (q (w 0x20413c81650059 0x4fc09e825300fa 0x123412682050406 0x11ac00282c70802) (w 0x152c0018417075e 0x15c42b585030972 0x64419481ed0d4e 0x85c2ba8021035e)))) (q (q (q (w 0x934040814e8007 0xa1c0ca80530b26 0x15c42d484b9024e 0x171405486a70006) (w 0x17441a885750042 0xa5c0e24003845a 0x11fc15d803f0916 0xb1c20b816907b6)) (q (w 0xca41f081e50292 0xc0f283e10d7a 0x8cc00e808b0042 0x18c2d04003803a) (w 0x87413a8159038a 0x15c4052850304a6 0x171405486a703da 0x794178842b07c2))) (q (q (w 0x8b42e880210832 0xc11983510aea 0xe2f9808b003a 0x1628385370c3d) (w 0x67a016c2f70739 0x9c2f940538046 0x1fc01440038006 0x7400180298cd2)) (q (w 0x7619a82528007 0x22c1ae809b0bb5 0x199404f40638006 0x84c049848d0916) (w 0x153c223813280eb 0xfe4200812500a6 0x53203ec13908b6 0xc8427a829d07ba))))))) (q (q (q (q (q (q (w 0x7bc0f8815c813f 0xf44101855d02f6 0xba42a7806b0972 0x2c00c801f049a) (w 0x1994245839d024a 0x111c17883f90842 0x19c4002861f064e 0x116c1ae803708e6)) (q (w 0x7e02c84db0272 0x934223809f0401 0x1ec03e848d090e 0xd742da8139003e) (w 0x17141ae86810be2 0x7e001808b00c6 0x1aa02cc2f10179 0xe74097801905d2))) (q (q (w 0x164210866500ae 0x187c19382f10612 0x24403a826d000a 0x11cc031828d003e) (w 0xc045835d006e 0xdc23983f70bde 0x16001808b06ba 0xfcc334843d0d41)) (q (w 0x6f40d086988033 0x22c00c8004803f 0x19a401b40058006 0x141f086a1087a) (w 0x17a2001c0030116 0x82001c003002e 0x111405d4005882e 0x661fe86690412)))) (q (q (q (w 0x1aaa010c1d70325 0xd423740578102 0x166095839e806b 0x18e1a980890181) (w 0x37203ac15b0955 0x3f403b824901d2 0x17aa045c48b00fb 0x7140c94091867a)) (q (w 0xd0419f84650086 0x108c20e85eb058a 0x36407e810101fe 0x6ac1ce839f0006) (w 0x10e23f84870916 0xc02185790bd5 0x27e04e86aa8087 0xaf2054c0e90915))) (q (q (w 0x1f406e833f000e 0x15e205cc48b0492 0x2a623f839f0152 0x2a405dc0170bd5) (w 0xbf4021839f025e 0x88c1ec40bd873a 0x5b4246841f083a 0x10403b807d016e)) (q (w 0x15e405c84650682 0xe7423f82c5061e 0x17ac1cf812b0086 0xd0203ec017017a) (w 0xb1405c84650116 0x15e4021839f08fe 0xa64245408b8152 0x2de00185f68153))))) (q (q (q (q (w 0xc8c1b5824900e5 0x122c05b847f061a 0x10c1cf847f0116 0x19a4300404380fa) (w 0x1f600185ea80e7 0x10c03e83570bd1 0x2de23f868e8117 0x14602886550325)) (q (w 0x1e41a382bd0d22 0x2dc003807701b6 0x15e416281270256 0xe24187847f08d2) (w 0x100c134848c8173 0xd1c15e8051017b 0x1c03b80db00f2 0xc3c23482c5016e))) (q (q (w 0x7aa003c3890af2 0x1a72028c05d02c6 0x14401e81c302be 0x41c1a3803f057a) (w 0xb1406c82850166 0x1a01ec30f08d2 0x15e423f803d0cf2 0x1e05c83890742)) (q (w 0x1ba01ec47f0151 0x11c25c848b049a 0x20423780350ae2 0xfe31285c708a6) (w 0x7da023c3e900e5 0xfc08685a50716 0x180c023831106aa 0xd24283405188fe)))) (q (q (q (w 0xe2c2d2810d007e 0x11c02885f70116 0x16dc23f822f0c06 0x1c2c88007045a) (w 0x1e0d98003007a 0x164201ec3570135 0xfe03d808101ea 0x15ac35383490135)) (q (w 0x180c1f4803f02fe 0xf42e385b70c02 0xe34030403d845e 0x89c01e85e8807f) (w 0xe3400f403d8006 0xc2c1ab8143015e 0xf42f480070bd6 0x17ca00fc22d0006))) (q (q (w 0x2ec00f403d86aa 0x14611785f2808f 0x1a42b5817f0b89 0x14400f8087044e) (w 0xd54228846f045a 0x8b400f8051010e 0x17611685b50bde 0x1c01f8633058d)) (q (w 0x11c02e826b0256 0x101c00382c6807f 0x6c02a405d8cee 0x2cc33380f101de) (w 0xe8417982e1068e 0x111c240805d071a 0x4ac24584070812 0x11a4003826b0cee)))))) (q (q (q (q (q (w 0xf442da4007808e 0x65a023c0350037 0x59c2b8829d0972 0x9a408183e108de) (w 0xff4228848d049a 0x1c028806906aa 0x7c116803f044e 0xb1a003c2270b8a)) (q (w 0xe24021401f85c2 0x10e1aa846e807f 0x304063802b02f1 0x4b403640518632) (w 0x1760de832080ab 0x72034c38b0115 0x23427a401d83da 0x102036c1ed09de))) (q (q (w 0xbf428a40418712 0x1ce16d84e880df 0x11ca03bc2fb01a9 0x1e6230835b07e6) (w 0x30a03ac1f300e9 0x5c301401b8036 0x204358408b8bfa 0x1061878040811b)) (q (w 0x51a021c4510085 0xd5427c409b869e 0xce0f68032815f 0x41202bc45300ad) (w 0xd3406940b385ce 0x2e600b8424816f 0x177a069c1e5010d 0x3562f285dd0172)))) (q (q (q (w 0x36e22b825b0689 0x37612282430435 0x1b4008800d0371 0x58400a864902f6) (w 0x3609c83a903da 0xdd41b6816100e5 0x2ac10e866d065e 0x14ac30985330636)) (q (w 0xd3418084c50986 0x2240f68455014a 0x14bc0be817880db 0x70427b851b0bde) (w 0xb6c2f88587056a 0x5640b08173055e 0x14cc10e866d065e 0x91c0f683010c26))) (q (q (w 0x17d403680c30092 0xd3404480a5002e 0x5cc05b80a680e7 0x14a42c381a9031a) (w 0x30c024807309de 0x7b4044806d048e 0x1154052834d0602 0x16d412e80170bea)) (q (w 0x12605c85f30bb6 0xb1c036c38d0ae5 0x29e126863280e7 0x172055c66109ed) (w 0x21401940b78616 0x42427e86310352 0x82019c4ff07a6 0x344244402183c2))))) (q (q (q (q (w 0x30e13385c4810b 0x1d2068c35707a9 0x12c0e6407583ea 0x5ec0cd80c50432) (w 0x137400a8033001a 0x7b409c83e50026 0x224058400d82c2 0x17a403285ea8027)) (q (w 0x36c259808c802b 0x1441bf839a8067 0xbbc2c6811b06e6 0x17c163842b0726) (w 0x16842bf8077000a 0x14bc2a1863d023a 0x13bc27b8613098e 0x17bc00681a90be2))) (q (q (w 0x17a422e80890032 0x16d40f6828d00ca 0x17d411c80030bd6 0x97411785d10936) (w 0x17bc22d800c800b 0x12e1f783f30be2 0x6a42bf81d309ed 0x17a42f781e70112)) (q (w 0x12c0328019000a 0x8e42da80030bd6 0x17440f6849b0bea 0x1612e828d045e) (w 0xfdc2e8804b0b69 0x17a42f58065045e 0xd4c1a7825d051a 0x8e40244005800a)))) (q (q (q (w 0xd741ad85e90bd6 0x4442d04051851a 0x17403d80bf0716 0xc24191857f07a2) (w 0x36c2c6805900de 0x14042f78631098e 0x115c10e800d09fa 0x11042f885f502c2)) (q (w 0x17a435086810006 0x12c0f680a50092 0x17b402882390b6a 0x36146825d000a) (w 0x12c00686870bd5 0x97414682390b6a 0x1601880050bda 0x8e42da828d0095))) (q (q (w 0x18f2006c22f0ba2 0x27405540498ada 0x16841e8808101b6 0x4ac093812d0b1a) (w 0x18f2028c1ed0216 0x12406d40598c26 0x26c00a404983da 0x164261401580c6)) (q (w 0x1634094857f002a 0x56085809d0092 0xcc1a4834f0121 0x48c2c6857f07a2) (w 0x17b400a85a1023e 0x17440f6800d00a2 0x1411c85b5045e 0x13140d185ee801b)))))))) (q (q (q (q (q (q (q (w 0xd2408e8019002b 0x15fc0258081067a 0x49c091858d0bda 0x7b42da828d023e) (w 0x342fa80030bd6 0x18a019c0050472 0x17a400c8089002a 0x16d434380650bda)) (q (w 0x12c00185eb03da 0xa3401985a1013a 0x1411c85b50216 0x974018800d0bea) (w 0x3740db80b4800b 0x152006c21d0436 0x127c2f6401583ce 0xc61ad803e8033))) (q (q (w 0x17d2019c6630b89 0x8ac2e24049893a 0x14603e85f48097 0x15618583590641) (w 0x16610d8075043d 0x17b402fc0050c7d 0x18e340807d06b6 0x17d2037c0050bb5)) (q (w 0x12cc346406380c6 0x140d340758182 0x1d2031c06300ef 0x29412a801d0522) (w 0x5c2fa845d0112 0x8dc2e2401d869a 0x17d4014803680eb 0x176c1fb86a1093a)))) (q (q (q (w 0x740484029800a 0x8c411b85d10b8a 0x17a400285db07ee 0x5c024401d8052) (w 0x17a400e835b0bd6 0x7600285db0052 0x13c2014c4610675 0x12e421b8435030e)) (q (w 0x2242b5852b0ae2 0x20604785c4806f 0x1712046c0930b89 0x52c2e2408f8466) (w 0x24e0ff81528123 0x171204dc2110b89 0x197c2e240a584c2 0x2c631285c48157))) (q (q (w 0x171205ac1ff09ad 0x3c0c040c181be 0xd5c05b400f8022 0x2de06182088023) (w 0x12340a1868b06c1 0x1c60658070818b 0xd6c01480410579 0xa603182c508c2)) (q (w 0x10602381170afd 0x11e35386270a15 0x15c408685030019 0x1a9c023809f0ac6) (w 0x82204fc1ed013a 0x2a2065c3090532 0xb040658053088e 0xd5c03e40a98612))))) (q (q (q (q (w 0x1404540a98152 0x3cc2c040cb8152 0x36e30b810b0222 0xbc41fe807f0109) (w 0x85c03c807f838e 0x182042c5ef0196 0xe3414683970b5a 0xe3406d80a90116)) (q (w 0x2a404585fd007a 0x16d400985f080c3 0x18403185e9003a 0x3ca009c0a9010a) (w 0x2ca00ec391024e 0xa1c10581c703b2 0x3841d084090322 0x105425340618cee))) (q (q (w 0x2161f0814901a6 0xc4c026836504c9 0xdc09f8179076e 0x18405083f90bde) (w 0x85c2c6800d0cee 0xe3423682d9072e 0x11c0f685630176 0x152c29585710a06)) (q (w 0x168409380430ad6 0x4c2298355013e 0xa3405485e90112 0x742bf400d890a) (w 0xd5404f85a1022e 0x1214146808908a6 0x3400980a90bd2 0x5041b78178803b)))) (q (q (q (w 0xac007809903ba 0x93c00e803500ae 0x140c25c852b001a 0x11c2b8856b033a) (w 0xb640f680430ac6 0x224009835508a6 0x1fa006c0a90bd2 0x4c006808508da)) (q (w 0x19c00a400d842e 0x16d40f1818b05fa 0x4c4057804502ee 0x140425a857f098e) (w 0x185c31e827d0222 0x168404e808907c2 0xf84343400f801a 0x9e402784e48027))) (q (q (w 0x184c25b864f01ca 0x77427784f708f6 0x53c00580a10132 0x93415c8009035a) (w 0xa6c1f184650c2a 0x17bc0a481af022e 0x64c2c6857f0502 0x2b405e80c90cd2)) (q (w 0x11fc06b80d90726 0x79435e82c70af2 0x49c1c781c702e2 0x17ac00985f3001e) (w 0x3410b80170112 0x34c35e400b87c2 0xd5c01f805d058e 0xf8400185eb0616)))))) (q (q (q (q (q (w 0x5600285f2801f 0xd54005400f801e 0x5c2f580130be6 0x2e006800f0bd2) (w 0x53a007c3550bd1 0x1afc246824d095a 0x11bc2b884b90802 0x540058453001e)) (q (w 0x1a431e85a28027 0x27c2d04017858e 0x114c044828d090a 0x190a00ec0150016) (w 0x2f424683a10846 0x93400e8127071e 0x11bc2b884b90c22 0x2ec00a800b08a6))) (q (q (w 0x15c42818013002e 0x2c006800f08de 0x622005c01508a6 0xa641ab800f81a2) (w 0x2c00185eb018a 0x33c2464003801a 0x30c062807c8017 0x23a006c5e90006)) (q (w 0x9742f940138006 0x1042c640178006 0x4b400ec451041a 0x7c1a3402b8256) (w 0x16841c7800b0742 0x31c00d8111012e 0x742bf80c100f6 0x15c426485b507a2)))) (q (q (q (w 0x2e228808708de 0xbe41d0838d0a6d 0xf4043802b0016 0x10f4061848d04ba) (w 0xff4058847f088e 0x30c0098017091a 0x3405d800d0006 0x2e04d80a28007)) (q (w 0x16d2006c0910b69 0xfdc2da401380ea 0x6e1fa85b4802f 0x7a200ec1710125) (w 0x5c411f401f82e2 0xd614683948057 0x103201bc35b00d9 0x6c430440418172))) (q (q (w 0xe401d83428087 0x3ec00f84288073 0x1c2e8401f8836 0x1e00c80270006) (w 0x10a200cc0250039 0x109200ec2f7080a 0xe8c0074007800e 0x5c19e400f86ae)) (q (w 0x4e4066814c804b 0x1a2400c83c2804f 0x19200cc669088a 0xff400c403b87e6) (w 0x3ac062401987e6 0x18142fd8629001e 0x1ec0538026808b 0x1964011829d055a))))) (q (q (q (q (w 0x64185805506b2 0x1142f48121031e 0x66090818f0032 0x5c03286870bf1) (w 0x128c03185f10032 0x9c2f740178092 0x3b416b829d0112 0x18cc17b824d074a)) (q (w 0xc401282c70802 0x17b403c835b006e 0x5c25180630be2 0x8400e40178092) (w 0x7c24081930836 0xbdc3198487016a 0x18c01b82c70802 0x17b42fa828d0062))) (q (q (w 0xd6c0124019893a 0x5c25180190bda 0xfc03940178be6 0x5c0374019805a) (w 0xe3400840178be6 0x461ab80190712 0x1a2200bc01700f9 0x12200ec669088a)) (q (w 0xbec1634017802e 0x5c03785f2803f 0x443034017800e 0xec2fa8007072a) (w 0x8600b80b68023 0x72008c5f50022 0x3600b800d0036 0x462fa801100f9)))) (q (q (q (w 0x42009c0170025 0x1c2f94011893a 0x44011c06f0037 0x179401085248023) (w 0x8602f8007006a 0x232012c0170101 0x5c0254027802e 0xc600b80a4805b)) (q (w 0xca01ac0170155 0x5c0054033802e 0x10c1f98011003a 0x840038607000a) (w 0x34003860a800b 0x2e24e800500f2 0x2c14680790055 0x1274028400b800a))) (q (q (w 0x6a005c00b001b 0x17aa002c00500f2 0x5e008807d0082 0x54008806f01a9) (w 0x160058005002e 0x2e03582f5003d 0x16002802d0035 0x2601280270011)) (q (w 0x4615086510275 0x17c00380330c0d 0x142f740158bda 0xd401b82c6802f) (w 0x4c2f9401d8052 0x85c00e802a8027 0x75c005401d8006 0x4bc311803900b6))))))) (q (q (q (w 0xc433282d50012 0xd84314800f00a6 0xfc18580c50286 0x1c2002c357000a) (w 0x146400081f5060a 0x18bc05f802f0566 0xf4c263813b05ba 0x13f427f85010a96)) (q (w 0x8342f883a90306 0x27401e80630b1a 0x1640e580948003 0x152c309850d0022) (w 0x131426184c70a56 0x42c680830232 0x27400285e908b2 0x7400180f70226))) (q (q (w 0x542fa82770026 0x17cc1ad80188003 0x5c00085a1071e 0x176c00a80070bea) (w 0x600a85f50006 0x42f9802d0ba1 0x1a1c2f94001800e 0x542f5800107c2)) (w 0x600d8077000e 0x8c00083290019 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2676202 : (runProg 5 (evenMask 217) (s2676202,get4 s2676202 0) p2676202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h36 h59 h63 h64 h92 h100 h110 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2676202 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1309 u28 28),(R u120 Z2793 120),Z4125⟩,⟨(R u12 Z471 12),Z1582,(R u121 Z3138 121),(R u12 Z471 12)⟩,⟨Z753,(R u57 Z2067 57),Z3578,Z753⟩,⟨(R u92 Z1017 92),(R u63 Z2392 63),Z3915,(R u92 Z1017 92)⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1369 92),(R u120 Z2898 120),(R u65 Z69 65)⟩,⟨(R u12 Z520 12),Z1732,(R u64 (R u63 Z3271 63) 64),(R u12 Z520 12)⟩,⟨Z807,(R (R Z2164 u110 110) u122 122),Z3665,Z807⟩,⟨(R u85 Z1104 85),(R (R Z2485 u110 110) u128 128),(R (R Z3969 u36 36) u100 100),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u92 (R Z1446 u76 76) 92),(R u121 Z2937 121),(R u65 Z129 65)⟩,⟨(R (R u12 Z588 12) u28 28),(R u101 Z1889 101),Z3408,(R (R u12 Z588 12) u28 28)⟩,⟨(R Z906 u17 17),Z2219,Z3756,(R Z906 u17 17)⟩,⟨(R u85 Z1167 85),Z2586,Z4034,(R u85 Z1167 85)⟩⟩,⟨⟨Z344,Z1533,(R u121 Z3028 121),Z344⟩,⟨Z671,(R u101 Z1985 101),Z3517,Z671⟩,⟨Z945,(R (R Z2273 u76 76) u100 100),Z3835,Z945⟩,⟨(R u120 Z1224 120),Z2647,Z4070,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1314 u28 28),Z2797,Z4139⟩,⟨(R u12 Z475 12),Z1591,(R (R Z3206 u122 122) u128 128),(R u12 Z475 12)⟩,⟨Z776,(R u57 Z2083 57),Z3615,Z776⟩,⟨(R u92 Z1029 92),Z2409,Z3945,(R u92 Z1029 92)⟩⟩,⟨⟨Z88,(R u92 Z1422 92),(R (R u120 Z2909 120) u128 128),Z88⟩,⟨Z531,(R (R Z1759 u97 97) u100 100),Z3319,Z531⟩,⟨Z817,Z2170,Z3707,Z817⟩,⟨(R u85 Z1109 85),(R u57 Z2490 57),Z3973,(R u85 Z1109 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1481 85),(R u121 Z2941 121),(R u12 Z155 12)⟩,⟨Z618,Z1905,Z3439,Z618⟩,⟨Z923,Z2223,Z3775,Z923⟩,⟨Z1187,Z2594,Z4041,Z1187⟩⟩,⟨⟨Z381,Z1541,(R u121 Z3041 121),Z381⟩,⟨Z700,(R u101 Z1999 101),Z3524,Z700⟩,⟨Z969,(R u101 Z2322 101),Z3858,Z969⟩,⟨Z1229,Z2662,(R (R Z4103 u36 36) u100 100),Z1229⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 Z1325 92),(R u63 Z2824 63),(R u1 Z39 1)⟩,⟨Z504,(R u64 Z1616 64),(R u64 (R u63 Z3221 63) 64),Z504⟩,⟨(R u12 Z782 12),Z2117,Z3635,(R u12 Z782 12)⟩,⟨(R u85 Z1066 85),Z2417,Z3951,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z101 1),(R u92 Z1429 92),(R u57 Z2918 57),(R u1 Z101 1)⟩,⟨Z555,Z1785,Z3327,Z555⟩,⟨Z883,(R Z2194 u59 59),Z3715,Z883⟩,⟨(R u21 Z1130 21),Z2545,Z4018,(R u21 Z1130 21)⟩⟩,⟨⟨Z290,Z1511,(R u57 Z2949 57),Z290⟩,⟨Z645,(R u101 Z1934 101),Z3488,Z645⟩,⟨Z929,(R u12 Z2233 12),Z3784,Z929⟩,⟨(R u120 Z1215 120),Z2630,(R (R Z4053 u36 36) u100 100),(R u120 Z1215 120)⟩⟩,⟨⟨Z429,Z1546,(R u92 Z3088 92),Z429⟩,⟨(R Z721 u110 110),(R u120 Z2045 120),Z3564,(R Z721 u110 110)⟩,⟨Z989,Z2340,Z3864,Z989⟩,⟨(R u57 Z1245 57),(R u120 Z2680 120),(R (R Z4107 u36 36) u100 100),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1363 u28 28) u59 59),(R u120 Z2842 120),(R u65 Z65 65)⟩,⟨(R u12 Z515 12),(R u92 Z1644 92),(R u64 (R u63 Z3265 63) 64),(R u12 Z515 12)⟩,⟨(R u12 Z789 12),Z2139,Z3644,(R u12 Z789 12)⟩,⟨(R u21 Z1078 21),Z2439,Z3963,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1438 92),(R u57 Z2928 57),(R u65 Z116 65)⟩,⟨(R Z562 u76 76),Z1811,Z3339,(R Z562 u76 76)⟩,⟨Z898,Z2205,Z3724,Z898⟩,⟨(R u21 Z1144 21),Z2563,Z4025,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z323 u5 5),Z1517,(R u57 Z2954 57),(R Z323 u5 5)⟩,⟨Z660,Z1958,Z3508,Z660⟩,⟨Z936,Z2252,Z3820,Z936⟩,⟨Z1219,Z2642,Z4063,Z1219⟩⟩,⟨⟨(R u65 Z449 65),(R u63 Z1566 63),(R u57 Z3111 57),(R u65 Z449 65)⟩,⟨Z747,Z2052,Z3570,Z747⟩,⟨(R Z1011 u28 28),Z2353,Z3881,(R Z1011 u28 28)⟩,⟨(R u121 Z1274 121),Z2753,Z4115,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1310 u28 28),(R u120 Z2794 120),Z4130⟩,⟨(R u12 Z472 12),Z1584,(R (R Z3155 u117 117) u127 127),(R u12 Z472 12)⟩,⟨Z773,(R u57 Z2070 57),Z3579,Z773⟩,⟨(R u92 Z1020 92),(R u63 Z2394 63),Z3940,(R u92 Z1020 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1375 92),(R u120 Z2901 120),(R u65 Z70 65)⟩,⟨(R u12 Z521 12),(R (R Z1734 u33 33) u36 36),(R u64 (R u63 Z3274 63) 64),(R u12 Z521 12)⟩,⟨Z811,(R (R Z2166 u110 110) u122 122),Z3666,Z811⟩,⟨(R u85 Z1106 85),(R Z2486 u128 128),Z3970,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1449 21),(R u121 Z2938 121),(R u65 Z130 65)⟩,⟨(R (R u12 Z589 12) u28 28),(R u101 Z1891 101),Z3432,(R (R u12 Z589 12) u28 28)⟩,⟨(R Z908 u17 17),Z2220,Z3762,(R Z908 u17 17)⟩,⟨(R u85 Z1171 85),(R Z2588 u122 122),Z4035,(R u85 Z1171 85)⟩⟩,⟨⟨Z346,Z1536,(R u121 Z3029 121),Z346⟩,⟨Z687,(R u101 Z1986 101),Z3519,Z687⟩,⟨Z946,(R u37 Z2278 37),Z3840,Z946⟩,⟨Z1225,Z2649,Z4071,Z1225⟩⟩⟩,⟨⟨⟨Z35,(R u92 Z1315 92),Z2799,Z4165⟩,⟨Z476,Z1596,(R (R (R Z3207 u110 110) u122 122) u128 128),Z476⟩,⟨Z777,(R u121 Z2093 121),Z3616,Z777⟩,⟨Z1038,Z2412,Z3946,Z1038⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1424 92),(R (R u120 Z2910 120) u128 128),(R u1 Z90 1)⟩,⟨Z532,(R (R Z1760 u97 97) u100 100),Z3321,Z532⟩,⟨Z819,Z2188,Z3708,Z819⟩,⟨(R u85 Z1111 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3974,(R u85 Z1111 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1484 85),(R u121 Z2943 121),(R u12 Z158 12)⟩,⟨Z619,(R u37 Z1910 37),Z3449,Z619⟩,⟨Z924,Z2226,Z3776,Z924⟩,⟨Z1193,Z2610,Z4042,Z1193⟩⟩,⟨⟨Z402,Z1542,(R Z3050 u127 127),Z402⟩,⟨Z709,(R u101 Z2000 101),Z3525,Z709⟩,⟨Z971,(R Z2325 u110 110),Z3859,Z971⟩,⟨Z1235,(R u120 Z2674 120),(R (R Z4104 u36 36) u100 100),Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u92 Z1326 92),(R (R Z2829 u53 53) u56 56),(R u1 Z43 1)⟩,⟨Z505,(R u64 Z1626 64),(R u63 Z3227 63),Z505⟩,⟨(R u12 Z783 12),Z2122,Z3637,(R u12 Z783 12)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2421,Z3953,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1431 92),(R u57 Z2924 57),(R u1 Z102 1)⟩,⟨Z557,(R (R Z1787 u33 33) u36 36),Z3328,Z557⟩,⟨Z894,(R Z2195 u59 59),Z3716,Z894⟩,⟨(R u21 Z1131 21),Z2551,Z4019,(R u21 Z1131 21)⟩⟩,⟨⟨Z291,Z1512,(R u57 Z2950 57),Z291⟩,⟨Z647,(R u101 Z1937 101),Z3496,Z647⟩,⟨(R Z930 u81 81),(R u12 Z2236 12),Z3789,(R Z930 u81 81)⟩,⟨Z1216,Z2636,Z4056,Z1216⟩⟩,⟨⟨(R u65 Z437 65),Z1547,(R (R Z3099 u122 122) u128 128),(R u65 Z437 65)⟩,⟨(R Z722 u110 110),Z2046,Z3566,(R Z722 u110 110)⟩,⟨Z992,Z2342,Z3866,Z992⟩,⟨(R u57 Z1248 57),(R u120 Z2684 120),(R (R Z4111 u36 36) u100 100),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1364 u28 28) u59 59),(R (R Z2858 u117 117) u127 127),(R u65 Z66 65)⟩,⟨(R u12 Z516 12),(R Z1656 u128 128),(R u64 (R u63 Z3267 63) 64),(R u12 Z516 12)⟩,⟨(R u12 Z790 12),Z2140,Z3645,(R u12 Z790 12)⟩,⟨(R u21 Z1080 21),Z2457,Z3964,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 (R Z1441 u76 76) 92),(R (R u57 Z2929 57) u59 59),(R u65 Z118 65)⟩,⟨(R u12 Z567 12),(R (R Z1813 u97 97) u100 100),Z3341,(R u12 Z567 12)⟩,⟨Z899,Z2211,Z3742,Z899⟩,⟨(R u21 Z1145 21),Z2565,Z4026,(R u21 Z1145 21)⟩⟩,⟨⟨Z332,Z1519,(R u57 Z2955 57),Z332⟩,⟨Z663,(R u37 Z1969 37),Z3509,Z663⟩,⟨Z941,Z2255,Z3823,Z941⟩,⟨(R u120 Z1221 120),Z2643,(R (R Z4067 u36 36) u100 100),(R u120 Z1221 120)⟩⟩,⟨⟨Z459,(R u63 Z1571 63),(R u57 Z3112 57),Z459⟩,⟨Z749,(R u120 Z2053 120),Z3572,Z749⟩,⟨(R Z1013 u28 28),Z2382,Z3886,(R Z1013 u28 28)⟩,⟨(R u121 Z1280 121),(R (R Z2777 u53 53) u56 56),Z4116,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1311 u28 28),(R u120 Z2795 120),Z4133⟩,⟨(R u12 Z473 12),Z1585,Z3158,(R u12 Z473 12)⟩,⟨Z774,(R u57 Z2074 57),Z3602,Z774⟩,⟨(R u92 Z1023 92),(R u63 Z2399 63),Z3943,(R u92 Z1023 92)⟩⟩,⟨⟨(R u65 Z71 65),Z1393,(R (R u120 Z2906 120) u128 128),(R u65 Z71 65)⟩,⟨(R u12 Z522 12),(R (R Z1735 u33 33) u36 36),Z3317,(R u12 Z522 12)⟩,⟨Z812,(R (R Z2168 u110 110) u122 122),Z3668,Z812⟩,⟨(R u85 Z1107 85),(R (R Z2487 u110 110) u128 128),Z3971,(R u85 Z1107 85)⟩⟩,⟨⟨Z141,(R u21 Z1452 21),(R u121 Z2939 121),Z141⟩,⟨(R (R u12 Z590 12) u28 28),(R u101 Z1895 101),Z3433,(R (R u12 Z590 12) u28 28)⟩,⟨Z920,Z2221,Z3763,Z920⟩,⟨Z1180,(R Z2589 u122 122),(R (R Z4038 u36 36) u100 100),Z1180⟩⟩,⟨⟨(R Z349 u69 69),Z1538,(R u121 Z3039 121),(R Z349 u69 69)⟩,⟨Z692,(R u101 Z1987 101),Z3521,Z692⟩,⟨Z956,(R u37 Z2284 37),Z3841,Z956⟩,⟨(R u120 Z1226 120),Z2651,Z4076,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 Z1316 92),(R Z2804 u117 117),(R u1 Z37 1)⟩,⟨Z478,Z1606,(R (R (R Z3210 u110 110) u122 122) u128 128),Z478⟩,⟨(R u12 Z778 12),(R u121 Z2096 121),Z3618,(R u12 Z778 12)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2413,(R (R Z3949 u36 36) u100 100),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z91 1),(R u92 Z1425 92),(R (R u120 Z2911 120) u128 128),(R u1 Z91 1)⟩,⟨Z550,(R (R Z1761 u97 97) u100 100),Z3322,Z550⟩,⟨Z823,(R Z2191 u59 59),Z3712,Z823⟩,⟨(R u85 Z1112 85),(R u121 Z2516 121),Z3978,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1500,(R (R u121 Z2945 121) u122 122),(R Z164 u36 36)⟩,⟨Z621,(R u37 Z1911 37),Z3456,Z621⟩,⟨Z925,(R u12 Z2227 12),Z3780,Z925⟩,⟨(R Z1206 u56 56),(R Z2616 u59 59),Z4048,(R Z1206 u56 56)⟩⟩,⟨⟨Z404,Z1544,Z3052,Z404⟩,⟨Z711,Z2009,Z3545,Z711⟩,⟨Z980,Z2335,Z3861,Z980⟩,⟨(R u57 Z1239 57),Z2675,(R (R Z4105 u36 36) u100 100),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1339 u122 122),(R u120 Z2838 120),(R u1 Z44 1)⟩,⟨(R Z508 u76 76),(R Z1627 u28 28),(R u63 Z3231 63),(R Z508 u76 76)⟩,⟨(R u12 Z784 12),Z2135,Z3639,(R u12 Z784 12)⟩,⟨Z1076,Z2426,Z3954,Z1076⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1433 92),(R u57 Z2926 57),(R u1 Z103 1)⟩,⟨Z558,(R (R Z1788 u33 33) u36 36),Z3331,Z558⟩,⟨Z896,Z2198,Z3718,Z896⟩,⟨(R u21 Z1133 21),Z2557,(R (R Z4022 u36 36) u100 100),(R u21 Z1133 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1513,(R u57 Z2952 57),(R Z296 u69 69)⟩,⟨Z648,(R u101 Z1938 101),Z3500,Z648⟩,⟨(R Z931 u81 81),(R u12 Z2239 12),Z3810,(R Z931 u81 81)⟩,⟨(R u120 Z1217 120),Z2639,Z4057,(R u120 Z1217 120)⟩⟩,⟨⟨(R u65 Z440 65),Z1553,Z3105,(R u65 Z440 65)⟩,⟨(R Z723 u110 110),(R u120 Z2047 120),Z3568,(R Z723 u110 110)⟩,⟨Z999,Z2346,Z3868,Z999⟩,⟨(R u57 Z1251 57),(R u120 Z2686 120),(R (R Z4112 u36 36) u100 100),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1365 u28 28) u59 59),(R u120 Z2888 120),(R u65 Z67 65)⟩,⟨(R u12 Z518 12),Z1712,(R u64 (R u63 Z3268 63) 64),(R u12 Z518 12)⟩,⟨(R u12 Z795 12),Z2141,Z3651,(R u12 Z795 12)⟩,⟨(R u21 Z1081 21),(R (R Z2482 u110 110) u128 128),Z3965,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u92 (R Z1444 u76 76) 92),(R u121 Z2935 121),(R u65 Z126 65)⟩,⟨(R u12 Z570 12),(R (R Z1814 u97 97) u100 100),Z3359,(R u12 Z570 12)⟩,⟨Z901,Z2217,Z3746,Z901⟩,⟨(R u85 Z1156 85),Z2567,Z4027,(R u85 Z1156 85)⟩⟩,⟨⟨Z334,Z1524,(R u57 Z2956 57),Z334⟩,⟨(R Z665 u69 69),(R u37 Z1970 37),Z3512,(R Z665 u69 69)⟩,⟨Z943,Z2261,Z3830,Z943⟩,⟨Z1222,Z2644,Z4068,Z1222⟩⟩,⟨⟨(R u12 Z462 12),(R u63 Z1572 63),(R u57 Z3124 57),(R u12 Z462 12)⟩,⟨Z751,(R u120 Z2057 120),Z3574,Z751⟩,⟨(R Z1014 u28 28),(R u63 Z2388 63),Z3903,(R Z1014 u28 28)⟩,⟨(R Z1282 u81 81),(R u120 Z2790 120),Z4121,(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1312 u28 28),Z2796,Z4138⟩,⟨(R u12 Z474 12),Z1587,(R (R (R Z3205 u110 110) u122 122) u128 128),(R u12 Z474 12)⟩,⟨Z775,(R u57 Z2080 57),Z3613,Z775⟩,⟨(R u92 Z1026 92),(R u63 Z2401 63),Z3944,(R u92 Z1026 92)⟩⟩,⟨⟨Z87,(R u92 Z1421 92),(R (R u120 Z2907 120) u128 128),Z87⟩,⟨Z528,Z1755,Z3318,Z528⟩,⟨Z813,(R (R Z2169 u110 110) u122 122),Z3670,Z813⟩,⟨(R u85 Z1108 85),Z2488,Z3972,(R u85 Z1108 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u21 Z1461 21),(R u121 Z2940 121),(R u12 Z149 12)⟩,⟨(R (R u12 Z591 12) u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3437,(R (R u12 Z591 12) u28 28)⟩,⟨Z922,Z2222,Z3774,Z922⟩,⟨Z1182,(R Z2592 u122 122),Z4040,Z1182⟩⟩,⟨⟨(R Z352 u69 69),Z1539,(R u121 Z3040 121),(R Z352 u69 69)⟩,⟨Z698,(R u101 Z1988 101),Z3522,Z698⟩,⟨(R Z959 u17 17),(R u37 Z2287 37),Z3854,(R Z959 u17 17)⟩,⟨(R u120 Z1228 120),Z2656,Z4077,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 Z1317 92),(R u63 Z2823 63),(R u1 Z38 1)⟩,⟨Z495,Z1609,(R u64 (R u63 Z3214 63) 64),Z495⟩,⟨Z781,(R u121 Z2102 121),Z3632,Z781⟩,⟨(R u85 Z1060 85),Z2415,Z3950,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u92 Z1427 92),(R u57 Z2917 57),(R u1 Z92 1)⟩,⟨Z554,Z1765,Z3325,Z554⟩,⟨(R Z824 u76 76),(R Z2193 u59 59),Z3713,(R Z824 u76 76)⟩,⟨Z1129,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3979,Z1129⟩⟩,⟨⟨Z261,Z1506,(R u57 Z2948 57),Z261⟩,⟨(R Z642 u5 5),(R u37 Z1913 37),Z3465,(R Z642 u5 5)⟩,⟨Z927,(R u12 Z2230 12),Z3783,Z927⟩,⟨Z1213,(R Z2618 u59 59),Z4050,Z1213⟩⟩,⟨⟨(R u1 Z408 1),Z1545,(R (R Z3076 u28 28) u59 59),(R u1 Z408 1)⟩,⟨(R Z720 u110 110),Z2011,Z3563,(R Z720 u110 110)⟩,⟨(R Z983 u81 81),Z2336,Z3863,(R Z983 u81 81)⟩,⟨(R u57 Z1242 57),(R u120 Z2678 120),(R (R Z4106 u36 36) u100 100),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1341,(R u120 Z2839 120),(R u1 Z45 1)⟩,⟨Z512,(R u92 Z1633 92),(R u63 (R Z3237 u59 59) 63),Z512⟩,⟨(R u12 Z788 12),Z2138,Z3641,(R u12 Z788 12)⟩,⟨(R u21 Z1077 21),Z2435,Z3959,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1435 92),(R u57 Z2927 57),(R u1 Z104 1)⟩,⟨(R Z559 u76 76),Z1808,Z3337,(R Z559 u76 76)⟩,⟨Z897,Z2201,Z3722,Z897⟩,⟨(R u21 Z1140 21),Z2562,Z4024,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1514,(R u57 Z2953 57),(R Z298 u69 69)⟩,⟨Z657,(R Z1957 u110 110),Z3505,Z657⟩,⟨(R Z932 u81 81),Z2250,Z3817,(R Z932 u81 81)⟩,⟨(R u120 Z1218 120),Z2641,Z4058,(R u120 Z1218 120)⟩⟩,⟨⟨(R u65 Z443 65),(R u63 Z1560 63),(R u63 (R u57 Z3106 57) 63),(R u65 Z443 65)⟩,⟨Z724,(R u120 Z2051 120),Z3569,Z724⟩,⟨Z1005,Z2347,Z3875,Z1005⟩,⟨(R u121 Z1265 121),(R u120 Z2691 120),Z4114,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1366 u28 28) u59 59),(R u120 Z2897 120),(R u65 Z68 65)⟩,⟨(R u12 Z519 12),Z1729,(R u64 (R u63 Z3270 63) 64),(R u12 Z519 12)⟩,⟨Z806,Z2143,Z3661,Z806⟩,⟨(R u21 Z1085 21),(R (R Z2484 u110 110) u128 128),Z3966,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R Z1445 u76 76) 92),(R u121 Z2936 121),(R u65 Z127 65)⟩,⟨(R (R u12 Z586 12) u28 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3384,(R (R u12 Z586 12) u28 28)⟩,⟨Z903,Z2218,Z3749,Z903⟩,⟨(R u85 Z1166 85),Z2583,Z4032,(R u85 Z1166 85)⟩⟩,⟨⟨Z335,Z1530,(R u121 Z3027 121),Z335⟩,⟨(R Z670 u69 69),(R u37 Z1971 37),Z3515,(R Z670 u69 69)⟩,⟨Z944,(R (R Z2271 u76 76) u100 100),Z3833,Z944⟩,⟨(R u120 Z1223 120),Z2645,Z4069,(R u120 Z1223 120)⟩⟩,⟨⟨(R u12 Z463 12),Z1580,(R u121 Z3137 121),(R u12 Z463 12)⟩,⟨Z752,(R Z2059 u100 100),Z3577,Z752⟩,⟨(R Z1015 u28 28),(R u63 Z2390 63),(R (R Z3906 u36 36) u100 100),(R Z1015 u28 28)⟩,⟨Z1288,(R u120 Z2791 120),Z4122,Z1288⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2676202 ok2676202)
