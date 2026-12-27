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
private def s2666092 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4228341815) (lf 3293533) (lf 9518817198302440767492)) (node (lf 3691175955) (lf 15101206733) (lf 1835171) (lf 3691175955)) (node (lf 56628540137479) (lf 1908841) (lf 15302557796) (lf 56628540137479)) (node (lf 11363716799950764785700) (lf 16980599003) (lf 11363716799950764785700) (lf 11363716799950764785700))) (node (node (lf 13221666949) (lf 869299194305052832) (lf 3539315) (lf 13221666949)) (node (lf 981886983818403986) (lf 1108007568553951382) (lf 16644374568) (lf 981886983818403986)) (node (lf 1532079) (lf 1958123) (lf 1925344) (lf 1532079)) (node (lf 16711606453) (lf 3227907) (lf 16711606453) (lf 16711606453))) (node (node (lf 15944059559941) (lf 1026937276495052932) (lf 86871887822876) (lf 15944059559941)) (node (lf 4362346527) (lf 123710025195679) (lf 14228570166) (lf 4362346527)) (node (lf 7449485359) (lf 16040714415) (lf 7449485359) (lf 7449485359)) (node (lf 12819341499) (lf 3490077) (lf 12819341499) (lf 12819341499))) (node (node (lf 10403094675) (lf 15906513101) (lf 15033679902) (lf 10403094675)) (node (lf 1368227) (lf 8634112179769926238370) (lf 1736771) (lf 1368227)) (node (lf 11879686313) (lf 2056403) (lf 11879686313) (lf 11879686313)) (node (lf 68723570810909) (lf 3375413) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 1204359) (lf 106115691405495) (lf 3391845) (lf 1204359)) (node (lf 118208171532435) (lf 14430150867) (lf 2031651) (lf 118208171532435)) (node (lf 6715398561535624495238) (lf 7047258153) (lf 2031828) (lf 6715398561535624495238)) (node (lf 12685058213) (lf 8389501021) (lf 12685058213) (lf 12685058213))) (node (node (lf 79187223900077411688054791) (lf 811075) (lf 3219847) (lf 79187223900077411688054791)) (node (lf 85837127663781805736280084) (lf 16846151899) (lf 12080144436) (lf 85837127663781805736280084)) (node (lf 4094042157) (lf 68726792429645) (lf 16644866148) (lf 4094042157)) (node (lf 12953493673) (lf 3457285) (lf 12953493673) (lf 12953493673))) (node (node (lf 17043571204103) (lf 127008023044231) (lf 10469531676) (lf 17043571204103)) (node (lf 106113677910173) (lf 122610245099679) (lf 16644489270) (lf 106113677910173)) (node (lf 16040452239) (lf 130857723298000) (lf 16040452239) (lf 16040452239)) (node (lf 16845856923) (lf 3178789) (lf 16845856923) (lf 16845856923))) (node (node (lf 1946329107) (lf 14027448519) (lf 11275624488) (lf 1946329107)) (node (lf 29140078370853) (lf 107598678058756990325784612) (lf 1835075) (lf 29140078370853)) (node (lf 12953460905) (lf 8389566565) (lf 12953460905) (lf 12953460905)) (node (lf 139100906021021) (lf 3522869) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 1597587) (lf 106115691307167) (lf 3408231) (lf 1597587)) (node (lf 118209782145159) (lf 14430134419) (lf 100066832859176) (lf 118209782145159)) (node (lf 10920940892388331929608) (lf 16712016101) (lf 15436791910) (lf 10920940892388331929608)) (node (lf 1499191) (lf 139105000063164) (lf 1499191) (lf 1499191))) (node (node (lf 13355835527) (lf 1859779) (lf 3383707) (lf 13355835527)) (node (lf 17044242358287) (lf 68725718605853) (lf 15033860148) (lf 17044242358287)) (node (lf 12685025453) (lf 15906676909) (lf 138553901154406) (lf 12685025453)) (node (lf 105565331554472) (lf 3490055) (lf 105565331554472) (lf 105565331554472))) (node (node (lf 96217938927759) (lf 12175328519692063703106) (lf 16644276252) (lf 96217938927759)) (node (lf 123705863938193) (lf 15101313232) (lf 14228652096) (lf 123705863938193)) (node (lf 35737416605737) (lf 958515) (lf 35737416605737) (lf 35737416605737)) (node (lf 33539064504349) (lf 3424553) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 117108525670547) (lf 14966972615) (lf 12885426211) (lf 117108525670547)) (node (lf 88255274378863047984037892) (lf 1062975421309026468) (lf 15436636262) (lf 88255274378863047984037892)) (node (lf 3691421747) (lf 16712130775) (lf 3691421747) (lf 3691421747)) (node (lf 139100905971885) (lf 3506487) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 4630683653) (lf 11806208975238779502624) (lf 3309933) (lf 4630683653)) (node (lf 50029859676187) (lf 117112082825364) (lf 14228455464) (lf 50029859676187)) (node (lf 10994736881380318609442) (lf 1925227) (lf 16913186940) (lf 10994736881380318609442)) (node (lf 1396149973036613654) (lf 1024065) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 2751602697) (lf 125908377247941) (lf 14228258832) (lf 2751602697)) (node (lf 1318945) (lf 1826911) (lf 16644472884) (lf 1318945)) (node (lf 15906349229) (lf 139104127590605) (lf 16913465468) (lf 15906349229)) (node (lf 136352328220840) (lf 3424537) (lf 136352328220840) (lf 136352328220840))) (node (node (lf 82209907429036952849072136) (lf 1794243) (lf 105563719991326) (lf 82209907429036952849072136)) (node (lf 303139) (lf 123709957996704) (lf 126456722931776) (lf 303139)) (node (lf 11879702697) (lf 2023651) (lf 11879702697) (lf 11879702697)) (node (lf 35738221977629) (lf 3244331) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 117110136283269) (lf 5436448785) (lf 1736739) (lf 117110136283269)) (node (lf 6641602578041397330052) (lf 13208337187768711561254) (lf 16912449603) (lf 6641602578041397330052)) (node (lf 6863008549520194945170) (lf 16712122600) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1564735) (lf 3195211) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 1106053) (lf 4228309039) (lf 3318163) (lf 1106053)) (node (lf 2080563207) (lf 123709085556881) (lf 15301640227) (lf 2080563207)) (node (lf 88859811120685952352403462) (lf 7047274597) (lf 15436775526) (lf 88859811120685952352403462)) (node (lf 11363716799950764785684) (lf 16980598971) (lf 11363716799950764785684) (lf 11363716799950764785684))) (node (node (lf 13221798021) (lf 1597507) (lf 3252619) (lf 13221798021)) (node (lf 981886983952621714) (lf 1108003719927611542) (lf 138549740404776) (lf 981886983952621714)) (node (lf 1532067) (lf 1925347) (lf 2031840) (lf 1532067)) (node (lf 12953510057) (lf 3252619) (lf 12953510057) (lf 12953510057))) (node (node (lf 24740957921293) (lf 1630279) (lf 92369446043676) (lf 24740957921293)) (node (lf 2214830097) (lf 123710025162959) (lf 14362787894) (lf 2214830097)) (node (lf 7449600047) (lf 1076488969238724782) (lf 7449600047) (lf 7449600047)) (node (lf 12685107355) (lf 3359007) (lf 12685107355) (lf 12685107355))) (node (node (lf 10403111059) (lf 15906480325) (lf 16644292638) (lf 10403111059)) (node (lf 1466531) (lf 1876069) (lf 1736899) (lf 1466531)) (node (lf 106114751766673) (lf 2056371) (lf 106114751766673) (lf 106114751766673)) (node (lf 68723570745373) (lf 3391797) (lf 68723570745373) (lf 68723570745373)))) (node (node (node (lf 1335431) (lf 106115691405471) (lf 3457381) (lf 1335431)) (node (lf 118209782145171) (lf 14698586323) (lf 2031779) (lf 118209782145171)) (node (lf 1384489) (lf 15638257893) (lf 16913170556) (lf 1384489)) (node (lf 12685058197) (lf 8389369917) (lf 12685058197) (lf 12685058197))) (node (node (lf 10134560903) (lf 1614019) (lf 3391869) (lf 10134560903)) (node (lf 85837127663781805736230924) (lf 14967070875) (lf 13087703092) (lf 85837127663781805736230924)) (node (lf 7315267629) (lf 13429720636300764741676) (lf 138553766936676) (lf 7315267629)) (node (lf 16711688373) (lf 3514795) (lf 16711688373) (lf 16711688373))) (node (node (lf 25840603766799) (lf 1035941177349128326) (lf 14228357148) (lf 25840603766799)) (node (lf 123705863954589) (lf 122609976598687) (lf 138550679928886) (lf 123705863954589)) (node (lf 1450033) (lf 130857723297968) (lf 1450033) (lf 1450033)) (node (lf 1548349) (lf 3211559) (lf 1548349) (lf 1548349))) (node (node (lf 1946329093) (lf 14966989007) (lf 12080021539) (lf 1946329093)) (node (lf 29139809902597) (lf 130307497435301) (lf 1835203) (lf 29139809902597)) (node (lf 11879653521) (lf 8389566517) (lf 11879653521) (lf 11879653521)) (node (lf 139101174472885) (lf 3359031) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 873787397950718084) (lf 105015642808479) (lf 3457383) (lf 873787397950718084)) (node (lf 1261025489326342152) (lf 14295908548) (lf 105564391079976) (lf 1261025489326342152)) (node (lf 10920940892388331913224) (lf 15638241449) (lf 1753195) (lf 10920940892388331913224)) (node (lf 1396149973036711974) (lf 16980590780) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 11208417415) (lf 1613893) (lf 86871082516496) (lf 11208417415)) (node (lf 86441664369572614550798358) (lf 68725718491165) (lf 125356405981236) (lf 86441664369572614550798358)) (node (lf 12684992677) (lf 16980484301) (lf 2031723) (lf 12684992677)) (node (lf 136352328237236) (lf 3457297) (lf 136352328237236) (lf 136352328237236))) (node (node (lf 927837190414786694) (lf 1695949) (lf 138548935098396) (lf 927837190414786694)) (node (lf 123708011454621) (lf 123709957996704) (lf 14362869824) (lf 123708011454621)) (node (lf 26941055115281) (lf 811059) (lf 26941055115281) (lf 26941055115281)) (node (lf 68723570860085) (lf 3457321) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 117110136283283) (lf 16040714439) (lf 12886237248) (lf 117110136283283)) (node (lf 88255274414894044026257412) (lf 1062977070777794724) (lf 1925187) (lf 88255274414894044026257412)) (node (lf 3959857203) (lf 16712130743) (lf 3959857203) (lf 3959857203)) (node (lf 139100905971869) (lf 3522871) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 78582687194285503361908741) (lf 12953575601) (lf 3211631) (lf 78582687194285503361908741)) (node (lf 120409073901723) (lf 14295793812) (lf 14362673192) (lf 120409073901723)) (node (lf 1433773) (lf 893035) (lf 15302656100) (lf 1433773)) (node (lf 9076653868811560468630) (lf 3162371) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 2751602697) (lf 125908377182341) (lf 14362476560) (lf 2751602697)) (node (lf 2214846493) (lf 6376087583) (lf 138550545711156) (lf 2214846493)) (node (lf 1433647) (lf 139104127590573) (lf 1433647) (lf 1433647)) (node (lf 4228358203) (lf 3490073) (lf 4228358203) (lf 4228358203))) (node (node (lf 7674638247921714299016) (lf 1053962173398220994) (lf 10603749406) (lf 7674638247921714299016)) (node (lf 319523) (lf 15101198496) (lf 15772155968) (lf 319523)) (node (lf 106114751783057) (lf 2023635) (lf 106114751783057) (lf 106114751783057)) (node (lf 35738221912093) (lf 3309867) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 810733704834072708) (lf 15101206735) (lf 1736867) (lf 810733704834072708)) (node (lf 1368103) (lf 131407277777095) (lf 16913031292) (lf 1368103)) (node (lf 1482805) (lf 2056315) (lf 1482805) (lf 1482805)) (node (lf 35738356211743) (lf 3293515) (lf 35738356211743) (lf 35738356211743))))) (node (node (node (node (lf 1335429) (lf 4228309023) (lf 3514795) (lf 1335429)) (node (lf 3691241495) (lf 14027432081) (lf 15436374118) (lf 3691241495)) (node (lf 100617059360903) (lf 57731273498665) (lf 1736811) (lf 100617059360903)) (node (lf 11363716796102272647188) (lf 1135045110511911098) (lf 11363716796102272647188) (lf 11363716796102272647188))) (node (node (lf 2617434119) (lf 581699) (lf 3449251) (lf 2617434119)) (node (lf 1286173) (lf 1108007568553853078) (lf 100067638165556) (lf 1286173)) (node (lf 1053944579064430754) (lf 2056427) (lf 16913268860) (lf 1053944579064430754)) (node (lf 16711688375) (lf 3293443) (lf 16711688375) (lf 16711688375))) (node (node (lf 42333143965709) (lf 6912794631) (lf 98966515908636) (lf 42333143965709)) (node (lf 4362346525) (lf 123710025162911) (lf 15033876534) (lf 4362346525)) (node (lf 11879702695) (lf 15906709713) (lf 11879702695) (lf 11879702695)) (node (lf 16845889723) (lf 3440927) (lf 16845889723) (lf 16845889723))) (node (node (lf 12013756563) (lf 13758931085) (lf 138549069316126) (lf 12013756563)) (node (lf 1859747) (lf 107598678076773038304280644) (lf 1753155) (lf 1859747)) (node (lf 12953460909) (lf 1859763) (lf 12953460909) (lf 12953460909)) (node (lf 139101174472891) (lf 3473717) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1597575) (lf 106115691372719) (lf 3539301) (lf 1597575)) (node (lf 118208171532423) (lf 14295916691) (lf 16912769148) (lf 118208171532423)) (node (lf 10920940892388331929636) (lf 16712016103) (lf 1835222) (lf 10920940892388331929636)) (node (lf 12148056213) (lf 114852565098911132447113276) (lf 12148056213) (lf 12148056213))) (node (node (lf 13355786375) (lf 1630403) (lf 3416479) (lf 13355786375)) (node (lf 103914654638229) (lf 14698569883) (lf 14228553780) (lf 103914654638229)) (node (lf 7315365933) (lf 16980484325) (lf 15772467302) (lf 7315365933)) (node (lf 16711590057) (lf 3547567) (lf 16711590057) (lf 16711590057))) (node (node (lf 43432789811215) (lf 4765294601) (lf 14362574876) (lf 43432789811215)) (node (lf 123705863954577) (lf 1008928926708908190) (lf 12885450816) (lf 123705863954577)) (node (lf 35737416622121) (lf 130857723101360) (lf 35737416622121) (lf 35737416622121)) (node (lf 35738222026805) (lf 3375401) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 3557007381) (lf 16040730831) (lf 12080930868) (lf 3557007381)) (node (lf 55528894308389) (lf 1062977070778040516) (lf 15301640259) (lf 55528894308389)) (node (lf 7084346957107568115856) (lf 7852564533) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 139101174472877) (lf 3408183) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 1089541) (lf 864796144299262110) (lf 3539303) (lf 1089541)) (node (lf 17044376608787) (lf 14295908500) (lf 11274838056) (lf 17044376608787)) (node (lf 11879653543) (lf 16712016041) (lf 1925334) (lf 11879653543)) (node (lf 1396149973036711958) (lf 16980476092) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 13355901063) (lf 6778626117) (lf 98965710602256) (lf 13355901063)) (node (lf 86441664369572614550765582) (lf 1567320846287716380) (lf 126455917625396) (lf 86441664369572614550765582)) (node (lf 15906218149) (lf 16980484269) (lf 2031851) (lf 15906218149)) (node (lf 136351657132200) (lf 3375385) (lf 136351657132200) (lf 136351657132200))) (node (node (lf 927837191354310790) (lf 1794253) (lf 92369580261406) (lf 927837191354310790)) (node (lf 123708011454609) (lf 15101313184) (lf 15033958464) (lf 123708011454609)) (node (lf 35737416572945) (lf 13651140117477859147826) (lf 35737416572945) (lf 35737416572945)) (node (lf 68723570860061) (lf 3522857) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 117108525670533) (lf 14966972559) (lf 1335363) (lf 117108525670533)) (node (lf 125905692598437) (lf 1892455) (lf 2031683) (lf 125905692598437)) (node (lf 3959873587) (lf 16577781975) (lf 3959873587) (lf 3959873587)) (node (lf 139100905906333) (lf 3391803) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 13221568645) (lf 12953559217) (lf 3482023) (lf 13221568645)) (node (lf 120409073868947) (lf 1108007568553951430) (lf 15033761832) (lf 120409073868947)) (node (lf 1532077) (lf 909419) (lf 15436873830) (lf 1532077)) (node (lf 12953510069) (lf 3187075) (lf 12953510069) (lf 12953510069))) (node (node (lf 335881) (lf 954875284410613892) (lf 16644177936) (lf 335881)) (node (lf 18144022470673) (lf 6375989279) (lf 105565330604086) (lf 18144022470673)) (node (lf 3288719399) (lf 13503516619794991923246) (lf 3288719399) (lf 3288719399)) (node (lf 4094124083) (lf 3391773) (lf 4094124083) (lf 4094124083))) (node (node (lf 1543675923) (lf 100344827939109294114897932) (lf 14228373534) (lf 1543675923)) (node (lf 417827) (lf 6913040483) (lf 16644571200) (lf 417827)) (node (lf 12953460911) (lf 2023603) (lf 12953460911) (lf 12953460911)) (node (lf 33538661785629) (lf 3326251) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 1237015) (lf 123709085573265) (lf 1753123) (lf 1237015)) (node (lf 30239724216359) (lf 9076870068535266394310) (lf 1753300) (lf 30239724216359)) (node (lf 33538661720085) (lf 1024123) (lf 33538661720085) (lf 33538661720085)) (node (lf 4362592311) (lf 3342667) (lf 4362592311) (lf 4362592311))))) (node (node (node (node (lf 1597573) (lf 4228243487) (lf 3375461) (lf 1597573)) (node (lf 3691175943) (lf 15101206673) (lf 1925283) (lf 3691175943)) (node (lf 127005875364007) (lf 7047274537) (lf 1925332) (lf 127005875364007)) (node (lf 11363716799950764670996) (lf 2072701) (lf 11363716799950764670996) (lf 11363716799950764670996))) (node (node (lf 4764917767) (lf 680003) (lf 3187075) (lf 4764917767)) (node (lf 51131384569883) (lf 9076798001593970114710) (lf 105565196386356) (lf 51131384569883)) (node (lf 3288703013) (lf 1941613) (lf 15772450916) (lf 3288703013)) (node (lf 16711606441) (lf 3350935) (lf 16711606441) (lf 16711606441))) (node (node (lf 918828892453707908) (lf 127008023109831) (lf 105563585773596) (lf 918828892453707908)) (node (lf 4362346513) (lf 123710025097375) (lf 15772074038) (lf 4362346513)) (node (lf 11745419407) (lf 15906709681) (lf 11745419407) (lf 11745419407)) (node (lf 12550824091) (lf 3490079) (lf 12550824091) (lf 12550824091))) (node (node (lf 1220629) (lf 1062963875027648652) (lf 11274616867) (lf 1220629)) (node (lf 1351717) (lf 107598678076773038304280612) (lf 1753283) (lf 1351717)) (node (lf 11879686289) (lf 1126035161941164210) (lf 11879686289) (lf 11879686289)) (node (lf 139100906021045) (lf 3506485) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 1335443) (lf 106115691372703) (lf 3359079) (lf 1335443)) (node (lf 118209782210711) (lf 14698602707) (lf 98967321215016) (lf 118209782210711)) (node (lf 10920940888539839889416) (lf 15638257833) (lf 15302574180) (lf 10920940888539839889416)) (node (lf 846776247694688404) (lf 16980590828) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 11208351879) (lf 1728707) (lf 3359103) (lf 11208351879)) (node (lf 1302559) (lf 1126021967331868826) (lf 14362771508) (lf 1302559)) (node (lf 11879686309) (lf 15906676941) (lf 16644882534) (lf 11879686309)) (node (lf 16711688361) (lf 3383707) (lf 16711688361) (lf 16711688361))) (node (node (lf 96216999387271) (lf 745549) (lf 15033663516) (lf 96216999387271)) (node (lf 123708011454623) (lf 123710025113761) (lf 13087801408) (lf 123708011454623)) (node (lf 26941189333009) (lf 129757943038128) (lf 26941189333009) (lf 26941189333009)) (node (lf 35738222026781) (lf 3408169) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 3556941829) (lf 14027448463) (lf 12214255651) (lf 3556941829)) (node (lf 55528088969221) (lf 1062977070778040484) (lf 15435874371) (lf 55528088969221)) (node (lf 1466419) (lf 16712130791) (lf 1466419) (lf 1466419)) (node (lf 139101174472861) (lf 3473719) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 1409359877) (lf 1581121) (lf 3178861) (lf 1409359877)) (node (lf 32437673631771) (lf 117112082825364) (lf 13087604776) (lf 32437673631771)) (node (lf 11342766217) (lf 1117020816129425576) (lf 2031830) (lf 11342766217)) (node (lf 1396146124410372118) (lf 1720442135247568958) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 13356032135) (lf 6778560517) (lf 9664225296) (lf 13356032135)) (node (lf 8191210140627843072142) (lf 1567320846287601692) (lf 15772057652) (lf 8191210140627843072142)) (node (lf 12684992653) (lf 15906480301) (lf 16913358972) (lf 12684992653)) (node (lf 136352328237224) (lf 3408153) (lf 136352328237224) (lf 136352328237224))) (node (node (lf 44533509398541) (lf 1794255) (lf 98966650126366) (lf 44533509398541)) (node (lf 864779649745649808) (lf 123709957996704) (lf 125357211287616) (lf 864779649745649808)) (node (lf 11215908654132681342992) (lf 2056439) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 35738221977645) (lf 3162411) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 117110136348821) (lf 16040714383) (lf 1597603) (lf 117110136348821)) (node (lf 125906229469349) (lf 13208364209916567371814) (lf 2031811) (lf 125906229469349)) (node (lf 12550856883) (lf 16577650871) (lf 12550856883) (lf 12550856883)) (node (lf 7084401006900703232156) (lf 3440961) (lf 7084401006900703232156) (lf 7084401006900703232156)))) (node (node (node (lf 13221601413) (lf 12953559201) (lf 3473779) (lf 13221601413)) (node (lf 837756402579759250) (lf 999917328870719638) (lf 15771959336) (lf 837756402579759250)) (node (lf 1925293) (lf 1941739) (lf 1835115) (lf 1925293)) (node (lf 12282405033) (lf 3195139) (lf 12282405033) (lf 12282405033))) (node (node (lf 92368171745412) (lf 1026932878448541828) (lf 138548129792016) (lf 92368171745412)) (node (lf 2214846481) (lf 123710025195735) (lf 12214362166) (lf 2214846481)) (node (lf 4228259887) (lf 16040911055) (lf 4228259887) (lf 4228259887)) (node (lf 94905178124558541550665754) (lf 3440925) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 10134659219) (lf 14027432133) (lf 14362591262) (lf 10134659219)) (node (lf 1351843) (lf 15504023779) (lf 138551351017536) (lf 1351843)) (node (lf 11879702673) (lf 2056419) (lf 11879702673) (lf 11879702673)) (node (lf 68723570810925) (lf 3178801) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 2080563219) (lf 14027448465) (lf 1753251) (lf 2080563219)) (node (lf 56628540153895) (lf 9076870068535266394278) (lf 1835220) (lf 56628540153895)) (node (lf 11363464594523139899412) (lf 1007675) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 4362592287) (lf 3391821) (lf 4362592287) (lf 4362592287))))))
set_option maxRecDepth 65536 in
private def p2666092 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfaa204c42d0811 0x10b4215453b8862 0x80c07e81928857 0xf241ec80f10232) (w 0xe6c1d0839d0746 0x52402940f18002 0xd741b282fe8293 0xcb4010823e86bb)) (q (w 0xe041c78293052a 0xd8414a428b8516 0x10c42174365871e 0xa7c1ad82a4885f) (w 0xa960368182853f 0x14f6285832d0a01 0x119229fc357071d 0x150629284df019e))) (q (q (w 0x82e10582110249 0x13721dec42d0779 0x150e2918463019e 0xa821fcc42907f1) (w 0xfac0c94545858a 0x61c1a8817e87d7 0x61e196839482ff 0xfea1a8c3ab0781)) (q (w 0x46412883db0806 0xf060f583928757 0xe9e08c83a707b9 0xba21eec2890529) (w 0x7cc1c9435386a6 0x152621683e28a8f 0x13de24584f70025 0x103a2a5c3330729)))) (q (q (q (w 0xbe4203854d8862 0x15461c082ae8a9f 0x64a1edc3db0231 0x10b41e7455383fa) (w 0x10941fb43e387c6 0x17c00943d187a2 0xa4c14a82a10042 0x106a154c2890552)) (q (w 0xcf619e825107f2 0x41ec84230741 0x79c0f8812487ef 0xfe60b8818083cf) (w 0x49220dc1710325 0xba20f4c1e903ea 0x4220fac0ed0612 0x2084c145022a))) (q (q (w 0xfaa08ac3a30742 0xeb41ea4145875e 0xe8e1d683f28743 0x4621d6c3ad07d1) (w 0xf6408c43af87ee 0x5e6032817887ab 0x6621ecc33b05dd 0xe6c00043e9810a)) (q (w 0x69426f439b873a 0xfae10283e8873b 0xee21e9c41d07a5 0x38408443b9884a) (w 0x134c0d284c281c3 0x4e609c81f68213 0x43a1f9c0670529 0xa6a1fbc0ed0612))))) (q (q (q (q (w 0xf41fb44238476 0x155621883cc884b 0xd9a2abc2890541 0x14a0e4c1c9038e) (w 0x8cc14d4053828e 0x156601e8110828f 0xeae04b80990755 0x47608d811d0429)) (q (w 0xa722adc2c30539 0x13da2aec28f057e 0x1074209455f8116 0x158616282d88827) (w 0x158e13d82c305b1 0x103a2b2c2bf05a9 0x12c1d7440f8aaa 0x2d404b80950092))) (q (q (w 0x102a04ac0bd0166 0xcb41c8440b883a 0x2ac02183aa8aab 0x78c021c0bd0152) (w 0x2cc026804b0756 0x2f41df83c5016a 0x7060e082148757 0xbda10ac39909b9)) (q (w 0x79409242f785ba 0xb7c17e43bf83da 0xbc61af82f0878b 0x9dc0a44567871e) (w 0xbe01780528293 0xd0a029c3250709 0x8b412542778642 0x8c611882e08497)))) (q (q (q (w 0x8fa11ec22b0479 0x8ac120423f8456 0x3e606f80f88483 0x5e2170c37106f1) (w 0xc6c1954179838e 0x40e06d8102838f 0x7d2079c0d901e5 0x96414541f586da)) (q (w 0x96612c82a88517 0x2078c0d901e1 0xe7c00042a9874a 0x6e1d4801a8003) (w 0x462014c3b10051 0xfd40df411987ae 0xcae1fd8250837f 0x972128c3fd04a1))) (q (q (w 0x10841aa425d87fe 0xd5620f83548687 0x6fa1c2c4310785 0x10b412e41bf885a) (w 0xe7e20e83b284bb 0xeea00dc41d0035 0x10141e343a5880a 0xa620280288753)) (q (w 0x208cc4270231 0x100c20040018852 0xaa620182a88763 0x4a195c4030655) (w 0x8ac009422f845e 0x88e11180128457 0x4a116c22d0025 0x138c00943b3892e)))))) (q (q (q (q (q (w 0xf0e26780128777 0x4a1e3c4fb0025 0x13c400943d789ce 0xfee275801287eb) (w 0x96a009c4ab0025 0x11dc12d40118022 0x1e003825a87fb 0xff2006c00d04b5)) (q (w 0x394118425b890e 0x5e607181788463 0xeca111c4750445 0x11ec1dd43b388d2) (w 0xf0e23983c28777 0xf5a1e3c48d078d 0x12141fa43d788fe 0xfee24083fa87eb))) (q (q (w 0xa2a009c46d0025 0xd5c12c428b84aa 0x3b41a9818084b3 0xd4e1b685490812) (w 0x1c006801109ed 0x9e412e43fd8a6a 0xca41598235008a 0x97613d82d0846b)) (q (w 0x56e0b1815b0249 0xa8a0b1c0810229 0x3fc17b427986c2 0x11e13280468653) (w 0xb741ffc0ff05f1 0x100e03b82948803 0x58a202c0690551 0x2140ca4163810e)))) (q (q (q (w 0x107e048855e883b 0x55e0ab811907bd 0xbda013c02705f1 0x9a0a0c141027a) (w 0xb741724025804a 0xbde01e810e804f 0x63e0c783630725 0x71a083c1070335)) (q (w 0xf6a195c32b0832 0xf5a1efc14d02a2 0x14540088007001a 0xddc20f82a08833) (w 0x103e2078110883f 0x8fa210c0ff021d 0x5141e64427800e 0x8661e88218828b))) (q (q (w 0xbe21e8c1f30a95 0xc1416e80ff081e 0x10a61d28092881f 0x574092442d87e2) (w 0x1cc116416582ca 0x11b619182308863 0x117a239c291045d 0x98c11f4477810a)) (q (w 0x58c080819688f7 0x4061ed83d50552 0x7ee04281fb0331 0xbee17d82730495) (w 0x124a0e2c1c500a5 0xcb41c744878732 0xb7419382e4892f 0xa84138824a85cb))))) (q (q (q (q (w 0xdc414882a30957 0x133e14482a28523 0xa4a271c363071d 0x88c27083dd0042) (w 0xab41508063055a 0xa52156c3710556 0x1332010c2930042 0xffc24a44e78732)) (q (w 0xc04186831509de 0x8962098229044a 0xab627a82ad09c9 0xb52275c23b084d) (w 0x1c11144ef858a 0x13ee13d84f18022 0x9be16c826f016d 0xe4a16cc1ef0729))) (q (q (w 0xa0427d451583de 0xbae175829889f7 0x157e03080750445 0xa6c163826109d5) (w 0x32c2af82d505b6 0xe3c0e180a30142 0x13cc01083610726 0xab427084e90446)) (q (w 0x88e1d6840c8147 0x9c615082710545 0x1382275c3710541 0x5c420e455f87ba) (w 0x1842af84e4883b 0x8941aa40618146 0x89627984fa8147 0xde21aac39909f1)))) (q (q (q (w 0x139a27dc36f061a 0x1072273c4a90356 0xb1422d855f840a 0xdac1a183a309ca) (w 0xdf4114822702e2 0x894168434389ce 0x13d415684bf0686 0x186274806109f2)) (q (w 0xd614e80350541 0xdb41b3837b0145 0x100c254817902e2 0x13b411881c90142) (w 0x2425f8229044e 0xa241b880350556 0xc3418884f300c2 0xa2401a406189c2))) (q (q (w 0xea41f840a186e2 0x18603082e08147 0xa8a0bcc32d05dd 0x32c16a40338066) (w 0x6260c482ee8197 0x7261968333047d 0xe4a030c06109c9 0x7b41c941c38386)) (q (w 0x70e0e1809e844f 0x28e05980a30329 0x892030c06109e9 0xa3414a40b3801a) (w 0x89600684f0832b 0x2ce13d84f30165 0xb4a112c4f30449 0xafc2a84229858e))))))) (q (q (q (q (q (q (w 0xafc16182248463 0xa4c1b0838e844b 0x98612f8261051b 0xaae1b8831506f1) (w 0x85c27282ad8362 0x10b2169c4f502f6 0x6bc24a841d0072 0x11240368205010a)) (q (w 0x33c069843708b6 0x2e416984cd01aa 0xb4e25f84f505b6 0xa4c131839506a9) (w 0x13841ee82890316 0x12a40d584cd09ca 0x1392169c4f505a6 0xb4c1688225844a))) (q (q (w 0xa3c12c82ae85a7 0x18423a84e509c2 0x1394147803484b3 0x96616980b304b2) (w 0x1841ab835b055d 0x89416980b304b2 0x18627482d30502 0xc5a059c3410695)) (q (w 0x92c14e42258216 0xabe14782a084b3 0xb32169c3770335 0x441dd425584aa) (w 0xc5e283800d000e 0xa7c150824908e5 0x8c07c424986ea 0xbbc17681330687)))) (q (q (q (w 0xcb40c3838f06be 0x8c6147823086ab 0xbde06c80db05ed 0xb6a1bdc1a10911) (w 0x3742a943a9850e 0xf408783cd0a76 0x36406d83790602 0x119c1b8837b08de)) (q (w 0x11f40d58471035a 0x19c0a340db8912 0x9ae13582da828f 0xbde1f283d305ed) (w 0xdb417b83f30309 0xb8418083110906 0x36c23580d901ba 0x36623e84790512))) (q (q (w 0x11f406c82ab08cd 0x36e14483f281b3 0xd2c1a7826d04ed 0x9b6143856081bb) (w 0xd3a11ec0230479 0x122217bc3330502 0xa2427540d981b2 0x100e1b8854486f7)) (q (w 0xca2148c0090521 0xc441aa4329860a 0x3b41b682e886ab 0x1ac202441d85ba) (w 0xd84175440581b2 0x7cc1c98395031e 0x8c23d42eb80ee 0x63c1ca83610532))))) (q (q (q (q (w 0x63e03b81f30a8e 0x6ec02e8025075d 0x4340c28181027e 0xe841d6841b032e) (w 0x36407f81710746 0x4340948180827f 0x5c41d083ad027e 0x514086412981fe)) (q (w 0x3fc18281410286 0x174154413f8652 0xba40cb8019004a 0x1524204853b030a) (w 0x5c41b683cf079a 0x3b416e819100c2 0x6606c80ff060a 0xeb409480170309))) (q (q (w 0x5e0c8806102e2 0x5c206824d05d1 0xf6c00c810f002f 0x3fc18282f906da) (w 0x3b40b8813f05ba 0x9606c8329063a 0xca418e836d002d 0x3fc18282f9021e)) (q (w 0x98c1ca401785ba 0x1e40c5823f00bb 0x134c14482950526 0x134a094c31109a2) (w 0xba2094c12905c2 0x5061b681850446 0x50e0dd81bd0325 0x3ca0a2c0790861)))) (q (q (q (w 0x9ac16a40f3824e 0xa0c13e8006824f 0x25606c80948327 0x10a0ddc0d90755) (w 0x3641cd404381b2 0x606c8000837b 0xaa208ac0d90229 0x3641ed41f381b2)) (q (w 0x9ae06c83a6849b 0x462154c0d907a9 0x3641ef411981b2 0x55e06c815685d3) (w 0x4020b1c0d902c5 0x3b424d40d981b2 0x341fd41018a1e 0xbe62908011000e))) (q (q (w 0x112a194c0ed0309 0x92c14f439b80da 0x4840fb429f8492 0xc941c841218236) (w 0x3b408943a7863e 0xbfc01b82fc8757 0x106a17ec3230642 0x3fc1f443ad81fe)) (q (w 0xbbc0d58342875f 0xc7c08f831105da 0x96208fc5350646 0x9661b880a10512) (w 0x93208fc11f0a4d 0x6409f812d03a6 0x10242a6818105ce 0x4341e783cd0a92)))))) (q (q (q (q (q (w 0x5c429b836d01da 0x131c1d384b701fe 0x52c0d2821d0356 0x47c18282dd0632) (w 0x4b40124019893e 0x5c41d681810402 0xf342a6853b0a92 0x3b41e7840905ce)) (q (w 0x14d208fc30505ba 0x47c08640198032 0x660b48018821b 0x14b2070c1a501c1) (w 0xb6a096c019061a 0xbf4070413f81aa 0xc8c190812d05fe 0x14d400c852d06de))) (q (q (w 0xc7c192838e8033 0x4b6144829281c3 0x14da0b4c2890041 0x6426d839901c2) (w 0x3b41b6810c8033 0xca070c30501fe 0x641a54033806e 0x5fa00cc31f0642)) (q (w 0x47c1fb403781ce 0x12dc263836d01fe 0xc5424f81ab034a 0xc44293830d0a5a) (w 0xe3c29b410d8032 0xf408684db0732 0xc5424f831f064a 0x58c15440198032)))) (q (q (q (w 0x58e0b98180821b 0x108a08cc119082d 0x6429a421d80ea 0x44c09e81028033) (w 0x3cc0884103821e 0x7640bf40f3821e 0xf2c081413d81da 0x53e0a782a88207)) (q (w 0x3b40b880e901e1 0x53e0a9814e81e3 0x159a0a9c1d302c5 0xcb40c381cb006e) (w 0x3a40ee817e806f 0x7761af82ec82c7 0xaa616f830b05d9 0x82a092c0190249))) (q (q (w 0x640f4420b8032 0xb7e00c83be83d3 0x1a0f3c01903cd 0x640ad40078032) (w 0x3600c800c82b7 0x109a008c0190021 0x640b242fd8032 0x6600c819282cb)) (q (w 0xf1a0c9c0070025 0x341fa42ff8022 0x64a186c0070022 0xeca0c9c011001a) (w 0xb9a18cc0070022 0x3417f431f85ba 0x75c12642ff800e 0x58409241cd839a))))) (q (q (q (q (w 0x4cc1ca416182b2 0x75e00683188267 0x82610682090249 0xc4c0eec32d03b9) (w 0xe6429c420d892e 0x3d607a83d88633 0xc8613e828307f9 0xbba191c3410699)) (q (w 0x71a192c32d0626 0xa0416d41198232 0xd061cc84d4838f 0x5a06fc0df0649) (w 0x3ac07843258a9a 0x3c60bd835481d7 0x103420383a10649 0xb9e16e80ed05ce))) (q (q (w 0xc960d581a50949 0x1152094c129094d 0xb7c1104343819e 0x2ac02280428697) (w 0x9be163826e8087 0xc7a1b7c3350249 0x113a18fc40b060a 0x17411e43a7818a)) (q (w 0x15541af82ed05de 0xb4211ec311065a 0xce41c742c7858e 0xcec09983d88767) (w 0x60607481808267 0x107200fc01f008d 0x39406f4047860a 0xb9e18282e681bf)))) (q (q (q (w 0x63a00bc0ed002d 0xdb408f418f85d6 0xb9e1b682e6823f 0xe4c1ca838306dd) (w 0xf920f4c1e905d7 0xf4c00b431f863e 0xd8c0cd433b8a9a 0xb0416a436386ae)) (q (w 0x65603881948583 0xa521b7c1a50981 0x76c12643bf80f6 0x97c11f41cf839e) (w 0x5ce0b9818283b7 0xd72126c36d0651 0x8aa194c4e3068a 0x8e412d800d0022))) (q (q (w 0x8bc14c423b8476 0x3400382fd0022 0x408142fd84b6 0x80c07e841a8003) (w 0xe3c0bb81388207 0x4e61b1819b0726 0x51e1a9814702fd 0x5fa0bbc23f0525)) (q (w 0x1534012420387c6 0x5e2098016804b 0x6d21a9c3ef07a6 0x8423d41b582f6) (w 0xd8e1b0835d8526 0xf1e19a81310699 0x34117807b0531 0x8ec12d8011000e)))))))) (q (q (q (q (q (q (q (w 0xd741c742998672 0x8ea19cc35706b6 0x83624b820d0702 0xbf4003801100f5) (w 0xb6c093828b0502 0xe4a17ec1ef043e 0xbf41aec39506c6 0x88e111817e85fb)) (q (w 0x79416f81650645 0x796056836482cb 0x49216fc2df05d5 0xe0c07a81610166) (w 0x2ce189832d06be 0x5da07ac28105a1 0x2cc10641618042 0x1ea0bbc0df092e))) (q (q (w 0xd7c0c4420d80be 0xcb424b818706aa 0x9ec16341898622 0x8ec14c828c858f) (w 0x3412d822e851b 0x65410e83610766 0x87611d828d0526 0x9d613a805b01ad)) (q (w 0x6c2114c27b0451 0x57c092428d82f6 0x4de09b81248533 0x73a175c3430925) (w 0xa2414e41cf880a 0xd0e10f83948647 0x142219fc33f0789 0xa2c27e43558516)))) (q (q (q (w 0xe041c7834505c2 0x27a1aac2d106aa 0x87c1c9409f8246 0x38c072836686c7) (w 0x31c060843281c7 0x27e007809e81cb 0x4920e1c3810385 0x89c083c209020e)) (q (w 0x27403282a70496 0x27c0e1800900c6 0x8c412b80cf01a6 0xafc147838106ee) (w 0xcd40f68394813f 0x194153824b020e 0x70c0048063013a 0x8c4147837704ae))) (q (q (w 0x56c1a54063857e 0xca4169405180a2 0x92c028802f0292 0x23c05b82a70062) (w 0xddc12b809b041e 0x1454031402f851e 0xb5c1188381005e 0xddc1c080e3057e)) (q (w 0x145a017c09f051e 0xefa017c02f034a 0x1422018c28902d2 0x1460ce81a505fa) (w 0x872031c1a50a11 0xa240b4841f0586 0x18c01781a50a2e 0x64a017c19d00a2))))) (q (q (q (q (w 0x8ac09640518502 0xc5c006801104b6 0xd5200cc2830032 0xd5c13c4063857e) (w 0x8ec1494065871e 0x2760ef81808137 0xa7204fc07707b9 0x44a05bc22d045e)) (q (w 0xee0aa803b0432 0x14a083c2690495 0xdc412c80e304ae 0xf92089c2890246) (w 0x14a0a4c3e10676 0x38c0918113057e 0x1582029c3710512 0x2b416d40e3819e))) (q (q (w 0xafc01a411380ba 0x48e143813e806b 0x37209fc247067d 0x4be08d812f026a) (w 0x108209ac289052d 0x91c2ad415b807a 0xb740a0418186ea 0x1b40f0817e8283)) (q (w 0x50607681408327 0xfa0d9c2ad0365 0x15402d819b022e 0x35c098811d0012) (w 0x2b40fb80310242 0xe5427182db0706 0x5a423d8295071e 0x584132825f04a6)))) (q (q (q (w 0xddc15082c5025a 0xfe14482fd0366 0x153a02ac2bf055d 0xc1416e804701fe) (w 0x4761cc84a6822f 0x9240468089016d 0x1ee001807a8113 0x9c4148824b052a)) (q (w 0x2de14483710546 0xb62098c20d0529 0xa24149802108f6 0x14613d80508337) (w 0x6c4048808b0025 0x12bc17e803f02d2 0x12ec258810b095a 0xaac247401385c6))) (q (q (w 0xde2009c4af0026 0x22e1b8803f8622 0x4e00984b3095e 0x1420d8c0d105b5) (w 0x6ce16a82db057e 0x12b2009c11d0025 0x476049806707ba 0x38c22b80bb010a)) (q (w 0x1461b8805500a2 0x30c22b826d0869 0x1f408e80b90176 0x34c0d9405180a2) (w 0x12d410283ae80ab 0x6cc067845709f6 0x111402883b50a76 0x6bc247803d00aa)))))) (q (q (q (q (q (w 0x4e2578013064a 0x1461bb808f0aad 0xd3c1a4815d04ed 0x12e400984b080ab) (w 0x23e1ba813e8027 0x30e11d832f0551 0x962071c3710645 0x95208ec257057e)) (q (w 0xc2c047413f84a6 0xdec02f822c811f 0x1ea02fc0e30142 0x17c1ee40098012) (w 0x113203dc2890042 0x20c08a40e380da 0x93c15a411580fe 0x30422041b3856e))) (q (q (w 0x14616280508387 0x2ca01ac28f0069 0x9f400c40b381be 0x2761b5809c8033) (w 0x56a044c3750111 0xc140a040df860e 0x10e05e80428283 0x2f61b581e10549)) (q (w 0x56e19682f10aa9 0x526076814907f1 0x34416d85650031 0xc3413081128033) (w 0x4b403d83dd0586 0x140c2888063090a 0x7b6161825c8227 0x14ba0fbc1cb0a95)))) (q (q (q (w 0x24416941138226 0x83e21483e68413 0x866076808b0a55 0x128a10ec40308c9) (w 0xeaa113c5190556 0x13ec298422d8612 0x1f4042821c845f 0x158c08e82fe843b)) (q (w 0x146408ec4fb038e 0xe941f980928463 0x14c407f819907e2 0x1464144821d09f6) (w 0xf411880b903fa 0x13ba10ec50b044e 0x8c604284650a82 0x37a11dc2890135))) (q (q (w 0x65c1f783d30432 0x6ac25d81710462 0x3fc10e84df0a32 0x5c1f74219844e) (w 0x8ba00bc11f032e 0xf7428c42198432 0x83a10ec0670a16 0x114c05b813d00fa)) (q (w 0x2de25d852b007a 0x55420683a10459 0x344119843f03ea 0x12ec16e80b70526) (w 0x47427d81a10a62 0x14ac113803d043a 0x14423280c10512 0x132c285839d0a32))))) (q (q (q (q (w 0x132c1b9803f0432 0x59c14c40518432 0x3460b28390816f 0x4a05fc0bf08bd) (w 0x8040df411d83d6 0x135a0b2c37f02ea 0x6ac00941678732 0x55e01c8156837f)) (q (w 0x55a00bc0ff002d 0xc6c09581030286 0x47c1a98149021e 0x3b418282e701c2) (w 0xd4c1d640e181fe 0x84419880dc821f 0x38206ec21b0416 0xc7c0c9412b86da))) (q (q (w 0x5c400b4143864e 0x5260ce8012802f 0x14920abc3990979 0xb14065419d80a2) (w 0x3b42a481468197 0x7ae1cc819c828f 0xea0d0c1a10025 0x1c414a420f83fe)) (q (w 0x13ba038c0210786 0x6b40094211819e 0x8661a084de835b 0xbf210dc3710ab9) (w 0x126410ec1ab0312 0x8a40eb4227893a 0x115417582c1038e 0x71c0eb4229842e)))) (q (q (q (w 0x126c06985650ac6 0xfb42a480bd0886 0x89c25182290abe 0x6ac248801302e2) (w 0x4a0d5c49d034a 0x1dc009409f813e 0x6ae0d5848680ef 0x2b401881310521)) (q (w 0x75c02e81c70316 0xa54031807b0586 0x6ac251812d02d2 0x13ec23484990512) (w 0x17624e84a10936 0x4a039c0730025 0x1e400941318316 0x62e0c6801280f3))) (q (q (w 0x4a0c6c1a90025 0x3dc009419f833e 0x6a60bd81b881ef 0x4a07cc17b01f1) (w 0x79c00941ab83e2 0x75e1e880128373 0x4a0f3c3c10025 0x514009418f831e)) (q (w 0x4860bd81208027 0x83209cc17b0271 0x5ec018414582f6 0x260bd80088063) (w 0x14240bdc4fb0a05 0x3a6074817e83e3 0x5c40cb81030219 0x37c073815a841b))))))) (q (q (q (q (q (q (w 0x93428784fb0a22 0x6fc10b810902e2 0xfbc1e981af0936 0xc4409780f8844f) (w 0x143c27d801502b6 0x85c0848171049a 0x560d7849b037e 0x4be18881dd0aa9)) (q (w 0x144c0e882270419 0x13ec28880ff09ca 0x6fc10b810902c6 0x5600a81af0936) (w 0xc9c173812f0a1d 0x85c08481bf072a 0x13ec28881af0936 0x3c4287412f83de))) (q (q (w 0xb6419382e701e3 0x85c08481bf01c6 0x13ec28881af0936 0x56c0a080f082b7) (w 0x85c08481bf02e2 0x144411981af0936 0x80407540f189f6 0x560e5801482b7)) (q (w 0x143c09780e3006d 0x6fc1f683530a92 0x6bc24d82170212 0xde07884fb0a22) (w 0x1134071801502fd 0x80407580f1025e 0x139428980810836 0x5c401b8197010e)))) (q (q (q (w 0x6bc24d80ff037e 0x85c08484fb0a22 0xf941e980de802b 0x21c075801501e3) (w 0x106c0cb82010102 0x5c42728513006e 0x85c08480ff037e 0x13ec28881af0936)) (q (w 0x6bc078849a802b 0x85c08484fb0a22 0x65c040808702b6 0x144c1f0853b0836) (w 0x3fc0df817109ca 0x6bc24d82170212 0x36201bc4fb0a22 0x56c100818500de))) (q (q (w 0x3fc0b8841b0206 0x13f2037c0870102 0x8840e5818307e6 0xfbc1e981110296) (w 0xfc1ad80dd00de 0x139423f85130622 0xc1c04e836b01fe 0x126c01e84fb0a22)) (q (w 0x113423b80c9035e 0x5428c8037017a 0x85c08481bf02e2 0x54c01283cc80df) (w 0x3fc2878101084a 0x126c0b8809d06d6 0xdac1f98182804b 0x82c05f843a8103))))) (q (q (q (q (w 0x2e428682210752 0x2040e5817d0126 0xd641ad82ef0662 0x37c073831108fe) (w 0xfbc1e981110296 0xe9427e8307007a 0x3fc0b8819707e2 0x146401b802500de)) (q (w 0x144410b8109002a 0x6bc24d81bf09f6 0x13ec2888025007e 0x146410b8109006e) (w 0x560df81af002a 0xeba012c33906f1 0x840a240378a76 0x21400b81be80df))) (q (q (w 0x1402040c4fb0a06 0x6bc24c80810116 0x5a40e4812c8103 0x542694087872a) (w 0x2fe00a8516813b 0xdc410d80350495 0xaec15e82508193 0x13ec12b80c881b3)) (q (w 0x49c10f81868193 0x5841b0836281bb 0x376093825301ba 0x5606e80150a11) (w 0x9ec19680b301a1 0x644045848b036a 0x5606e8501002a 0x172059c0dd0a11)))) (q (q (q (w 0x7c400b80d1835e 0x214059801501ba 0x1f40fc826e81cf 0x6bc02e8017021e) (w 0x39c0f8845d019e 0x5606e80150166 0x19200bc2bf07f9 0xccc17b834d05f6)) (q (w 0xff4004814504c2 0x18c14a81ef02ba 0x5a4144808705be 0x2fc00a848b0a12) (w 0x2ce140831680cb 0xb6a067c015062d 0x2cc06783330686 0x1941558063043a))) (q (q (w 0x17200ac015017e 0x6fc2844065831a 0x61c0b040b3802a 0xd8408e83950666) (w 0x56059801503ce 0x13f428b83150049 0xb4416382748167 0xd1420c801d05b6)) (q (w 0x7c131847b068e 0x4c4145829b06ca 0xd74146818f0356 0x64427e8517004a) (w 0xb4a00ec0b3002a 0x7e04881050426 0x72012c19f00b9 0x13f200ec10b0312)))))) (q (q (q (q (q (w 0x7402e80b302ee 0x130c1b98378803b 0x70409c40b3803a 0x2e4066809300fa) (w 0x6c41d4812101c6 0x3ec0aa843b050e 0xedc1e783f7045a 0x6841ae81cb028e)) (q (w 0xc4428784fd007a 0x17426980b30602 0x130c0d38373005e 0x17200ec50d003a) (w 0x6b402e40b381ee 0x3b4101822c819b 0xb2c16482f8819f 0x31606281c281bb))) (q (q (w 0x13ec04580530481 0x38e04584f680a7 0x8ac1c3805309ed 0x2b4018813080a7) (w 0x12341ae83dd038e 0x38c120823f00a6 0xc61fd83d70456 0x4b2029c2ab00b9)) (q (w 0xeec1eb80318062 0x372007c00f01c7 0x13ec12c40dd858a 0x30e12980c281cf) (w 0xcf2075c31b0231 0xc6c19540f1863a 0x3ee18a805c81ef 0x172080c31300b9)))) (q (q (q (w 0x68c02e4103861e 0x4260b5805c820b 0x3e202ec15900b9 0x42c0b640f98216) (w 0x46608581b68223 0x6d208ec10b0351 0x42c14641278216 0xc601883ba8217)) (q (w 0x117200bc2c3002d 0xbca097c4fd058a 0x132209cc32f0472 0x7f40874105820a) (w 0x12ac26740e181c2 0x21421681fa821f 0x6fc26a415381fe 0x47c06f41558a46))) (q (q (w 0x147407681a5098a 0x34428d852309f6 0x14341b8803f0a46 0x34626a81550a46) (w 0x47e06882170681 0x37c0ba80ef0219 0xe8c1d085530332 0xffc0a68151082a)) (q (w 0xf40fe82dd081e 0x4e2086c0ff060e 0x90c086851b0622 0x118406e808d099e) (w 0x1dc07183a702a6 0x62c03c807300be 0x147c24084e900ce 0x14341b884ff01a2))))) (q (q (q (q (w 0x33401e84fb0a3a 0x68426282950a46 0x148c27f850d0512 0xb8408580fa80bf) (w 0x17c10b819100ef 0x376291850d01a2 0xb340f484e3003d 0x9c411f82630012)) (q (w 0x2440508293052a 0xc4414483710006 0x38a001c28b05c2 0x7e1ee819500ea) (w 0x102c0fa82330259 0x113c036813d07ca 0x146c16e8003003e 0x1494170831101f6))) (q (q (w 0x120406e84c5023e 0x143427f80d100be 0x17e29184fb0a3a 0x133a03ac289021d) (w 0x5ca015c02b005a 0x2c007402d83a6 0x40c13b4005800a 0x44071400b869a)) (q (w 0xd32003c007001a 0x3613b83c70222 0xd32007c02301f1 0x1a008c281066e) (w 0x8e2b18565038e 0x1d60a2800900e9 0x23e04780c307f9 0x11e0768223008d)))) (q (q (q (w 0x23e184808f0a51 0xd7c0bc800f05d9 0xc00f400f892e 0x8403a4003800a) (w 0x13ec00fc28907ba 0x4cc092407586e2 0x125c090835f0706 0x1d4280823d0622)) (q (w 0x7c2854091800a 0x7e1b884fb0122 0x3e188832d001d 0xf7401180ad010d) (w 0x2b628d85010123 0x8fc03381f7008d 0x4b41ee80210466 0x7a408d800f0512))) (q (q (w 0x83c09740c3800a 0x1c21c80f5018e 0x73406481ed0032 0xc14061850509fe) (w 0x3c05680ed0276 0x3e00281e90236 0x14a056c1130a39 0xec427d80ad001e)) (q (w 0x7ac05283870366 0x99c1c18136801f 0x152c119838f0242 0x1c02383330502) (w 0xe6c03181ed003e 0x76410b800500ea 0x13fc02980750896 0xe640ce807503e2))))))))) (q (q (q (q (q (q (q (w 0x9dc05b8010803f 0x4840068383024a 0xccc140854b071e 0x18c27d81ed000e) (w 0x3c00f400d800a 0x148c0488508801f 0x3c18c800f0023 0xb541408016803f)) (q (w 0x85c08e40ad85b6 0x42400582f6816f 0x48405b80ad01ae 0xc6414083330a96) (w 0x85c16182c5002e 0x5e0f680068017 0xc64056c0f500c6 0x3c291801f0016))) (q (q (w 0x7e0378294801f 0xe268800300ed 0xc9c0f882e70a79 0x69416c819b0982) (w 0x14c00783870006 0x112a001c2e10622 0x13fa001c00300ea 0xe00180a500ea)) (q (w 0x1312037c1a50431 0x90c28e851b022e 0x3ec09f808d099e 0x1bc01f82e1047e) (w 0x1d40ca82330062 0x13ec144812d0042 0xc00784ff06e2 0xc03d84fe8007)))) (q (q (q (w 0x77c0744003800a 0x152405381828063 0x21410283ed0146 0xfe03681710abe) (w 0x1322001c0030a45 0x8ea017c015005e 0xa7a037c2bf0586 0x8414a801f0012)) (q (w 0x7b4004c0050512 0x8a00fc0030a12 0xc00f807781a6 0x41200fc00f09ba) (w 0x2ec15c836b007e 0x14e422882c508c6 0x1374001801f005e 0x3c26e8077001e))) (q (q (w 0x50c02a401f8006 0xb3c294822501da 0xdac297800900de 0x8c228802f0a72) (w 0x8dc00d405583da 0x1fc04180010082 0xedc1e783e50126 0x14a407681470326)) (q (w 0xafc037803f011e 0x15417a80090572 0x7b423180b9087a 0x142410880230246) (w 0x13d4228806d03c2 0xf4017853906d6 0xc00784dd003e 0xc00784dd00ee))))) (q (q (q (q (w 0x1174040836e8003 0x34c03a82d1058a 0x324003828105b6 0x26000800303da) (w 0xccc00681e509a1 0xa0416d80530a96 0x6e0f680c9000e 0x8cc033838b008d)) (q (w 0x136426b812d07ba 0x14402984d109f6 0x404580090036 0x162000c00f0006) (w 0x24c08a80b1029e 0xe04b80390082 0x3542b2832105b5 0x3e00281b88013))) (q (q (w 0x222009c0050025 0x150c0114005800a 0x2f41f0853b0abe 0x1374017853902e2) (w 0x1dc228401f8a46 0x41429184dd003e 0xe6093801f89ba 0x3dc10382bd0129)) (q (w 0x264020804501d6 0x2ac018802d071a 0x152421583850152 0x24c1db83b5077a) (w 0xdf40f0806d06d6 0x1f40378556805b 0x14cc00082e3005a 0xf4017853909ea)))) (q (q (q (w 0x118c01c8377003e 0x2421e80b90422 0x137401180d308a2 0x15c001402d8a46) (w 0xe941a880a90156 0x64c1f283e7073e 0x1b401e80ed019e 0xb4294400383c2)) (q (w 0x34c21e84510006 0x8c00484630172 0x13d429980010422 0x148c26e802f0a72) (w 0x2b2000c509003e 0xe64000400380de 0x2c056401f8a72 0x4400f85230002))) (q (q (w 0x14c000c0010632 0x461b680e08017 0x1d200fc12b0a35 0x1312016c02301a6) (w 0x694016851d003e 0x44280401f89f6 0xc4400f836f02f6 0x46005800105c2)) (q (w 0x5bc1b381c50411 0x8cc03881410066 0x6c06d80750526 0x135c26882890216) (w 0x1354064808b08da 0xdc427d801109b2 0x32005c00b0002 0x85c000805f0122)))))) (q (q (q (q (q (w 0x4029800103d6 0x72c01d40118016 0x39400381ff0a96 0x32c0f6843908ba) (w 0x3200cc44b0032 0x14040768019014a 0x13fc06482e10602 0x7ac029808b042e)) (q (w 0x600580010022 0x7428c400b8a2e 0x272008c399001b 0x2c008800b0002) (w 0xd7c0bc40018002 0xa14003400b892e 0x4605d8446800f 0x9200cc00100c9))) (q (q (w 0x67429c401b8002 0x7c0018522803f 0x40400540038116 0x145a005c0010166) (w 0xe001800d0006 0xa006c0010199 0x6426e40258732 0x27c228402d804a)) (q (w 0x91401440318002 0x3cc1e481bd0092 0xe94049806900d6 0xfac1f783f107a6) (w 0x118c21e80b9010a 0x18410880090046 0xc1c07f803d0322 0xb8c1cc84dd0002)))) (q (q (q (w 0x148c018802d0006 0x4c2ae40038a2e 0x60404d8295006a 0x148c001852f06ea) (w 0xe00085170512 0x1374014c0010291 0xe00184c9004a 0x6fc269402d8116)) (q (w 0x40128003005a 0x9600081be8007 0x4c2016c00100e5 0x403c40318002) (w 0xd600081a08067 0x75a007c001001d 0x409440398002 0x4e00080128077))) (q (q (w 0x14e2000c001013d 0x2e1cc808b0016 0x2c10b808b0231 0x146400e85088017) (w 0x2e00583990006 0xfe04580030a11 0x2c01f80bf09a5 0xfe04b81648017)) (q (w 0x10626880250a11 0x11626c80250a5d 0x2c00180350a11 0x16c13f80068007) (w 0xb401980e2800f 0x78c0ea826a8017 0xf740188086805b 0x14ac001850f0a02))))) (q (q (q (q (w 0x940b340318006 0xc600180310a52 0x5e0648039002d 0xa2416280210009) (w 0x14fc0158006800b 0x2c06b805d009e 0xa2c007847b04ca 0x4b41ee802302c2)) (q (w 0xa24000808702d2 0x5405785090006 0x2b2019c01f001a 0xcc2318039858a) (w 0x462023c01f001a 0x12600a8191002e 0xac027815f000d 0x99400580d70a7e))) (q (q (w 0x8c0b0800f08f6 0x21c0b4812d07ba 0x1e00180630512 0x7cc0e7803f05d1) (w 0x3bc0a6824500d2 0x37c2ac84010126 0xfc41e98413074a 0x3fc01e83ed07de)) (q (w 0x7c4282844b075e 0x3040fe819100c2 0x540578007010a 0x17c00f80470092) (w 0x7c003845c8017 0x11c024800b0072 0x17c00f80150062 0x3e01d84dc8017)))) (q (q (q (w 0x17c00f80150016 0x24400b85088017 0x142401a84c0802b 0x85c00f8015000e) (w 0x17c00f803900be 0x3c012802e800f 0x17c00f800b000e 0x2e00e8516800f)) (q (w 0x14bc23180050a11 0xb8418483030066 0x6a002c05f0602 0xb8400284c90612) (w 0x7c00580070602 0x1e1cc80058062 0xe5c026804b01e1 0xe1421780b5004e))) (q (q (w 0xedc1da82b90812 0x19c0ed809305a2 0x4b414a80210466 0xdf415982b10712) (w 0x644030803106d2 0x17c1448205010a 0xb402140038006 0xfac15e80d901fa)) (q (w 0xef411a853b0376 0x24c1db83b50772 0x21401e819100c2 0x2e400183f3040a) (w 0x240118451087a 0x17c29982890002 0x118c0188019007a 0x1400384dd0a12))))))) (q (q (q (w 0x17c00384dd0422 0x261cc80408007 0x22005c39908b1 0x112000c0050002) (w 0x24c1cc83b5006e 0xf40058085040a 0x24144829500ce 0x13ec0068025000a)) (q (w 0x4422c400b8006 0x94000800b018a 0xb941a640018006 0x103c208814b0812) (w 0x8cc1cc80450802 0x9cc0098107026a 0xc8c05080e70486 0x341b884fb06d2))) (q (q (w 0x4162803d0012 0xc402f8003001a 0xa410a4001800a 0xe00084c9000a) (w 0xc012803502ad 0x62000c001000a 0xc400282150612 0x418082e10002)) (w 0x145c003809c8003 0x2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2666092 : (runProg 5 (evenMask 217) (s2666092,get4 s2666092 0) p2666092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h36 h44 h59 h63 h64 h92 h110 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u44 (R u36 (R u12 Z2232 12) 36) 44)
  have u42 := (R u44 (R u36 (R u12 Z2238 12) 36) 44)
  have u48 := (R u44 (R u36 (R u12 Z2241 12) 36) 44)
  have u60 := (R u44 (R u36 (R u12 Z2243 12) 36) 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2666092 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 Z1566 63),Z3747,(R (R u1 Z18 1) u5 5)⟩,⟨(R u12 Z515 12),(R u120 Z2051 120),(R Z4000 u48 48),(R u12 Z515 12)⟩,⟨Z956,Z2647,(R Z4116 u42 42),Z956⟩,⟨(R Z1310 u28 28),(R u121 Z3137 121),(R Z1310 u28 28),(R Z1310 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1656 u128 128),Z3841,(R u65 Z70 65)⟩,⟨(R Z669 u69 69),(R Z2219 u108 108),(R Z4031 u60 60),(R Z669 u69 69)⟩,⟨(R u85 Z1066 85),(R u101 (R u85 Z2742 85) 101),(R Z4136 u48 48),(R u85 Z1066 85)⟩,⟨(R u92 Z1424 92),Z3321,(R u92 Z1424 92),(R u92 Z1424 92)⟩⟩,⟨⟨Z258,(R Z1762 u100 100),Z3940,Z258⟩,⟨(R u12 Z783 12),Z2412,(R Z4054 u42 42),(R u12 Z783 12)⟩,⟨(R u21 Z1133 21),(R u120 Z2842 120),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u85 Z1475 85),Z3456,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1934 101),(R Z3972 u48 48),(R u65 Z437 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2537,(R Z4081 u42 42),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u120 Z1221 120),(R u121 Z2940 121),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1519,Z3563,Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1580,Z3776,(R u65 Z25 65)⟩,⟨Z551,(R u121 Z2093 121),(R Z4011 u60 60),Z551⟩,⟨Z983,(R u36 Z2663 36),(R (R Z4121 u42 42) u60 60),Z983⟩,⟨(R u92 Z1325 92),(R u64 Z3172 64),(R u92 Z1325 92),(R u92 Z1325 92)⟩⟩,⟨⟨Z113,(R u37 (R u1 Z1678 1) 37),Z3868,Z113⟩,⟨Z694,(R u101 Z2316 101),Z4036,Z694⟩,⟨(R u21 Z1078 21),Z2770,(R Z4145 u60 60),(R u21 Z1078 21)⟩,⟨(R u92 Z1431 92),Z3334,(R u92 Z1431 92),(R u92 Z1431 92)⟩⟩,⟨⟨Z305,Z1811,Z3947,Z305⟩,⟨Z806,Z2421,(R Z4062 u60 60),Z806⟩,⟨(R u85 Z1171 85),(R (R u120 Z2906 120) u128 128),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u85 Z1493 85),Z3488,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u12 Z460 12),(R u101 Z1985 101),Z3982,(R u12 Z460 12)⟩,⟨Z894,Z2565,(R Z4085 u48 48),Z894⟩,⟨(R u120 Z1226 120),(R u57 Z2951 57),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1536,Z3570,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1587,Z3786,(R u65 Z32 65)⟩,⟨Z558,(R u121 Z2106 121),Z4018,Z558⟩,⟨(R Z1014 u28 28),(R u120 Z2684 120),(R Z4126 u43 43),(R Z1014 u28 28)⟩,⟨Z1341,(R (R Z3206 u122 122) u128 128),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z127 65),(R u101 (R u65 Z1704 65) 101),Z3881,(R u65 Z127 65)⟩,⟨Z735,Z2339,(R Z4041 u48 48),Z735⟩,⟨(R u85 Z1104 85),(R u120 Z2792 120),Z4152,(R u85 Z1104 85)⟩,⟨(R u92 (R Z1441 u76 76) 92),Z3347,(R u92 (R Z1441 u76 76) 92),(R u92 (R Z1441 u76 76) 92)⟩⟩,⟨⟨Z334,(R u37 (R Z1888 u5 5) 37),(R Z3958 u60 60),Z334⟩,⟨Z818,(R (R (R Z2482 u108 108) u110 110) u128 128),(R Z4068 u42 42),Z818⟩,⟨Z1193,(R u57 Z2918 57),Z1193,Z1193⟩,⟨Z1506,Z3510,Z1506,Z1506⟩⟩,⟨⟨Z492,(R u101 Z1995 101),Z3987,Z492⟩,⟨Z906,(R Z2592 u122 122),Z4090,Z906⟩,⟨(R u57 Z1239 57),(R u121 Z3028 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1544,Z3578,Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1627 u28 28),Z3816,(R u1 Z44 1)⟩,⟨Z622,(R (R Z2168 u110 110) u122 122),(R Z4023 u42 42),Z622⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2700,(R Z4131 u43 43),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u64 (R u63 Z3268 63) 64),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z158 12),Z1755,(R Z3907 u42 42),(R u12 Z158 12)⟩,⟨Z777,Z2382,(R Z4047 u60 60),Z777⟩,⟨(R u85 Z1111 85),Z2796,(R Z4165 u60 60),(R u85 Z1111 85)⟩,⟨(R u92 (R Z1446 u76 76) 92),Z3434,(R u92 (R Z1446 u76 76) 92),(R u92 (R Z1446 u76 76) 92)⟩⟩,⟨⟨Z378,(R u101 Z1898 101),Z3966,Z378⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2486 u108 108) u128 128),Z4072,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u120 Z1215 120),(R u121 Z2936 121),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1512,Z3521,Z1512,Z1512⟩⟩,⟨⟨Z505,(R u36 Z2024 36),(R Z3995 u42 42),Z505⟩,⟨Z930,(R Z2618 u59 59),Z4099,Z930⟩,⟨Z1282,(R (R (R Z3099 u108 108) u122 122) u128 128),Z1282,Z1282⟩,⟨Z1553,Z3663,Z1553,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z1571 63),Z3756,(R u65 Z19 65)⟩,⟨(R u12 Z517 12),Z2052,Z4001,(R u12 Z517 12)⟩,⟨Z962,(R u36 Z2650 36),(R Z4117 u42 42),Z962⟩,⟨(R Z1311 u28 28),(R u121 Z3138 121),(R Z1311 u28 28),(R Z1311 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),Z1659,Z3854,(R u65 Z71 65)⟩,⟨(R Z670 u69 69),(R Z2220 u108 108),Z4032,(R Z670 u69 69)⟩,⟨(R u85 Z1069 85),(R u101 (R u85 Z2745 85) 101),(R (R Z4138 u48 48) u60 60),(R u85 Z1069 85)⟩,⟨(R u92 Z1425 92),Z3322,(R u92 Z1425 92),(R u92 Z1425 92)⟩⟩,⟨⟨Z261,Z1765,Z3943,Z261⟩,⟨(R u12 Z788 12),Z2413,(R Z4055 u43 43),(R u12 Z788 12)⟩,⟨(R u21 Z1144 21),(R Z2858 u127 127),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u85 Z1481 85),Z3460,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1937 101),(R Z3978 u60 60),(R u65 Z443 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2541,(R Z4082 u42 42),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1222,(R u121 Z2941 121),Z1222,Z1222⟩,⟨Z1520,Z3564,Z1520,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1582,Z3780,(R u65 Z26 65)⟩,⟨Z554,(R u121 Z2096 121),(R Z4012 u60 60),Z554⟩,⟨Z989,(R u120 Z2674 120),(R Z4122 u42 42),Z989⟩,⟨(R u92 Z1326 92),(R u64 Z3174 64),(R u92 Z1326 92),(R u92 Z1326 92)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 (R u65 Z1692 65) 101),Z3874,(R u65 Z116 65)⟩,⟨Z697,(R u101 Z2317 101),Z4037,Z697⟩,⟨(R u21 Z1080 21),(R Z2776 u56 56),Z4146,(R u21 Z1080 21)⟩,⟨(R u92 Z1433 92),Z3337,(R u92 Z1433 92),(R u92 Z1433 92)⟩⟩,⟨⟨Z308,(R Z1814 u100 100),(R Z3950 u42 42),Z308⟩,⟨Z807,Z2426,Z4063,Z807⟩,⟨Z1182,(R (R u120 Z2907 120) u128 128),Z1182,Z1182⟩,⟨Z1500,Z3500,Z1500,Z1500⟩⟩,⟨⟨(R u12 Z470 12),(R u101 Z1986 101),Z3983,(R u12 Z470 12)⟩,⟨Z897,Z2586,(R Z4086 u48 48),Z897⟩,⟨(R u120 Z1227 120),(R u57 Z2953 57),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1539,Z3572,Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1596,Z3789,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u12 Z586 12) u28 28),(R (R (R Z2164 u108 108) u110 110) u122 122),Z4019,(R (R u12 Z586 12) u28 28)⟩,⟨(R Z1015 u28 28),(R u120 Z2686 120),(R Z4127 u43 43),(R Z1015 u28 28)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R (R Z3207 u110 110) u122 122) u128 128),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z128 65),Z1712,Z3897,(R u65 Z128 65)⟩,⟨Z747,Z2349,Z4042,Z747⟩,⟨(R u85 Z1107 85),(R u120 Z2793 120),(R Z4156 u60 60),(R u85 Z1107 85)⟩,⟨(R u92 (R Z1443 u76 76) 92),Z3395,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1889 101),Z3959,(R Z349 u69 69)⟩,⟨Z819,(R (R Z2483 u108 108) u110 110),(R Z4069 u43 43),Z819⟩,⟨Z1194,(R u57 Z2927 57),Z1194,Z1194⟩,⟨Z1507,Z3512,Z1507,Z1507⟩⟩,⟨⟨Z495,(R u101 Z1996 101),Z3988,Z495⟩,⟨Z908,(R Z2593 u122 122),Z4092,Z908⟩,⟨(R u57 Z1242 57),(R u121 Z3029 121),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1545,Z3579,Z1545,Z1545⟩⟩⟩,⟨⟨⟨Z61,(R u92 Z1637 92),Z3820,Z61⟩,⟨Z660,(R (R (R Z2169 u108 108) u110 110) u122 122),(R Z4024 u43 43),Z660⟩,⟨(R u85 Z1060 85),(R u37 (R u21 Z2710 21) 37),(R Z4133 u48 48),(R u85 Z1060 85)⟩,⟨Z1393,Z3317,Z1393,Z1393⟩⟩,⟨⟨(R u36 Z160 36),Z1758,(R Z3908 u43 43),(R u36 Z160 36)⟩,⟨(R u12 Z778 12),(R u63 Z2398 63),Z4048,(R u12 Z778 12)⟩,⟨Z1129,Z2797,Z1129,Z1129⟩,⟨(R u21 Z1449 21),Z3437,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z402,(R u101 (R Z1904 u69 69) 101),Z3967,Z402⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z2487 u108 108) u110 110) u128 128),Z4074,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1216,(R u121 Z2937 121),Z1216,Z1216⟩,⟨Z1514,Z3524,Z1514,Z1514⟩⟩,⟨⟨(R Z506 u76 76),(R u120 Z2045 120),(R Z3996 u42 42),(R Z506 u76 76)⟩,⟨Z936,Z2626,Z4100,Z936⟩,⟨Z1288,Z3105,Z1288,Z1288⟩,⟨Z1559,Z3668,Z1559,Z1559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z1572 63),Z3763,(R u65 Z22 65)⟩,⟨(R u12 Z518 12),(R u120 Z2053 120),Z4004,(R u12 Z518 12)⟩,⟨Z979,Z2651,(R Z4118 u42 42),Z979⟩,⟨(R Z1312 u28 28),(R Z3155 u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 (R u1 Z1672 1) 37),Z3861,(R u1 Z102 1)⟩,⟨Z671,(R Z2221 u108 108),Z4034,Z671⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 (R u85 Z2746 85) 101),(R Z4139 u48 48),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u92 Z1427 92),Z3325,(R u92 Z1427 92),(R u92 Z1427 92)⟩⟩,⟨⟨Z262,(R u36 Z1775 36),Z3944,Z262⟩,⟨(R u12 Z789 12),Z2415,(R Z4056 u48 48),(R u12 Z789 12)⟩,⟨(R u85 Z1156 85),(R u120 Z2897 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u85 Z1488 85),Z3463,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u65 Z449 65),(R u101 Z1938 101),Z3979,(R u65 Z449 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2562,(R Z4083 u43 43),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u120 Z1223 120),(R u121 Z2943 121),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1530,Z3568,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1584,Z3783,(R u65 Z27 65)⟩,⟨Z556,(R u121 Z2100 121),Z4014,Z556⟩,⟨(R Z1011 u28 28),(R u120 Z2678 120),(R (R Z4124 u43 43) u48 48),(R Z1011 u28 28)⟩,⟨(R u92 Z1328 92),Z3183,(R u92 Z1328 92),(R u92 Z1328 92)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 (R u65 Z1698 65) 101),Z3875,(R u65 Z118 65)⟩,⟨Z709,(R u101 Z2320 101),(R Z4039 u42 42),Z709⟩,⟨(R u21 Z1085 21),(R u120 Z2790 120),Z4149,(R u21 Z1085 21)⟩,⟨(R u92 Z1435 92),Z3339,(R u92 Z1435 92),(R u92 Z1435 92)⟩⟩,⟨⟨Z309,(R u36 Z1822 36),(R Z3951 u43 43),Z309⟩,⟨Z812,(R Z2432 u127 127),Z4065,Z812⟩,⟨Z1187,(R (R u120 Z2909 120) u128 128),Z1187,Z1187⟩,⟨Z1501,Z3508,Z1501,Z1501⟩⟩,⟨⟨(R u12 Z471 12),(R u101 Z1987 101),Z3984,(R u12 Z471 12)⟩,⟨Z898,(R Z2588 u122 122),Z4087,Z898⟩,⟨Z1229,(R u57 Z2955 57),Z1229,Z1229⟩,⟨Z1541,Z3574,Z1541,Z1541⟩⟩⟩,⟨⟨⟨Z35,(R Z1603 u127 127),Z3792,Z35⟩,⟨Z619,(R (R (R Z2166 u108 108) u110 110) u122 122),Z4020,Z619⟩,⟨(R u92 Z1020 92),(R u120 Z2691 120),(R Z4128 u43 43),(R u92 Z1020 92)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R (R Z3210 u110 110) u122 122) u128 128),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1724 36),Z3901,(R u65 Z129 65)⟩,⟨Z749,(R (R Z2352 u42 42) u48 48),Z4043,Z749⟩,⟨(R u85 Z1109 85),(R u120 Z2794 120),(R Z4157 u60 60),(R u85 Z1109 85)⟩,⟨(R u92 (R Z1444 u76 76) 92),Z3432,(R u92 (R Z1444 u76 76) 92),(R u92 (R Z1444 u76 76) 92)⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1891 101),Z3963,(R Z352 u69 69)⟩,⟨Z823,(R (R (R Z2484 u108 108) u110 110) u128 128),(R Z4070 u48 48),Z823⟩,⟨Z1199,(R (R u57 Z2929 57) u59 59),Z1199,Z1199⟩,⟨Z1510,Z3515,Z1510,Z1510⟩⟩,⟨⟨Z503,(R u101 Z1999 101),Z3991,Z503⟩,⟨Z922,Z2594,(R Z4097 u60 60),Z922⟩,⟨(R u57 Z1248 57),(R u121 Z3039 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1546,Z3591,Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u92 Z1643 92),Z3830,(R u65 Z65 65)⟩,⟨Z663,(R Z2217 u108 108),(R Z4025 u48 48),Z663⟩,⟨(R u85 Z1062 85),(R u37 (R u21 Z2716 21) 37),(R Z4134 u48 48),(R u85 Z1062 85)⟩,⟨(R u92 Z1421 92),Z3318,(R u92 Z1421 92),(R u92 Z1421 92)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1760 u100 100),(R Z3915 u60 60),(R u36 (R u12 Z161 12) 36)⟩,⟨Z779,(R u63 Z2402 63),Z4050,Z779⟩,⟨(R u21 Z1130 21),(R Z2829 u56 56),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u21 Z1452 21),Z3452,(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨(R u1 Z408 1),Z1931,(R Z3970 u42 42),(R u1 Z408 1)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2490 57),(R Z4076 u60 60),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u120 Z1217 120),(R u121 Z2938 121),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1517,Z3525,Z1517,Z1517⟩⟩,⟨⟨Z512,Z2046,(R Z3997 u43 43),Z512⟩,⟨Z941,Z2641,(R (R Z4114 u42 42) u43 43),Z941⟩,⟨Z1305,(R u63 (R u57 Z3106 57) 63),Z1305,Z1305⟩,⟨(R u63 Z1560 63),Z3670,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z1573 63),Z3775,(R u65 Z23 65)⟩,⟨(R u12 Z520 12),(R u120 Z2057 120),Z4008,(R u12 Z520 12)⟩,⟨Z980,(R u36 Z2657 36),(R Z4119 u42 42),Z980⟩,⟨(R Z1314 u28 28),Z3158,(R Z1314 u28 28),(R Z1314 u28 28)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1677 1) 37),Z3866,(R u1 Z103 1)⟩,⟨Z681,Z2222,Z4035,Z681⟩,⟨(R u21 Z1077 21),Z2753,Z4143,(R u21 Z1077 21)⟩,⟨(R u92 Z1429 92),Z3328,(R u92 Z1429 92),(R u92 Z1429 92)⟩⟩,⟨⟨(R Z298 u69 69),Z1808,Z3946,(R Z298 u69 69)⟩,⟨(R u12 Z794 12),Z2417,Z4060,(R u12 Z794 12)⟩,⟨(R u85 Z1167 85),(R u120 Z2898 120),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u85 Z1490 85),Z3465,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z459,(R Z1957 u110 110),Z3981,Z459⟩,⟨Z883,Z2563,(R Z4084 u43 43),Z883⟩,⟨(R u120 Z1224 120),(R (R u121 Z2945 121) u122 122),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1533,Z3569,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1585,Z3784,(R u65 Z31 65)⟩,⟨Z557,(R u121 Z2102 121),Z4017,Z557⟩,⟨(R Z1013 u28 28),(R u120 Z2680 120),(R Z4125 u43 43),(R Z1013 u28 28)⟩,⟨(R Z1339 u122 122),(R (R (R Z3205 u110 110) u122 122) u128 128),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z126 65),(R u101 (R u65 Z1703 65) 101),Z3880,(R u65 Z126 65)⟩,⟨Z724,(R Z2325 u110 110),(R Z4040 u43 43),Z724⟩,⟨(R u85 Z1103 85),(R u120 Z2791 120),(R Z4151 u60 60),(R u85 Z1103 85)⟩,⟨(R u92 Z1438 92),Z3341,(R u92 Z1438 92),(R u92 Z1438 92)⟩⟩,⟨⟨Z332,(R u37 Z1875 37),(R Z3952 u48 48),Z332⟩,⟨Z813,Z2470,Z4066,Z813⟩,⟨Z1188,(R (R u120 Z2911 120) u128 128),Z1188,Z1188⟩,⟨Z1503,Z3509,Z1503,Z1503⟩⟩,⟨⟨(R u12 Z473 12),(R u101 Z1988 101),Z3985,(R u12 Z473 12)⟩,⟨Z899,(R Z2589 u122 122),Z4089,Z899⟩,⟨Z1235,(R u121 Z3027 121),Z1235,Z1235⟩,⟨Z1542,Z3577,Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1606,Z3810,(R u1 Z37 1)⟩,⟨Z621,(R (R Z2167 u108 108) u122 122),Z4021,Z621⟩,⟨(R u92 Z1023 92),(R Z2697 u100 100),(R (R Z4130 u43 43) u60 60),(R u92 Z1023 92)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u63 (R Z3237 u59 59) 63),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1728 36),Z3904,(R u65 Z130 65)⟩,⟨Z775,(R (R Z2355 u42 42) u48 48),Z4045,Z775⟩,⟨(R u85 Z1110 85),(R u120 Z2795 120),Z4159,(R u85 Z1110 85)⟩,⟨(R u92 (R Z1445 u76 76) 92),Z3433,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩⟩,⟨⟨Z369,(R u101 Z1895 101),Z3964,Z369⟩,⟨(R Z824 u76 76),(R (R Z2485 u110 110) u128 128),Z4071,(R Z824 u76 76)⟩,⟨(R Z1206 u56 56),(R u121 Z2935 121),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1511,Z3517,Z1511,Z1511⟩⟩,⟨⟨Z504,(R u101 Z2000 101),Z3992,Z504⟩,⟨Z924,(R Z2616 u59 59),(R Z4098 u60 60),Z924⟩,⟨(R u121 Z1274 121),(R u121 Z3041 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1547,Z3616,Z1547,Z1547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z1644 92),Z3839,(R u65 Z68 65)⟩,⟨(R Z665 u69 69),(R Z2218 u108 108),Z4029,(R Z665 u69 69)⟩,⟨(R u85 Z1064 85),(R u101 (R u85 Z2736 85) 101),(R Z4135 u48 48),(R u85 Z1064 85)⟩,⟨(R u92 Z1422 92),Z3319,(R u92 Z1422 92),(R u92 Z1422 92)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1761 u100 100),Z3916,(R (R Z191 u76 76) u100 100)⟩,⟨(R u12 Z782 12),Z2409,Z4051,(R u12 Z782 12)⟩,⟨(R u21 Z1131 21),(R u120 Z2838 120),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1470,Z3454,Z1470,Z1470⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1932 101),(R Z3971 u43 43),(R u65 Z434 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2516 121),Z4077,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u120 Z1218 120),(R u121 Z2939 121),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1518,Z3545,Z1518,Z1518⟩⟩,⟨⟨(R u12 Z513 12),(R u120 Z2047 120),(R Z3998 u43 43),(R u12 Z513 12)⟩,⟨Z945,Z2642,(R (R Z4115 u42 42) u48 48),Z945⟩,⟨(R Z1309 u28 28),(R u63 (R u57 Z3118 57) 63),(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨(R u63 Z1563 63),Z3672,(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2666092 ok2666092)
