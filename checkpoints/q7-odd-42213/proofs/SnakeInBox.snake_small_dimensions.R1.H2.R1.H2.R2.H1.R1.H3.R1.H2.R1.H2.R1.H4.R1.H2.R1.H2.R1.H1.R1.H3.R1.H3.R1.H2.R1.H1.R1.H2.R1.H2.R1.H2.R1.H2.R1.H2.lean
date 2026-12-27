import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2614022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 57349) (lf 57349)) (lf 1433763) (lf 5436448837) (lf 2056427)) (node (node (lf 9887797121271134814221) (lf 13087522846) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 8855301943827497320616) (lf 14698602707) (lf 679987)) (node (node (lf 270345) (lf 131953475846196) (lf 270345) (lf 270345)) (lf 139101174472877) (lf 68725987057755) (lf 1153061709118554334)) (node (node (lf 123708011454609) (lf 15772467302) (lf 123708011454609) (lf 123708011454609)) (lf 11953832472922519257092) (lf 123710025212121) (lf 3424565))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (lf 12684992653) (lf 7449747535) (lf 62129856897103)) (node (node (lf 113811198713999) (lf 12886237248) (lf 113811198713999) (lf 113811198713999)) (lf 103915996995733) (lf 990910679573102740) (lf 17181769944)) (node (node (lf 85837127663781805736230924) (lf 13423370312) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11732417495893935505438) (lf 139103053766813) (lf 17249050817)) (node (lf 99517413531813) (lf 56629748359175) (lf 129757540286628) (lf 3178821))) (node (node (node (lf 1105927) (lf 109960827043856) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 62128917192783) (lf 9372026984762365821102)) (node (node (lf 1269907) (lf 1335403) (lf 1269907) (lf 1269907)) (lf 4228358203) (lf 48934106603593) (lf 17114816699)) (node (node (lf 12819112095) (lf 17047249022) (lf 12819112095) (lf 12819112095)) (lf 17114325167) (lf 69825498701911) (lf 3514795)) (node (lf 11342766215) (lf 44535120453701) (lf 1071984270166999238) (lf 3391829))) (node (node (node (lf 2751537157) (lf 109961632350236) (lf 2751537157) (lf 2751537157)) (lf 91880723694654925561987088) (lf 132505178579089) (lf 141303419347121)) (node (node (lf 117110136283283) (lf 126455112319016) (lf 117110136283283) (lf 117110136283283)) (lf 68723839311917) (lf 15101272265) (lf 141304224522429)) (node (node (lf 4362346525) (lf 138552693194836) (lf 4362346525) (lf 4362346525)) (lf 869299194305052832) (lf 140202833862815) (lf 3309861)) (node (lf 792726454291169416) (lf 7969930299079227113608) (lf 128108608430249) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (lf 1925307) (lf 6241755205) (lf 13429734148749316948012)) (node (node (lf 112710479126669) (lf 123155906297886) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 102762089264516544363790356) (lf 2056371)) (node (node (lf 50029859676187) (lf 13087801408) (lf 50029859676187) (lf 50029859676187)) (lf 139100905971869) (lf 53332555767837) (lf 1148555359906676926)) (node (node (lf 1008911880453062800) (lf 16107044971) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 117111478853765) (lf 8302034753247350751392) (lf 3440955))) (node (node (node (lf 78582687194285503361908741) (lf 3408255) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1433647) (lf 14027448519) (lf 69826438291535)) (node (node (lf 44531361898505) (lf 13422362659) (lf 44531361898505) (lf 44531361898505)) (lf 99517749035156) (lf 12618104422856315822162) (lf 17181769944)) (node (node (lf 121506840682637) (lf 14362894422) (lf 121506840682637) (lf 121506840682637)) (lf 106115691405471) (lf 139103322218653) (lf 17248821441)) (node (lf 12148088997) (lf 127007486189767) (lf 57731273252903) (lf 3424585))) (node (node (node (lf 9597689991) (lf 126453501706256) (lf 9597689991) (lf 9597689991)) (lf 16040583343) (lf 62128917192781) (lf 62129856913489)) (node (node (lf 1946329107) (lf 16912449571) (lf 1946329107) (lf 1946329107)) (lf 12685107379) (lf 5973401673) (lf 68727329366077)) (node (node (lf 14966579355) (lf 126457259802696) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 69825498701855) (lf 3326221)) (node (lf 15503581351) (lf 99135754527523827993837576) (lf 1071983720075411622) (lf 3539285))) (node (node (node (lf 4899282953) (lf 126454307012636) (lf 4899282953) (lf 4899282953)) (lf 106114751783057) (lf 8265082710607389065360) (lf 9445818463007429755056)) (node (node (lf 117110136283269) (lf 138549740404776) (lf 117110136283269) (lf 117110136283269)) (lf 68723570745373) (lf 6241869851) (lf 1139548160517701820)) (node (node (lf 4362346513) (lf 14362173526) (lf 4362346513) (lf 4362346513)) (lf 1153027620096835744) (lf 140202699579599) (lf 3375401)) (node (lf 1044931881915957384) (lf 8560262142083443753096) (lf 1908905) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 15906513101) (lf 139104396091565)) (node (node (lf 918828892453707908) (lf 131951999451166) (lf 918828892453707908) (lf 918828892453707908)) (lf 12148170899) (lf 121510330785941) (lf 137454121795762)) (node (node (lf 10404369013426501148690) (lf 123158187999296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9298023808194401632412) (lf 68725718556749) (lf 141304359002305)) (node (node (lf 417827) (lf 17046683755) (lf 417827) (lf 417827)) (lf 13758931077) (lf 15638225061) (lf 3309887))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 4228243495) (lf 14966972615) (lf 132507192058031)) (node (node (lf 7674566190327676371080) (lf 14362001443) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466535) (lf 14564384979) (lf 8389615707)) (node (node (lf 8117414157133615939732) (lf 15436636262) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 17114341567) (lf 139103053652125) (lf 3227907)) (node (lf 11611185285) (lf 127007083520135) (lf 108202919607636519910162470) (lf 3195211))) (node (node (node (lf 1171591) (lf 139647641436176) (lf 1171591) (lf 1171591)) (lf 35737416622097) (lf 62128917192721) (lf 13577312605488510992464)) (node (node (lf 3557007381) (lf 98967321215016) (lf 3557007381) (lf 3557007381)) (lf 12819325083) (lf 6510288969) (lf 14020088513050675216444)) (node (node (lf 1318945) (lf 138551887888456) (lf 1318945) (lf 1318945)) (lf 11806208975238779502624) (lf 69825364418591) (lf 3473689)) (node (lf 3288670247) (lf 128106595147973) (lf 57731273269289) (lf 3473751))) (node (node (node (lf 92918464454789) (lf 138548935098396) (lf 92918464454789) (lf 92918464454789)) (lf 97318390276241) (lf 5839167571) (lf 958547)) (node (node (lf 1302675) (lf 13087703092) (lf 1302675) (lf 1302675)) (lf 139101174472891) (lf 14832853203) (lf 14093884496544902529086)) (node (node (lf 88521357631633) (lf 139652339056726) (lf 88521357631633) (lf 88521357631633)) (lf 811075) (lf 8265145767599913156766) (lf 3195179)) (node (lf 483375) (lf 1794253) (lf 132506789159081) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 13758931085) (lf 15906480301)) (node (node (lf 96216999387271) (lf 11275624488) (lf 96216999387271) (lf 96216999387271)) (lf 3557187605) (lf 990910679573217476) (lf 8523800679)) (node (node (lf 981886983818403986) (lf 131954281152576) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823350956079) (lf 105181121517887267174711324) (lf 141304358904033)) (node (node (lf 1466531) (lf 139654889193596) (lf 1466531) (lf 1466531)) (lf 47834058006599) (lf 15637979301) (lf 3408193))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (lf 91277957943850287122137102) (lf 16040714383) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 15435874339) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 532533) (lf 14430134471) (lf 17114833147)) (node (node (lf 52231030448159) (lf 16107724912) (lf 52231030448159) (lf 52231030448159)) (lf 12819325087) (lf 53332690034775) (lf 3350935)) (node (lf 10846892702916925472774) (lf 8486430125394151096454) (lf 131407277777063) (lf 3342667))) (node (node (node (lf 13356032135) (lf 92369446043676) (lf 13356032135) (lf 13356032135)) (lf 62126769446957) (lf 132505178595473) (lf 13577312604388730732592)) (node (node (lf 5704687637) (lf 109962437656616) (lf 5704687637) (lf 5704687637)) (lf 68723839311931) (lf 15101272279) (lf 141304224768221)) (node (node (lf 6509830175) (lf 126458065109076) (lf 6509830175) (lf 6509830175)) (lf 106115557105825) (lf 140202833862875) (lf 3391773)) (node (lf 89464347790445215167578120) (lf 119311039013061) (lf 15638257833) (lf 3277149))) (node (node (node (lf 900812293645844612) (lf 92369580261406) (lf 900812293645844612) (lf 900812293645844612)) (lf 106114751733905) (lf 5839151123) (lf 1007699)) (node (node (lf 1761415) (lf 123157382692916) (lf 1761415) (lf 1761415)) (lf 106115557138605) (lf 14698569883) (lf 115457101795695841518534718)) (node (node (lf 123708011454623) (lf 131956428636256) (lf 123708011454623) (lf 123708011454623)) (lf 1859779) (lf 12986944728738600517712) (lf 3522863)) (node (lf 1433773) (lf 1925327) (lf 1007723) (lf 3309933))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (lf 1532079) (lf 6241787981) (lf 1941613)) (node (node (lf 86321394720901) (lf 109961766567966) (lf 86321394720901) (lf 86321394720901)) (lf 8855234388183685070992) (lf 8043744303020015894674) (lf 111830139851395718072385586)) (node (node (lf 1261056276323008520) (lf 138550545711156) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 139101174472861) (lf 68725718605909) (lf 1153061709118554302)) (node (node (lf 1008894837821505680) (lf 131956831289446) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 11953868503918561476612) (lf 123710025179345) (lf 3506485))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (lf 15906349229) (lf 6375989319) (lf 62129856897071)) (node (node (lf 927837191354310790) (lf 548899) (lf 927837191354310790) (lf 927837191354310790)) (lf 103915996881045) (lf 1761367) (lf 2097384)) (node (node (lf 103914386186389) (lf 14227767363) (lf 103914386186389) (lf 103914386186389)) (lf 11732696719620923932702) (lf 139103322218709) (lf 141304224555201)) (node (lf 95119098552453) (lf 56630687948871) (lf 129757942939812) (lf 3227973))) (node (node (node (lf 1006706695) (lf 116557896908816) (lf 1006706695) (lf 1006706695)) (lf 11745419407) (lf 53331750412305) (lf 1974385)) (node (node (lf 1728659) (lf 1925283) (lf 1728659) (lf 1728659)) (lf 4228341787) (lf 5973401685) (lf 16846119099)) (node (node (lf 14966595743) (lf 116561655005256) (lf 14966595743) (lf 14966595743)) (lf 17114325151) (lf 53332690001951) (lf 3547567)) (node (lf 15503532199) (lf 40136939708425) (lf 1071984270166999206) (lf 3424597))) (node (node (node (lf 4899020805) (lf 116558702215196) (lf 4899020805) (lf 4899020805)) (lf 106114751783081) (lf 123709085524113) (lf 141303419117745)) (node (node (lf 99516339626117) (lf 11275165736) (lf 99516339626117) (lf 99516339626117)) (lf 68723839311901) (lf 1008925627905638600) (lf 1153060609606910172)) (node (node (lf 6509830173) (lf 139652204838996) (lf 6509830173) (lf 6509830173)) (lf 1153027620231151792) (lf 140202699612375) (lf 3326245)) (node (lf 1044931881915957412) (lf 8560226109437932765320) (lf 1974505) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (lf 1053944579064430754) (lf 7315497029) (lf 13429788191944845393964)) (node (node (lf 95118293049477) (lf 126454441230366) (lf 95118293049477) (lf 95118293049477)) (lf 3557187603) (lf 102762974726248130400632852) (lf 1859795)) (node (node (lf 10404224882845128286226) (lf 109964048269376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100905906333) (lf 68725987057741) (lf 17249067261)) (node (node (lf 1335331) (lf 16108052592) (lf 1335331) (lf 1335331)) (lf 13490495621) (lf 9445746397716005126304) (lf 3178813))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (lf 3288719399) (lf 14966989007) (lf 69826438291503)) (node (node (lf 26939175837705) (lf 13423108168) (lf 26939175837705) (lf 26939175837705)) (lf 846776247694688404) (lf 12618104419557713788998) (lf 17181769944)) (node (node (lf 103914386137229) (lf 15033172035) (lf 103914386137229) (lf 103914386137229)) (lf 140200686117051) (lf 139103053717709) (lf 9482770506746634698944)) (node (lf 11342749829) (lf 113812943986823) (lf 61029808365607) (lf 3457353))) (node (node (node (lf 1122439) (lf 15771762704) (lf 1122439) (lf 1122439)) (lf 16040452239) (lf 62128917192777) (lf 62129722695761)) (node (node (lf 3556941843) (lf 16912769148) (lf 3556941843) (lf 3556941843)) (lf 12685107355) (lf 53332287332425) (lf 68726792364093)) (node (node (lf 12819095695) (lf 13422649416) (lf 12819095695) (lf 12819095695)) (lf 4362592317) (lf 69825364451415) (lf 3326223)) (node (lf 15503515783) (lf 99135754527527676485877768) (lf 1908841) (lf 3359063))) (node (node (node (lf 92918464454791) (lf 10469859356) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607919) (lf 8855378520966094717072) (lf 974965)) (node (node (lf 810733704834072708) (lf 139649252048936) (lf 810733704834072708) (lf 810733704834072708)) (lf 95507501207548606221221916) (lf 6376087579) (lf 1153060608667254972)) (node (node (lf 6509830161) (lf 15772336214) (lf 6509830161) (lf 6509830161)) (lf 565315) (lf 122609976598687) (lf 3408169)) (node (lf 1044931881915941000) (lf 12175328519692063703106) (lf 15638012073) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 7315234829) (lf 14027432077) (lf 132507057627309)) (node (node (lf 9961593097067841052678) (lf 138549069316126) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 1532083) (lf 121510599237829) (lf 8389566549)) (node (node (lf 87421711769747) (lf 126456722931776) (lf 87421711769747) (lf 87421711769747)) (lf 9298010295745849426076) (lf 68725718556701) (lf 17249067249)) (node (node (lf 811043) (lf 17047576702) (lf 811043) (lf 811043)) (lf 14295801989) (lf 15235326117) (lf 3326271))) (node (node (node (lf 10000375941) (lf 85771570872336) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 16040714439) (lf 140203907735759)) (node (node (lf 7674638247921714299016) (lf 14362632278) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1564839) (lf 14967054551) (lf 8389615675)) (node (node (lf 8117414157133615939724) (lf 1597547) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691307167) (lf 8265136760400524181660) (lf 3252619)) (node (lf 12148056197) (lf 127008023109831) (lf 108203214755541699262988326) (lf 3244363))) (node (node (node (lf 11208351879) (lf 86871887822876) (lf 11208351879) (lf 11208351879)) (lf 62126769446959) (lf 101553901283135817486237712) (lf 13577312605488510992432)) (node (node (lf 5704491029) (lf 105564391079976) (lf 5704491029) (lf 5704491029)) (lf 16845889723) (lf 119311441764553) (lf 14020088513050138345532)) (node (node (lf 2214846493) (lf 139651399532616) (lf 2214846493) (lf 2214846493)) (lf 106115691421873) (lf 69825364353055) (lf 3522841)) (node (lf 7046766629) (lf 110514274869385) (lf 62129453998121) (lf 3490135))) (node (node (node (lf 110512261111941) (lf 139648446742556) (lf 110512261111941) (lf 110512261111941)) (lf 132503030833321) (lf 6107603027) (lf 1007735)) (node (node (lf 1761427) (lf 109963242962996) (lf 1761427) (lf 1761427)) (lf 103916399665309) (lf 16846135515) (lf 14093884496544902398014)) (node (node (lf 106113677910173) (lf 126458870415456) (lf 106113677910173) (lf 106113677910173)) (lf 1614019) (lf 9371954918371161129118) (lf 3244331)) (node (lf 876591) (lf 1925325) (lf 15638012073) (lf 3457383)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 15906611405) (lf 9298240007368015970476)) (node (node (lf 113809185431687) (lf 12080021539) (lf 113809185431687) (lf 113809185431687)) (lf 4094074901) (lf 990910679573217428) (lf 8523800663)) (node (node (lf 981886983952621714) (lf 138551351017536) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956063) (lf 123709890977949) (lf 141304358772929)) (node (lf 1859747) (lf 56630151028807) (lf 129757943185604) (lf 3506497))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 1712209) (lf 131407143362735)) (node (node (lf 1812111379) (lf 15436374118) (lf 1812111379) (lf 1812111379)) (lf 434217) (lf 999917878962176198) (lf 16980599003)) (node (node (lf 52231030431771) (lf 16912449603) (lf 52231030431771) (lf 52231030431771)) (lf 17114325179) (lf 69825498701915) (lf 3391749)) (node (lf 11745435815) (lf 8486466154191170060422) (lf 128108608413863) (lf 3457359))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (lf 62126769446953) (lf 132505178579145) (lf 141303419363565)) (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (lf 68723570860085) (lf 14564384969) (lf 141304224768189)) (node (node (lf 53328528793617) (lf 14227955796) (lf 53328528793617) (lf 53328528793617)) (lf 141300197728433) (lf 140202833862871) (lf 3522845)) (node (lf 97318121824421) (lf 119310502109321) (lf 16175145191) (lf 3211615))) (node (node (node (lf 1155085) (lf 98966650126366) (lf 1155085) (lf 1155085)) (lf 132504104607913) (lf 14430150867) (lf 1007667)) (node (node (lf 117658348568710) (lf 126455917625396) (lf 117658348568710) (lf 117658348568710)) (lf 106115557138589) (lf 9224371956933029675162) (lf 141304358985967)) (node (node (lf 106113677893777) (lf 138553498501216) (lf 106113677893777) (lf 106113677893777)) (lf 1613893) (lf 12986944728738600517664) (lf 3178801)) (node (lf 1417379) (lf 1794243) (lf 1941739) (lf 3342701))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (lf 1925295) (lf 7315529805) (lf 68727060930637)) (node (node (lf 95117487743109) (lf 116558836432926) (lf 95117487743109) (lf 95117487743109)) (lf 8855301943827497320592) (lf 1744981) (lf 2056419)) (node (node (lf 17044376608787) (lf 139650057355316) (lf 17044376608787) (lf 17044376608787)) (lf 103915996946589) (lf 53332555767885) (lf 1153061709118423230)) (node (node (lf 1008911880453079196) (lf 138553901154406) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 13758963909) (lf 123710025179297) (lf 3522869))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (lf 15906218125) (lf 7449731087) (lf 69826572574799)) (node (node (lf 1187857) (lf 1597475) (lf 1187857) (lf 1187857)) (lf 103366241173668) (lf 103367511432038939215151174) (lf 2097368)) (node (node (lf 121506572230797) (lf 14228676692) (lf 121506572230797) (lf 121506572230797)) (lf 11732696719620923834398) (lf 123709890928797) (lf 17248952545)) (node (lf 11611218085) (lf 56630687883271) (lf 1892455) (lf 3375433))) (node (node (node (lf 4764803079) (lf 117657408552976) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 53331750395977) (lf 62129856946281)) (node (node (lf 14161240211) (lf 16107044899) (lf 14161240211) (lf 14161240211)) (lf 94905178124558541550665754) (lf 53332287348809) (lf 9372081034554964132026)) (node (node (lf 10671579279) (lf 117661166649416) (lf 10671579279) (lf 10671579279)) (lf 140200551768223) (lf 69825498701903) (lf 3383707)) (node (lf 127004935774343) (lf 99135754527527676485877828) (lf 1044962122311188646) (lf 3473749))) (node (node (node (lf 2751602697) (lf 117658213859356) (lf 2751602697) (lf 2751602697)) (lf 97318524493969) (lf 132506252353681) (lf 9445818464107210014928)) (node (node (lf 117108525670533) (lf 15771959336) (lf 117108525670533) (lf 117108525670533)) (lf 68723570810925) (lf 6376104027) (lf 1153060609606910140)) (node (node (lf 53328528777233) (lf 123159664394326) (lf 53328528777233) (lf 53328528777233)) (lf 1153027620231151776) (lf 122610245099679) (lf 3227943)) (node (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 16175145161) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 7315628109) (lf 16980517101)) (node (node (lf 112710479093893) (lf 10604077086) (lf 112710479093893) (lf 112710479093893)) (lf 1482931) (lf 102762974708232082422267924) (lf 1859763)) (node (node (lf 10404368998033204142098) (lf 116561118134336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 7084401006900703232156) (lf 53332555702301) (lf 141304359002353)) (node (node (lf 303139) (lf 16912449643) (lf 303139) (lf 303139)) (lf 14295867589) (lf 1859683) (lf 3211583))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 16040730831) (lf 140203907735783)) (node (node (lf 97316511015053) (lf 14227767331) (lf 97316511015053) (lf 97316511015053)) (lf 103366241058964) (lf 12618104422856315822150) (lf 2056315)) (node (node (lf 6936696433977169445004) (lf 15033983072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953575599) (lf 121510330736797) (lf 3162371)) (node (lf 99517413499013) (lf 127008023060679) (lf 108203214782563847118798918) (lf 3490121))) (node (node (node (lf 11208302727) (lf 131951059927056) (lf 11208302727) (lf 11208302727)) (lf 8781505959783715618958) (lf 53331750363153) (lf 62129722499121)) (node (node (lf 5704425491) (lf 17046683683) (lf 5704425491) (lf 5704425491)) (lf 16845873339) (lf 6510288981) (lf 14020088513050675347548)) (node (node (lf 14966579343) (lf 15772221512) (lf 14966579343) (lf 14966579343)) (lf 35738356260897) (lf 69825364451359) (lf 3375385)) (node (lf 8486285992611741450374) (lf 99135754527527676485861384) (lf 62129454243913) (lf 3408215))) (node (node (node (lf 110510650499207) (lf 15771861020) (lf 110510650499207) (lf 110510650499207)) (lf 132503030849681) (lf 8855446076609906966672) (lf 1007733)) (node (node (lf 954848892909928580) (lf 105565196386356) (lf 954848892909928580) (lf 954848892909928580)) (lf 106115557187765) (lf 104576584825608357357961242) (lf 2089087)) (node (node (lf 6510092321) (lf 131955757547606) (lf 6510092321) (lf 6510092321)) (lf 581699) (lf 140202699514015) (lf 3457321)) (node (lf 368675) (lf 1695949) (lf 16175145161) (lf 3359079)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 14832738501) (lf 16980484301)) (node (node (lf 9961593105863934074886) (lf 139648580960286) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1466515) (lf 121510599237781) (lf 8389566517)) (node (node (lf 102815008792731) (lf 12885778496) (lf 102815008792731) (lf 102815008792731)) (lf 1564735) (lf 68725718491165) (lf 17249067233)) (node (node (lf 1351843) (lf 138554572243056) (lf 1351843) (lf 1351843)) (lf 7822338331541218279556) (lf 15906709701) (lf 3350935))) (node (node (node (lf 11074117765) (lf 86871082516496) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 13893165199) (lf 140203907735727)) (node (node (lf 7674638256168252850316) (lf 15033172003) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12752142502) (lf 14564384967) (lf 8523833435)) (node (node (lf 8117414157133615890572) (lf 1925315) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 140200686117039) (lf 9298167940976811278492) (lf 3293443)) (node (lf 6641602578041397330052) (lf 127008023044231) (lf 108203214782563847118569510) (lf 3260747))) (node (node (node (lf 1368199) (lf 10469269532) (lf 1368199) (lf 1368199)) (lf 62125695688721) (lf 132505178595529) (lf 13577312605488510795824)) (node (node (lf 3556941829) (lf 11274838056) (lf 3556941829) (lf 3556941829)) (lf 9224227824150620029082) (lf 14564384981) (lf 114852565098911132447113276)) (node (node (lf 2214846481) (lf 117661971955796) (lf 2214846481) (lf 2214846481)) (lf 141300197744829) (lf 105784551419033653416149022) (lf 3293467)) (node (lf 3288670217) (lf 119310502125705) (lf 16175145191) (lf 3539287))) (node (node (node (lf 110512261177481) (lf 10603487262) (lf 110512261177481) (lf 110512261177481)) (lf 106114751766673) (lf 5704933395) (lf 974931)) (node (node (lf 1302663) (lf 116560312827956) (lf 1302663) (lf 1302663)) (lf 139100906021045) (lf 14832853147) (lf 14093884496544365527102)) (node (node (lf 123705863954589) (lf 15033262176) (lf 123705863954589) (lf 123705863954589)) (lf 1630403) (lf 1843297) (lf 3309867)) (node (lf 483363) (lf 1695939) (lf 893035) (lf 3506535)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 15906480269) (lf 1957999)) (node (node (lf 96217938927759) (lf 12080930868) (lf 96217938927759) (lf 96217938927759)) (lf 93091568025196665124454420) (lf 972894631594852500) (lf 7986798679)) (node (node (lf 1286173) (lf 139650862661696) (lf 1286173) (lf 1286173)) (lf 69823216705567) (lf 139103053766869) (lf 17249050865)) (node (lf 1351717) (lf 56630687899719) (lf 129757943185572) (lf 3522881))) (node (node (node (lf 13221798021) (lf 105562780467216) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 53331750412361) (lf 140203773255855)) (node (node (lf 1220755) (lf 876579) (lf 1220755) (lf 1220755)) (lf 532521) (lf 1777753) (lf 16980598971)) (node (node (lf 10551960982613844549658) (lf 16913031292) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 140200551866527) (lf 53332690034719) (lf 3416479)) (node (lf 96218610196615) (lf 8486466157489704943750) (lf 131407143526567) (lf 3178833))) (node (node (node (lf 2751537159) (lf 105563585773596) (lf 2751537159) (lf 2751537159)) (lf 62125695639569) (lf 114912724066449) (lf 132507192107185)) (node (node (lf 99516339626131) (lf 117659019165736) (lf 99516339626131) (lf 99516339626131)) (lf 68723570860061) (lf 15101272277) (lf 139105067180221)) (node (node (lf 53330676293663) (lf 15772319828) (lf 53330676293663) (lf 53330676293663)) (lf 141300197728417) (lf 123710025162911) (lf 3522847)) (node (lf 128104984289447) (lf 128107668971721) (lf 15638257865) (lf 3318163))) (node (node (node (lf 15944059559941) (lf 105563719991326) (lf 15944059559941) (lf 15944059559941)) (lf 132503030800529) (lf 14698586323) (lf 811091)) (node (node (lf 270357) (lf 12080472116) (lf 270357) (lf 270357)) (lf 139101174472885) (lf 1810525) (lf 141304358985951)) (node (node (lf 123705863938193) (lf 139653010145376) (lf 123705863938193) (lf 123705863938193)) (lf 46734412161093) (lf 12986944728738332016672) (lf 3375413)) (node (lf 1532077) (lf 1925339) (lf 1958123) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532067) (lf 5436448781) (lf 68727060930605)) (node (node (lf 95118293082253) (lf 117658348077086) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 102762974726248130400632900) (lf 2056403)) (node (node (lf 32437673631771) (lf 12885450816) (lf 32437673631771) (lf 32437673631771)) (lf 139100905971885) (lf 68725987057749) (lf 1153061708313116862)) (node (node (lf 1008911880453079184) (lf 139653412798566) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14295834821) (lf 141302345441489) (lf 3227961))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 100949364644900102929432590) (lf 69826572574767)) (node (node (lf 26939175854089) (lf 1597603) (lf 26939175854089) (lf 26939175854089)) (lf 103366241173652) (lf 12617996333166656897094) (lf 1900760)) (node (node (lf 103914654638229) (lf 14362001475) (lf 103914654638229) (lf 103914654638229)) (lf 12953575611) (lf 123709890863261) (lf 17248952513)) (node (lf 99517145063557) (lf 118211393167559) (lf 61029942616135) (lf 3408201))) (node (node (node (lf 4765048839) (lf 123154966773776) (lf 4765048839) (lf 4765048839)) (lf 12819226767) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (lf 12819341499) (lf 6510288983) (lf 2072701)) (node (node (lf 12819095707) (lf 123158724870216) (lf 12819095707) (lf 12819095707)) (lf 9371810785588751483038) (lf 53332689936415) (lf 3178765)) (node (lf 11745419399) (lf 99135164195684672269221896) (lf 1071984270166769830) (lf 3490133))) (node (node (node (lf 4899086345) (lf 123155772080156) (lf 4899086345) (lf 4899086345)) (lf 132503030849705) (lf 8855446076609906966728) (lf 8892402629997261095088)) (node (node (lf 117110136348821) (lf 131952670539816) (lf 117110136348821) (lf 117110136348821)) (lf 68723570810909) (lf 6241869907) (lf 1153060609606779068)) (node (node (lf 53330676293661) (lf 126458199326806) (lf 53330676293661) (lf 53330676293661)) (lf 1153027620231053472) (lf 140202699612319) (lf 3309863)) (node (lf 1044928033423917192) (lf 8560262142083443769480) (lf 1908937) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 3020201997) (lf 14027432133) (lf 16175177901)) (node (node (lf 918828891648401540) (lf 15771877406) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 102762974726248130400518164) (lf 1728691)) (node (node (lf 10404369013426366930962) (lf 117660629778496) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9298023808194401697964) (lf 68725987057693) (lf 141304359002337)) (node (node (lf 319523) (lf 16913358972) (lf 319523) (lf 319523)) (lf 117111747289221) (lf 1892579) (lf 3277119))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 14027448463) (lf 132507192058063)) (node (node (lf 6493974569610265067656) (lf 14228414548) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1564851) (lf 119311441748167) (lf 8523849851)) (node (node (lf 8117288054694580748428) (lf 15435874371) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953575583) (lf 139103053717661) (lf 3187075)) (node (lf 12148121765) (lf 118210990497927) (lf 108203214782563847118798886) (lf 3162443))) (node (node (node (lf 13355786375) (lf 138548129792016) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 62127843385361) (lf 62129454063665)) (node (node (lf 46731190509587) (lf 17046986878) (lf 46731190509587) (lf 46731190509587)) (lf 12819325107) (lf 5973385289) (lf 14020088513050675347516)) (node (node (lf 8191210140627843104910) (lf 131954818023496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4362575921) (lf 69825364418639) (lf 3408153)) (node (lf 1384489) (lf 119310502125765) (lf 62129454243881) (lf 3424599))) (node (node (node (lf 110512261111943) (lf 131951865233436) (lf 110512261111943) (lf 110512261111943)) (lf 106114751766697) (lf 1728595) (lf 958563)) (node (node (lf 954862087049461892) (lf 12080144436) (lf 954862087049461892) (lf 954862087049461892)) (lf 106115557187741) (lf 14967087323) (lf 14093884496544902529118)) (node (node (lf 53330676293649) (lf 138552827412566) (lf 53330676293649) (lf 53330676293649)) (lf 680003) (lf 9371954918371161194702) (lf 3162411)) (node (lf 385059) (lf 1679555) (lf 16175145129) (lf 3408231)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 15906480325) (lf 16980484269)) (node (node (lf 87420906365063) (lf 11274616867) (lf 87420906365063) (lf 87420906365063)) (lf 1482805) (lf 119311307415701) (lf 7852433461)) (node (node (lf 120407194837147) (lf 15772155968) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956091) (lf 105181121531399715726917660) (lf 17249067201)) (node (node (lf 1368227) (lf 139654083887216) (lf 1368227) (lf 1368227)) (lf 1630279) (lf 15906709669) (lf 3375425))) (node (node (node (lf 13221601413) (lf 10939924496) (lf 13221601413) (lf 13221601413)) (lf 7449468943) (lf 16040845519) (lf 140203773452495)) (node (node (lf 7674638256168252850312) (lf 15033720928) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4362510377) (lf 14967038163) (lf 8523833403)) (node (node (lf 1302559) (lf 16107044931) (lf 1302559) (lf 1302559)) (lf 140200686117023) (lf 1826911) (lf 3326211)) (node (lf 1368103) (lf 7896134315035445444742) (lf 108203214782563297027211302) (lf 3293515))) (node (node (node (lf 1630343) (lf 10940022812) (lf 1630343) (lf 1630343)) (lf 35737416605713) (lf 123709085573265) (lf 13577312605488242360368)) (node (node (lf 5704425477) (lf 13087604776) (lf 5704425477) (lf 5704425477)) (lf 1548349) (lf 123709622509769) (lf 14020088509751603462204)) (node (node (lf 4362346527) (lf 123159530176596) (lf 4362346527) (lf 4362346527)) (lf 141300197744817) (lf 123710025195735) (lf 3326235)) (node (lf 7046832169) (lf 128106595147913) (lf 1908967) (lf 3391835))) (node (node (node (lf 900799099506311300) (lf 10940039198) (lf 900799099506311300) (lf 900799099506311300)) (lf 132504104607917) (lf 6107619411) (lf 1007715)) (node (node (lf 1761439) (lf 117659824472116) (lf 1761439) (lf 1761439)) (lf 139100906021021) (lf 14967070875) (lf 14093884494345342271550)) (node (node (lf 106113677910161) (lf 15772418144) (lf 106113677910161) (lf 106113677910161)) (lf 1728707) (lf 53332555735073) (lf 3326251)) (node (lf 10994736881380318609442) (lf 1794255) (lf 909419) (lf 3178861)))) (node (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (lf 15906218149) (lf 6376005711) (lf 69826572574823)) (node (node (lf 113810124972175) (lf 12885426211) (lf 113810124972175) (lf 113810124972175)) (lf 103915996995749) (lf 990909030104334484) (lf 17248887001)) (node (node (lf 85837127663781805736280084) (lf 13422362691) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216607263) (lf 121510733455517) (lf 17249050849)) (node (lf 10773096719422698307588) (lf 47833655336967) (lf 127558517031076) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 13087408144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 62127843434569) (lf 8855513644349823500462)) (node (node (lf 10403094675) (lf 1925155) (lf 10403094675) (lf 10403094675)) (lf 171528109326376) (lf 53332287348821) (lf 17114816731)) (node (node (lf 10551960982613844549646) (lf 17046683715) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 12819226783) (lf 53332690001999) (lf 3449251)) (node (lf 127005338443943) (lf 1646665) (lf 127008828350631) (lf 3375445))) (node (node (node (lf 4899020807) (lf 13087506460) (lf 4899020807) (lf 4899020807)) (lf 62126769446929) (lf 123709085556881) (lf 141303419363505)) (node (node (lf 117108525670547) (lf 123156577386536) (lf 117108525670547) (lf 117108525670547)) (lf 68723839311925) (lf 14564368585) (lf 141304224653501)) (node (node (lf 2214830097) (lf 131955623329876) (lf 2214830097) (lf 2214830097)) (lf 141300197630113) (lf 140202833862863) (lf 3227941)) (node (lf 128104984289445) (lf 8560262142083443769540) (lf 15638257833) (lf 3375457))) (node (node (node (lf 9887797121270329483268) (lf 10603749406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607889) (lf 14295916691) (lf 811059)) (node (node (lf 172041) (lf 15772057652) (lf 172041) (lf 172041)) (lf 106115557073053) (lf 53332555817045) (lf 141304358887615)) (node (node (lf 123708011454621) (lf 15435915366) (lf 123708011454621) (lf 123708011454621)) (lf 46734143692805) (lf 12986944727638820388896) (lf 3391797)) (node (lf 1925293) (lf 1053962173398220994) (lf 1925347) (lf 3375473))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12921eec3dd08cd 0x12924cdc39d098a 0xab24cec3a30a7e 0x6b607181ad060a) (w 0x267e07181a70559 0x12a24d0c6af0de5 0x87409649a388e2 0x19e4243421d8436)) (q (w 0xcd410549a58d9a 0x19e4379432b8656 0x19d425349a78cea 0x106404744a7895a) (w 0x150c26384a6811f 0x12b62b484ba8833 0x1e944d4c8270f95 0x17441e484a71357))) (q (q (w 0x206c40c49ad873a 0x1b344d8c7e1135f 0x1a4dac57b1367 0x170a02ec05d00c2) (w 0x187c37840618d1a 0x4d4165811a936f 0x26a43a649b9825e 0x157c2ac83fe9377)) (q (w 0x26fe35c86e2937b 0x11c44e0c4c10915 0x271641388249387 0x1b4437989c7902e) (w 0x2726357869b0aa2 0xe2607483890939 0x194436689af1001 0x273638589be9397)))) (q (q (q (w 0x240a4e7c903120a 0x24424e8c9010c1a 0x246a4e9c7210e3e 0x27564e9897b0e52) (w 0xca619483330415 0xcce47984df11e9 0x275e48584df1219 0x1b9a3acc81b0eb1)) (q (w 0x1efa4ecc6b90e22 0x246a4edc7cb104e 0x24724eec7170e16 0x277e4ee89990e42) (w 0x1b9a3d8c8150f61 0x209c3ef49e18d72 0x15f44f2c82513c7 0x1d14405868293cf))) (q (q (w 0x27a638586a89017 0x27ae3f988070fa1 0x1f024f6c5f30d51 0x27c63f089ef9036) (w 0x1f2a4f9c5e911a5 0x27d625289e393c6 0x17124fbc7450ef9 0x1fa43f349f98386)) (q (w 0xd442be879b0fcf 0x27ee40887c28f37 0x1b924fec6790ddd 0x209c3cb49ff8d72) (w 0x28062f686a88f2f 0x246a501c26f0415 0x187c35789190e3a 0x1ffa502c6f70de6))))) (q (q (q (q (w 0x1f743db4a07904e 0x28260fb83eb0eea 0x384505c291054d 0x283e070801a941b) (w 0x123a508c1a10559 0x1dda244c4890ce2 0x82a3bbc1f70e72 0xa341534a138d7a)) (q (w 0x285e10a820a942b 0x16da3bfc81b0efd 0x27c42bf45b78d32 0x286e0e185c69433) (w 0x39c50ec309054d 0x288619d820a943f 0x123a3cbc7971049 0x1fa43e3448f9432))) (q (q (w 0x289638586a29447 0x289e0ca819703cd 0x1bca514c8270fd9 0x183433246b58d6a) (w 0x1dd63ba81f69457 0x7a2503ca071049 0x85c10541c5838a 0x28be4d384a8945b)) (q (w 0x220643b88810035 0x2872518c50f0241 0x3a45074a1d851a 0x28ce28786d0941f) (w 0x1a9a51ac3870939 0x23d251bc4bd0b76 0x1b4251cc8f30996 0x10442cd4a3b8ce6)))) (q (q (q (w 0x28fe36c8690947b 0x258a520c38d0931 0x186a521c90d0e2e 0xe1c2cf4a45882e) (w 0x1b0e3618690948f 0x28d2524c4df0d4d 0x16ec5244a4b89be 0x293e40887ce949b)) (q (w 0x294e2528a519056 0x1f8c52ac8110f51 0x15f452cc3cb14af 0x297635c870094b7) (w 0x129a52fc80f0e61 0x298e3a28a618f96 0x166c2cf821f0c35 0x86410f81ea94cb))) (q (q (w 0xc1c1054a678c36 0x29ae1538a6985ea 0xfac0038a5f0f65 0x29b630186ce94bf) (w 0x1b424d9c9b30af1 0x1b42537c73d1032 0x29ce2bf8a719362 0xaa253ac80f0f65)) (q (w 0x15042524a77851a 0x1e9a53dc69b14f3 0x7aa53ec7c11036 0x18542ce4a7f80e2) (w 0x2a0e0d782a49503 0x82a542c4b50d4d 0x167217bc2f70616 0x2794379430b8352)))))) (q (q (q (q (q (w 0xc6c2a4857d150f 0x1cde39c87369513 0x167c10c86611489 0x1ce60d4859d03d6) (w 0xa9c07180dd0035 0x2a2e1498690948b 0x20bc546c7e70af1 0x2a463f487d2951f)) (q (w 0xe0639787a10701 0x282a549c3eb0f5e 0x37450e4a0b81ba 0x2a5e0718a1c952b) (w 0x15ec368834d1341 0x1cfc3ef88171056 0x12943e587cf0e8a 0x1a4c35784710d36))) (q (q (w 0x2ec085434d8a0e 0x42e33e848c8177 0x1a5c28480db0915 0x2a6e1bd859e9533) (w 0x15f254ec6af0da1 0x26c42bf4a9f8896 0x27d64fa857a9543 0x15ea551c5bb0d45)) (q (w 0x20743664aa593e2 0x2a9e24587c30e7e 0x15fa554c0b71079 0x11c42454aab8896) (w 0x29c6538857a955b 0x1a82557c9e30af5 0xaec46d4ab189aa 0x82a559c8f50386)))) (q (q (q (w 0x137c46c4ab58d82 0x2ae630386ce956f 0x1d4a55dc7e90f59 0xbfc19447538e86) (w 0x2af60b9836906ce 0x216a55fc4510af9 0x10ec2bf4ac181a6 0x2b164fd881c9587)) (q (w 0x180c1bd86cd0912 0x2b1e349859d0b3e 0x2b2636886790915 0x1cfc3a0881d0f8e) (w 0x1a3c0c7810f06 0x1e023c1c7330e62 0x180c2cd47818d26 0x122c4ed8a789597))) (q (q (w 0xd8a53cc4710d36 0x1992566c2410476 0xb5c3684acf88d2 0x1b0e24086c295a3) (w 0x168a569c40b0d99 0x1fdc30441db83b6 0x2b561f587af0e5e 0x234256bc28d0549)) (q (w 0x6a56cc2bd0386 0x6fc1054adb8522 0x2a162dd8a8495bb 0x2b7e22585d30795) (w 0x4540994ae180d2 0x1d0e3a1878495c7 0x15fa3c2c1af15ad 0xaf44764ae594ae))))) (q (q (q (q (w 0x2ba615c88d095cf 0xae44854aeb91a6 0x1dce3b981f695db 0x1a4c3398675154d) (w 0x2bc633c86cc95df 0x23aa579c1c311b1 0xfaa57ac2bd0386 0xbb41054af78f66)) (q (w 0xc14179820a85db 0xa9c0d38ada95f3 0x2be442e4adb855a 0x19e43684afb922e) (w 0x1f0440c848715fb 0x201c4024aff8e7a 0x2652580c7e5100b 0x265a581c70b0e26))) (q (q (w 0x2c1658189990e3a 0x1afc2b3811709f5 0x2c26069886e960f 0xa9a585c02f00f1) (w 0x1c743514b0d8436 0x2c4639086a2961f 0x1d443d5c8070f55 0x2b0606c8ac09627)) (q (w 0x2c5622584511081 0x123258bc6170b39 0x217258cc59f06f6 0x1d3a58dc16d02c6) (w 0x1cb40034b1d93de 0xaf4474472f8e5e 0x23a2590c1c3163f 0xd82591c2bb0386)))) (q (q (q (w 0x2be45224b25865e 0xe043964a45851a 0x58c2bd4381800e 0x72452288710a12) (w 0x23a415e89df0a82 0x240c4c781970386 0x2c844ef472d9646 0x1f7c3a287cb14f6)) (q (w 0xe5c1ba86a30e5a 0x11c451b85bb00b2 0xd32396ca8512de 0x2f400d434d8a82) (w 0x2b5c15380391643 0x2ad2593c28d1647 0x2c742454ab58c02 0x65c0e48a44963b))) (q (q (w 0x40c23a805c9653 0x1ccc3e187310916 0xfac40e87b30e7e 0x107c29d84490d9a) (w 0xf3c2bd857f1596 0x1abc271816301a6 0x25c44b686a710ca 0x23dc38b87271652)) (q (w 0x237415e82bb121e 0xdd43a787e10386 0x16fc2dd80590aea 0x141c3498485146e) (w 0x22c4493872d1546 0x176542896b12d2 0x138c36683cf1595 0x1c5c4b886a70d5e))))))) (q (q (q (q (q (q (w 0x15d446e82bd121e 0x2a1424285bf0b76 0x1cb455185070d26 0x70c02e873d1032) (w 0x29ec07e8aae80bb 0x1cc6238854114f2 0x1f2c2558acb15dd 0xf3c24587bf0e8a)) (q (w 0x1a9c43984e301a6 0x23ac15d89051652 0x1641ba87171326 0x11c424285bf0b76) (w 0xe5c34987310386 0x1cb4551850700ba 0x1cce2ba8a37150a 0x1f2c40e8a3b0955))) (q (q (w 0x1efc3e187450e7e 0x1cf616b80d30916 0x23b45948b2710ba 0xdd415e82bb122e) (w 0x1a4c02c8197072e 0x1cf442c473f88e2 0x2bac4728b29164e 0x11c40e187330e7e)) (q (w 0x1cb4349850700ba 0x1640cb839706ea 0x2bd44ef405d946e 0x23b4522885c8e5b) (w 0x15ec0b68163122e 0x15041ba87310d2e 0x29ec3e587450fbe 0x23b2398c39708e2)))) (q (q (q (w 0x245c42e82bb1652 0x2162399c1c311a6 0xaf447288d11652 0x1cce0e187330572) (w 0x1cf648782bd11b9 0x72439985090e62 0x1640cb83750386 0x1c84385872d146e)) (q (w 0x1cb636385bb0d46 0x1cc62a08aaf14f5 0x17239fc6b90e05 0x298202eca850e5a) (w 0xaf446d472d8a82 0x1c8448687b38386 0x2ba23e1c05d1546 0x23b251dc1c3057a))) (q (q (w 0x1c84522c8d30576 0x28ee0e18aa31476 0x2b6a530c2bd11d5 0x29840cb81bf14d2) (w 0x1c2c36389df1326 0xdd40cb8059141e 0x105428e83fe94c3 0x135423d849d0936)) (q (w 0x29aa53dc375076e 0x724535c197051a 0xdd40cb8059141e 0x245a542c7c31476) (w 0x1c845428acb857a 0x209c3964a859546 0x2b6e2a0857d0fbe 0x29ec22583b30e7a))))) (q (q (q (q (w 0x239c0b68a4d11b2 0x28dc1cb88d311ca 0xdd40cb8059141e 0x28ec5308a850386) (w 0x2a8c390871d0f86 0x11fc0d9801a8e7b 0x1f7c2bd47c38d22 0x29361c9859e9477)) (q (w 0x6a530c4d50d4d 0xb343e14a7b807a 0x137c1db83f90416 0x1a9c153821b09aa) (w 0x283c0e4828d14ee 0x16ec02c819706ea 0x1d0441047c38b7e 0x1743e187b28e83))) (q (q (w 0x58c2878a3a8f67 0x1cb443187451477 0x1641cb83751652 0x290c2a0895d146e) (w 0x1f0c4b08aa30f66 0x2552396c05d0e7a 0x1f0c2dd86a7096a 0x138a396c72d00ba)) (q (w 0x1cb455943cf879e 0x44c098405d80ba 0x1f0e04380b48f67 0x82c17f808b0269) (w 0x53c00d811501ca 0x2b8443c885901e2 0x129c3e587450f4a 0x65c1cb83750566)))) (q (q (q (w 0x278c2be474580b2 0xe1c24c4a85894e 0x23742a088ea9567 0x11fc14a869095d3) (w 0x2c9e19e870895d7 0x1e941e3837b14c9 0x2b6c3e58101104e 0x15041f683f9094e)) (q (w 0x1c9c48289010896 0x23cc56c88ed0e2e 0x16fc2dd839711ee 0xecc396873d146e) (w 0x13f43a243c78752 0x15e40a8815902c6 0x724473844b0afa 0x1f2c41387df0386))) (q (q (w 0x15d41cb872b094e 0x10c621a843107f2 0x237221ac1c311a5 0x2bcc1d98ae90862) (w 0x1c9c38b81c30752 0xf1c15d82b9086a 0x1a8c02e873d146e 0x29841db43a98b76)) (q (w 0x16ec02e83a906ea 0x16ec02e8a4900b2 0x2bc209846680bb 0x209c3b443a9816e) (w 0x142450c8a98878f 0x1c9c4cb443188e2 0xb9436745bf923a 0x278c2bc472d8c0e)))))) (q (q (q (q (q (w 0x1d1653187de8e7b 0x1ec61f587b10fb5 0x2c9a3edc2cb061d 0xbe41764a198d82) (w 0x28de10d831085db 0x120a531c1b30551 0x194a56cc6910186 0x167256dc6ef140e)) (q (w 0x2472579c59f082e 0x1744be872915ea 0xaf446f4af59546 0x17438b89110386) (w 0x2a8e5518af50e2a 0x2bd62a8831b0de5 0x28a593cac50da1 0x179c3544b298486))) (q (q (w 0x2cb62f386a69657 0xb241054b2f89c2 0xd9415a826904ea 0x19dc37c42c986ce) (w 0x1be62a8861f0b5a 0xcbc198887b120a 0x20ec0c082c9062a 0x20ac3fa83cb089e)) (q (w 0x209c40887e90f4a 0x12ac3e587cf0fa6 0x11c41ce85e31202 0x137447b88f50d3a) (w 0x1a9435184bd09b2 0x23cc39485d100d2 0x227447f88ed11f6 0x1e1410542c98576)))) (q (q (q (w 0x24d456c4b3185da 0x24d630083fd0bfe 0x2b6600b801301f5 0x136426e89351662) (w 0xcbc193832d0d4a 0x2e2599c28d0e52 0x3b4081802d02a2 0x85c11080c7017a)) (q (w 0x6bc56b8a7715f2 0x247437c887c966b 0xc5419d83390df3 0x2cd41054b378d3a) (w 0xd0419f86f8966b 0x113c41e8b37166a 0xf2c21d85e31232 0x1d343d2882b0fea))) (q (q (w 0x1f4c41388110fd2 0xe7425587cb0f9e 0x243c486869d08e2 0x1a9425e84d909ba) (w 0x245c45083150d46 0x154425346f99216 0xc4259ac4c9073a 0x2cde56b8a7701c6)) (q (w 0x3e4079801b0366 0xcfc43e8b35121e 0x228448481f90406 0x2cee0d98ad69673) (w 0x3cc1a3801b058e 0x16b259ec0f901ee 0x2d062558b3f8cfa 0x2cf448784c9073a))))) (q (q (q (q (w 0x20443e787f11672 0x1a6430f86f11056 0x246c48e89190d5e 0x1be44e987150e4a) (w 0x244c48585d100d2 0xc5459989091142 0x15d4164828d056a 0x187c32b4b43965e)) (q (w 0xd9413482ec968b 0x144c4e14b4786ce 0x9d41954b4981a6 0x1a925a5c36506d2) (w 0x26ec0814b4d89b2 0x2d3e22783ca9377 0x144c593cb270915 0x2d4e34986af16a3))) (q (q (w 0x122a5aac61f0ddd 0x281c32b4b578a26 0xcb40d7820a96b3 0x2d643774b5b864e) (w 0x2d76408882a96b3 0x2d7e1468b330569 0x1a8a5b0c4dd0d49 0xa025b1c5db0e4a)) (q (w 0x2d9611e834703fa 0x2d9e0fc81fd068d 0x2da62eb858f0b89 0x3ea5b5ca7711d9) (w 0x21f25b6c00b0012 0xa0a5b7c87b16be 0xd9c1b2823f042e 0x2dce3948b4c96e3)))) (q (q (q (w 0x38c56b82c70621 0x2da45a14b758072 0x23b45b988f69687 0x201c3a8810296ef) (w 0x21943b6815301a6 0xa9c0ce82fb03b2 0x221c07d80bd14ee 0xd9411d82ec96f3)) (q (w 0xacc5bc817906ce 0xa340cb81b700aa 0x1a8c2e584bd12d6 0x251403484dd12aa) (w 0x1ca45a686a509c2 0x244c21d8b4496f3 0xf862e585dd07c2 0x242c03484cf0205))) (q (q (w 0x206c3a7880107c2 0x54c28986d11032 0xec486885d0d26 0x31c50780e3005a) (w 0x2daa1f0c6af1212 0x2cec16b83e10366 0x3dc079801b10fa 0x246c48e891900aa)) (q (w 0x1a9c4e987150e4a 0x242448784d9169a 0xaec2ba8b7716f2 0x12ea1f0cb43032e) (w 0x1f2a5a2c4810aae 0x276c24543c7878e 0x1944204b7b9346 0x15444294b7d80d2)))))))) (q (q (q (q (q (q (q (w 0x2dfe34d89a301a6 0x22144a18b3512b1 0x1a4c5a44b7f96fe 0x254c4cc887312c6) (w 0x1d443e8810316fe 0x7643b688070f8a 0x2f453b819d16fa 0x6042c280fb0e0e)) (q (w 0xbf417d815102f2 0x9040e48acd06ce 0x128c0db82450476 0x137425e86a30b96) (w 0x1d4639486a509c2 0x1f1617e898f05d9 0x1d445a4c5d70399 0x1ca43518197039e))) (q (q (w 0x1fa43fa475180aa 0x187c3e985b516fb 0xcc443d8905166a 0x2dfe1ce869d065e) (w 0x82a5c0c5d70d45 0x1c125c1c2ef05fe 0x1ca45c04b858ac2 0x65c0e781cd170f)) (q (w 0x1d4c0814b8980aa 0x268c56089ba9717 0x12f426e855111ea 0x1cfc03286a5120a) (w 0x1a74189887b1076 0x5440bf81790302 0x9040e4836711f6 0x7e410182450476)))) (q (q (q (w 0x1d4439482bb1712 0x2dfc2f1890080cb 0x1a942e584e111e6 0xc4e39482bb0d46) (w 0x65c0e780550399 0x40a4ddc729159a 0x2e044dd4b1d963a 0x12aa032c72900ca)) (q (w 0x244c4ddc69d073a 0x1db440387d10bae 0x242c238806903b2 0x12f426e84e1121a) (w 0x67435186a50b96 0x15400d476d95ae 0x122c289885d01ba 0x1a4c0638909032e))) (q (q (w 0x13842f383e696ff 0x16c034843b1216 0x1dac40081d90cae 0x173c5bf87c11036) (w 0x2c821f3c1b70c3e 0x11c41f389130396 0x67459d8909032e 0x246414682a715ae)) (q (w 0x246c38a891d0e4a 0xaec476876d13a6 0xf840328575036e 0x179c48543e79686) (w 0x1db602a8a0e8ed7 0xf9a3e0c909032e 0xa9c3e0890d0986 0xf8403288ed051a))))) (q (q (q (q (w 0x12aa1f3c2bb1686 0x1a41ce81d9078e 0x7244858913078f 0x1a9410585cb09c2) (w 0x1c7c17a83070d46 0x11c448b8197036e 0x11c41e347c18986 0x2cbc48543c78986)) (q (w 0x6dc2e783c71643 0x34c5934b7f80ca 0x244c0e587330a26 0x246c34986af16fe) (w 0x19447689090f82 0x130c23882d70576 0x2d4c534891a8f83 0x65c0e481cb0e66))) (q (q (w 0x2dfe16b89171212 0x2e262da89eb0955 0x13844858b8d873a 0x2e3e0db871f0d4a) (w 0x37407181c70035 0x246c5a9885d15f6 0x2dfc489861f171e 0x6740e98a77018e)) (q (w 0x23b448481970f82 0x11c416b82bb00ca 0x2df43d641d38986 0x1f062f186a28f5b) (w 0x26f42c54b7d8e4a 0x168427e891b0c2a 0x19dc2c6848b0d9e 0xdec21d86470cde)))) (q (q (q (w 0xf2c2da85b302a2 0x1efc3fa81030792 0x31c40b874d0f4a 0x1f4c53b88270fd2) (w 0xf1c255819d0f96 0x245c4848913073a 0x172c48c84c308e2 0x242c03487150d46)) (q (w 0x1a8c35284e10bae 0x24640e9891d0e2a 0x19447681b716fa 0x2e020e9c2d70576) (w 0x1a7448e89130e2a 0x74e03281d30d36 0x29da1e3c5d70d4d 0x1da40ec819d0eda))) (q (q (w 0xe742da87ed104e 0x187c2f3890b00d2 0x246434d83c71226 0x1c5439285cb123a) (w 0x243426e86a50d4e 0x242447683e703a6 0x6dc15d83e100ca 0x2d4a0eccb43032e)) (q (w 0x1d445bc43e181a6 0x2c4c08143e796be 0xcb459847518796 0x19023b4c2b5064e) (w 0x18ac504476d8866 0x19f42d947cb8c52 0x1fa627086a48fa7 0x1fa45bb80650591)))))) (q (q (q (q (q (w 0x2e1c15d83e70e52 0xb262c785c280cb 0xefc1db84330bae 0xf9e251805706ea) (w 0x13843f4c5dd0d4d 0x1fb41f3890a8fdb 0x175c26c86a687cf 0xf9e1f3890f0fdb)) (q (w 0x243c48681d31645 0x16ec35384d909ba 0x15c450837507ce 0x19415d88ed051a) (w 0x13841dd41d383b2 0x200a2ddc37509b2 0x1fc432988279022 0x6c2c88b36937b))) (q (q (w 0x1b1425c80f30d22 0xdd40e681f90406 0x2ce225cc28d00ae 0x2cf43788b1394a2) (w 0xfdc25c82b5062a 0x2cbc48583bb0772 0x246435786990c3e 0x1c54392891b123a)) (q (w 0x16ec35286a713a6 0xa3402b81d31226 0x19445088ed122e 0x15d415d81d906ea) (w 0x26f42d74065839e 0x7661ce876a83a7 0x270c1ddc9db0955 0x11c434e839d0982)))) (q (q (q (w 0x16ee39486a28973 0xd9c1b4832d1705 0x276e28986d0937b 0x253a36acac50da9) (w 0x16641544b238bc6 0x27dc4124b31893a 0x27de5ae87f0904b 0x1fca59bc6af16b1)) (q (w 0x144c25c47f3900e 0x2cf639486a49673 0x224a5a1c5990939 0x2d664b789990aa2) (w 0x20ac40887cf0951 0xa9c1638a3696bb 0x209c3d44a378552 0x209e11d83668f53))) (q (q (w 0x2de617c82ed0652 0xd941b482750651 0x9a404e824c9723 0xbe41768b790652) (w 0x9d41b44b799722 0x2d1c19a832b05da 0x9dc1054b938302 0xd941b48327065a)) (q (w 0x2e5e0e482b4972b 0x8ec383858506cd 0xcb438d82b5048a 0x12840618a7a9733) (w 0xc9c1054a7b8936 0x2e7608a82d49737 0xad25cfca511345 0xbc1564ba18662))))) (q (q (q (q (w 0x180c2d04ba3805a 0x2e9e30686e4974b 0x2ea64af861f12b1 0x2eae4ac847112cd) (w 0x2eb64b6839d129d 0x171250bc23d142d 0x1a341524baf809e 0x2ece34682a89763)) (q (w 0x1a5dac41d0121 0x9ac17647378e6e 0xcb441382b4976f 0xd9c19682ec9773) (w 0x9744284bbb86d2 0x9744224bbd932e 0x2f063f785ae977f 0x2bd25e1c39d0b69))) (q (q (w 0xc6c4e44bc58d36 0x28861a08a209393 0x1c0a5e3c2030621 0x91415a4bc98c3a) (w 0x1ae41a087031797 0xd443cb86f6979b 0x1ea41e547978c3e 0x1ea6227861f0cae)) (q (w 0x1e5a586cb0d0551 0x1a423cbc5510636 0x1e7c3ce4bcf859a 0x2f4618d83508f3b) (w 0x2bd25e9c3150569 0x1abc5aec55116ba 0xbb41b14bd58d36 0xa3438d83311732)))) (q (q (q (w 0x187c0ec8b889733 0x34c5bf41d98d36 0x11c40ec89130e66 0x2d220ecc9090986) (w 0x29ec29283110406 0x242402a81d9121a 0x1c7c38a891d0d4e 0x2dac35287251232)) (q (w 0x1cce1468b0d052e 0x26844898b131215 0x2dbc2a883c70bce 0xc54163820b067e) (w 0x245c34d8733056a 0x246c38a891d0d4e 0x2c3414b86a50e3e 0x298c00d4733851a))) (q (q (w 0x1ccc48780f901e6 0x2432399c909051a 0x242402a81d9141e 0xf9e1f38b6883b3) (w 0x204448587f11785 0x187c378882b0bce 0xad418a83e71226 0x1a9c146869b03b2)) (q (w 0x247438f891b0d5e 0x1c9448c87330e2a 0x1940eb81d10d4a 0x133c3b541d9839e) (w 0x206440d874f0206 0x217428981530da2 0x21f448680e30d26 0x3e407b8a0f0036))))))) (q (q (q (q (q (q (w 0x31c05e81d9121e 0x7540e782d70e66 0x1a9c48481d103ae 0x247438f891b0d5e) (w 0x76603286a50e2a 0x242c40887cf1669 0x244c4d085e71056 0x2da418a85510d36)) (q (w 0x15c15a887d121e 0x6c02a80f501f2 0x76459d82a7017a 0x1c5438f891d1236) (w 0x242414686a50d4e 0x244c30f8b8e83b3 0x34c34d847116fe 0x244a399c30910ba))) (q (q (w 0x1be615a83e70df2 0x1cce146871f0e66 0x1dae34d861f1719 0x1dac48981c907cd) (w 0x1ccc48d83e115f6 0x75c0ea8b7d1232 0x242c25e806503a2 0x1374486847109c2)) (q (w 0xb5c0ec84d9121e 0xa345e68a6887cf 0x161412e8aa88e67 0x2df438389190b06) (w 0x73c0e682450486 0x1c0a3e7c715049e 0x1f3c0e485b9156a 0x73c5b58b0d1616)))) (q (q (q (w 0x13841468065052e 0x1c1a40cc7150d46 0xb42b087cf0b72 0x206405e801b01f6) (w 0x242403280550566 0x1c5435181d909b2 0x75c0ea87150df2 0x764270828d00ca)) (q (w 0x15402b8b6883ab 0x2f43b5801b1226 0x2df459d82a71232 0x11c40ea891d07ce) (w 0x1384487890d1216 0x76425e84d909ba 0x1940e881d71212 0x76659e81d5851a))) (q (q (w 0xf9e427825d1329 0x21bc4a780d31671 0x1dac42046f98d26 0x1be623886f904ba) (w 0x1f3e4c1825d1091 0x2066421825d12bd 0x206437c8bbf12d9 0x7242f183e70f9e)) (q (w 0xd9c49a818105da 0x13742708b330d46 0x12f43948b5f09b2 0x93c17e82fb03b2) (w 0xa3403281d103ae 0x2ccc1b141d783aa 0x19412781d70e52 0x178c5de41d783aa))))) (q (q (q (q (w 0xd9c49a81811732 0x136426e8b330d46 0x7540eb8729167a 0x7561468065049e) (w 0x34c261847116a5 0x5e4194836683af 0x4400480ec83b3 0x1be602a82b487cf)) (q (w 0x187c2da89f70ded 0x268a49ac69b073a 0x20443f84a0f8982 0x75615e81d48fe3) (w 0x7540cb8b5f1141 0x8fc55a41d5857a 0xc04178820a9023 0x1a5c06d8b5694f7))) (q (q (w 0x29ec11f873e9553 0x2c4e2388b7a9617 0x1d063e387410dad 0x1bc23aec79f0eb9) (w 0x138450047c78d5e 0x9743e089009667 0x1ca403281811076 0x9760ea82bd11da)) (q (w 0xd9c5c3831311f5 0x1ca403281d1049e 0x9740ea82bd11da 0xaec0ea82bd16ee) (w 0x7463578af480cb 0x1c1c38286351569 0xfac53a87a283ab 0xc4e3028a9284bb)))) (q (q (q (w 0x1e8e5dd8bb71729 0x2ad4105833d0e09 0x2bd62a889a094eb 0x2ca2047c037011d) (w 0x1804362405380a6 0xef61ba83bc8d8b 0xee231fc5fd0c7d 0xdd41db43b986ea)) (q (w 0x120e1bb8482876f 0x7321cac3730729 0x17f432041cd832e 0x186e2fd861a8c83) (w 0x285a0dac1950369 0x17f43b64a17832a 0x2ca63928b328edb 0x1822305c5f50c15))) (q (q (w 0x63c0dc46098bea 0xe0e1b583828373 0x2bea0cfc18d033d 0x1a744cd4afb9142) (w 0x2cce34c89b69337 0x2b824cec69d1339 0x1a4c5ab4ae189a2 0x74634d81d09673)) (q (w 0x29e257ac69b15e9 0x12fc1a64a79897e 0x299e2fd8a66869b 0x2e4a218c4bf0861) (w 0x5dc5c84b498e36 0x2d7e34e8b8896af 0x1e5a553c693154d 0xd6c58547978d3a)))))) (q (q (q (q (q (w 0xc4e2fa83129617 0x1daa49ac5cd1269 0x17dc3e5476b8b9a 0x2dae0bb8b788f97) (w 0x1a3d4c5cd0f51 0x1cec01440078e6a 0x1cd63b781f68053 0x8e20fbc77103ed)) (q (w 0x1e2416242398ef2 0x1cee3d783ea858b 0xfaa3b7c7b507d5 0x1ee41f547718f6e) (w 0x109e3dd842687d7 0x1a0a276c7d709d9 0x206c0144683901a 0x13b640d84ec8053))) (q (q (w 0x109a341c81b0d05 0x1e7c3ad4427900e 0x8e63cf82388eb7 0x1cea39ac8130e69) (w 0x20540fb473b9026 0x1d7e407875e83ef 0x1e1a3b2c80f0ec9 0x1ff43b74779901e)) (q (w 0x1d563ee87548edf 0x1dc2003c7dd000d 0x1e543c947718fba 0x1d2e3ca874a8f0f) (w 0x1d5a3b1c7950ec5 0x1e543a447578f2a 0xfd61fa801a8e93 0x6a1bbc3770035)))) (q (q (q (w 0x229400d437386e6 0x1e4e499801a8f13 0x6a1bac3750035 0xfbc00d437986f2) (w 0xfee1fd801a87df 0x6a3cac8d70035 0x249400d479f9242 0x1ed6484801a8f5f)) (q (w 0x6a3dbc93d0035 0x24e400d47b99282 0x1f5e494801a8f77 0x6a3eec9310035) (w 0x23c400d47fd925a 0x203641f801a900f 0xffa00dc85f0035 0x229c1ff40198032))) (q (q (w 0x3e00783fe901f 0x203a00ac01507fd 0x62c3c443ff9186 0x1e4e46087928f13) (w 0x1e521bcc19b06f1 0x22ac3cf47959132 0x1ebe45787ae8f3f 0x1eda3dac8a10f69)) (q (w 0x233c3dc47b79196 0x1eee46387ba8f73 0x1f723ebc8b30fad 0x22dc3fe47dd9176) (w 0x201e44e88068ffb 0x6a406c8371019 0x574544401b90ae 0x204e1a98b0a901f))))) (q (q (q (q (w 0x2812189c36b0625 0x17a439c48158d32 0x206e11186e68e73 0x20de0d482910551) (w 0x20fe479839d11f5 0x129c23c839f0f05 0x187c47d439f8952 0x69c154485f9202)) (q (w 0x216a453c28d114b 0x204246bc2df05c6 0xcd41b34811842e 0x2e6a478ca7b1026) (w 0xda41b2826904ea 0x9a419683669213 0xd92490c90914f6 0x134455548f191e2))) (q (q (w 0xa92494c16d124b 0x11cc52f492d8072 0x112c1e6493188ea 0x24e657283cc9267) (w 0x1bac37382191425 0x250626a86a4927b 0x82a502c6b90e09 0x1ad213ac27504d2)) (q (w 0x11241f546b58a76 0x3743d74a138882 0x2a2629e857a94bf 0x1c02555c28f1739) (w 0x194a572c61d0a6e 0x182a585c5f50bee 0x15ea5b7c7710ff2 0xc925bbc4ff0a76)))) (q (q (q (w 0x22520f8c32303e2 0x122a191c32f0662 0x1f7c4f789c5134e 0x2172192c57b0fc2) (w 0x126a5bcc83d02e2 0xe9c2564b7b81ce 0x5400c87b4874f 0x1c4450244ad801e)) (q (w 0x2dfe224857e96fb 0x19425c3c31d0de5 0x21f25c4c5f50bee 0x5cc41a4b8d81ee) (w 0x141c2bf4b8f82f6 0x17e4367898c9723 0x1e2c1754b938bea 0x15fc2758a1285d7))) (q (q (w 0x1424069811f0af6 0x2e562fc86cc8f17 0xb745ccc6b30da1 0x8b411786f085bb) (w 0x8b411786f69737 0x2eee38889fe976f 0x1ef25dec6110655 0x2812229c4530e76)) (q (w 0x17d45ca47bd8686 0x2efe16c8b98972b 0x2f0e17e82fb10e1 0x2b5a5ebc2fd1429) (w 0x32428c4bd985fa 0x1dbc3c187d9019a 0xc8437840c995ee 0x17e42fb86ee97b7))))))))) (q (q (q (q (q (q (q (q (w 0x43e087813c97bb 0xdca5efc0690795 0x11ec5bd4be1807a 0x2f8e07487b696f7) (w 0x1f1617e88cb0f89 0x2f9623d80e7093d 0x12b25f0c19517c1 0x543eb44ad922e)) (q (w 0x2f9e4b58019001e 0x295e2be8a570799 0x15fa5f4c6850e11 0x19cc37a4a5994b2) (w 0x39c50a46f58dee 0x1fbc2d946f785f6 0xb5c18a836297d7 0x2fb63578a71064a))) (q (q (w 0x26625f7c6bd0dc9 0x29c25f8c8930a92 0x2fd62a48bf38d5e 0x1dc25fbc01517c1) (w 0xc923b8c5450a76 0x126a5fcc50901a6 0x27fa5fdc47b09aa 0x2b844cb49ff8e16)) (q (w 0x2ffe5f0849c97fb 0x2c2600c37b14ad 0xbb20a5c14b0282 0x2d5c5b58b470492) (w 0x141c2bd4b4782ee 0x300e287857a96d7 0x9ae13b826b0415 0x9de0cc81950549)))) (q (q (q (w 0x301607380e90035 0x215e42b82fb04ed 0xe22603c26d0169 0x384602438988f6) (w 0xde437e8690980b 0x127237ec0f30976 0x27c42454c0981c2 0x3b2605c57b13e3)) (q (w 0x303653b8ad70612 0xdd2496c92d054d 0x11ec1d783d11812 0x92431f43af8712) (w 0x15ec4f286ee87a3 0x303e30f86991813 0x2e5a608c6af0ddd 0x2be41534b97867e))) (q (q (w 0x25c0574c1381ce 0x305e38986a0982b 0x306646d8b7b10b1 0x1ed260dc0d31671) (w 0x247a60ec06b00e2 0x307e1b6836b078a 0xae05b802b0169 0xad2610c5470af9)) (q (w 0x158c25d4c238376 0x309e30e85ae984b 0x1bb42e08aa30b85 0x131c2a18a709547) (w 0x30ae16986c49853 0x15e2616c0c30905 0x150c43c4c2f8896 0x280626f8a009863))))) (q (q (q (q (w 0x30ce0b5844d0af9 0x272a61ac5e311cd 0x2b6a61bc61f0d5e 0x2b6e34c861f0d5e) (w 0x1a9261cc71f0d49 0xcc44784c3b8e2a 0x30f6402865091e3 0x271459983c711c1)) (q (w 0x31061978364987f 0x2eba621c39d0f51 0x1c5c352404d809a 0x31161ce84a6975f) (w 0x278c2544c479352 0x11345424c498af6 0x31364d484a89897 0x29ec1b1865d1775))) (q (q (w 0x237231ac73f0c6a 0x1c44478465d9862 0x2eee388873e91e3 0x1a9a618c7210d49) (w 0x2f444754c4f8bc6 0x1a94473870b04be 0x1d2403f4bd1989e 0x314e1bd8ba498a3)) (q (w 0x188462ac39b0b59 0x316638988e698af 0x152462dc61f0de9 0x2c042bf4c5d8636) (w 0x1c9c3524c5f8cae 0x318e27e8c4898c3 0x319615485930d21 0x319e53886791891)))) (q (q (q (w 0xf8a634cbb30b3d 0x2a8436b4c6b8876 0x31b604380b89543 0x2baa1cfc39f15ed) (w 0x1f4c4cd4c6f8b1e 0x31c63388a708fa7 0xcdc41c815b10f1 0x226447283651696)) (q (w 0x26a45074b4b82a2 0x31ce2eb88e0941f 0x170a63acb8111c1 0x167263bc5c100ba) (w 0x1c4c3e04c798b1e 0x175c2c7859a98f7 0xdec63fc60318fb 0x1a4c4d78aff0dae))) (q (q (w 0x27411d80ae95ff 0x320e34d89a09903 0x12a446c846f1495 0x724470869d073a) (w 0x304c1a082b5094e 0x143c46d885901ce 0x2394263857b0a0e 0x2344146816d1132)) (q (w 0x292e3f087cd0572 0x306627e850f1831 0xebc1c480f90df9 0x239c60c892911b2) (w 0x135423d8a610e26 0xa3444c88db1282 0x2daa1c4c2b911a2 0xe2439543af899a)))))) (q (q (q (q (q (w 0x1a9446e88d90bda 0x12f426384d10d4e 0xe2636383490aea 0x3c407a8be1093d) (w 0x2f14254887908de 0x2dae475869b0d5e 0x29dc5fd88dd1496 0x13f4287885901ce)) (q (w 0xebc46d83890af6 0x5b43e687e11052 0x2f2a1c4c2b911a2 0x3d43ca4a4b8492) (w 0x2f5443c81b301e2 0x1e5260cc6711797 0x9b43334c858366 0x1a8c619872b1072))) (q (q (w 0x127c26f859911b2 0x131c53b85750936 0x21e2643cbfb11ba 0x11bc5e54c8981ea) (w 0x30643678603190e 0x26bc36388eb0d5e 0xa9c16b8a770712 0x239444c8c131496)) (q (w 0x15f421d8349051a 0x39c5fd88dd098e 0x234427e850f10b2 0x4ba5e5c16d0572) (w 0x1e540a48143006a 0x1a1c23f870901f6 0x1a8c2258c58806b 0x127c26f859911b2)))) (q (q (q (w 0xad40e380350936 0x5b42be8bcb0682 0x2fec46e84c714ee 0x304c52584fd01ce) (w 0x239444c850f10b2 0x52615c88d1051a 0xd41ce8ab70935 0xad40e481c711c2)) (q (w 0x2fec46e8a770682 0x22646098a4b01ce 0xae4468828d11ca 0x26a44e284a716d6) (w 0x237426381490fbe 0x21640738a7717f6 0xae446884fd0a1e 0x237425e8c18806b))) (q (q (w 0x29dc5fd849b0293 0x12745308148956f 0x1b143488c650b22 0xc444758ab70a3e) (w 0x1b1c101828d054e 0x52653b81f90692 0x237455bc4c71831 0xb5c54e814908f6)) (q (w 0x23441468a77054e 0x2a720a4c8eb0572 0xb8c56b88dd156e 0x1e5442c831101f2) (w 0x52405e80e901ce 0x80c0fc86c711d6 0x52615c88d10692 0x2ade05e80e90f29))))) (q (q (q (q (w 0x312433886791851 0x237443c84c70d3a 0x32145b5c0f301e2 0x2adc53b82a705ae) (w 0xad40e481c711c2 0xa340b681490682 0xe244d782b911a2 0x3a45314149806a)) (q (w 0x31ba614c28d1797 0x2dac10588e1059a 0x2adc3ca82a7161a 0x304c42c82e302da) (w 0x30a4472828d1132 0xae446880350292 0x2ac057883896d7 0xd44081824f0157))) (q (q (w 0x4843ce875300f6 0x28dc2bd80c70fd6 0xad40c284c7062a 0x14407a804b11ba) (w 0x15d45b580f900aa 0xe243ac86c702da 0x304c42c82e3006a 0xd2414688990292)) (q (w 0xd615c88d111ca 0x23ac0638b0d1441 0x11c418a8af50916 0x3d446e82b510f2) (w 0x226447280f900aa 0x27bc15c88d1051a 0x141c34984cd0712 0x236c1d787df138a)))) (q (q (q (w 0x1e520a4c16d006a 0x268c46e80f314c6 0xa9c16b86d10ce6 0x26bc15c88d1051a) (w 0x141c34984cd0712 0x236c1d787df1352 0x1d660a4816d006a 0x1e5433c8ad11675)) (q (w 0x1d6406380bd0916 0x26bc4f782b911a2 0x141c34984cd0712 0xd60a4803511b6) (w 0x2cec42c80dd0f29 0x19e436882d705c6 0x52634980c70916 0x8f41a881850155))) (q (q (w 0xd2418a833f048e 0x268a055c07b00b6 0x136c46c42478d3a 0x2bc41c806717a2) (w 0x237407b8879030a 0x90c11d88e1048e 0x2ae05582b50392 0x40c090805b00f6)) (q (w 0x1e743a9875b1352 0x34c2bd87eb0fbe 0x21640b68575099a 0xa9c53482d7143a) (w 0xd447488e5051a 0xae446883491132 0x25043708bfa80f7 0x11bc632849e8713))))))) (q (q (q (q (q (q (w 0x1c2c475869b1892 0xe2446e86e10db6 0x2e5c43c46db854e 0xe7433c88e1178a) (w 0x137c34d88d91892 0x1b6c39986a511d6 0x1f7c4d489c5094e 0x22644728a690af6)) (q (w 0xa34153838911ba 0x236c1c488dd098e 0xd4474816d00f6 0xae4468828d054e) (w 0x1a1c2cb86e280f7 0x29dc3518599093e 0x128236dc2b911a2 0x2da23acc4df070e))) (q (q (w 0xe5c1ce88e10392 0x1d6446c844b150a 0x131c36d871d11ce 0x142446d838911ba) (w 0x2164534807b09fa 0x22644728a1d054e 0xae4468828d02da 0x48203dc03511d2)) (q (w 0x1d6c4d481030156 0x1fac3ef879d0ea6 0xb5c53485090af6 0x2cec016803310b2) (w 0x15d444c88e5152e 0x23a41a4828d02da 0x236c26680c7006a 0xae4468807b156e)))) (q (q (q (w 0x2ac05e87948157 0x72c5b440ab80f6 0x1b6e14686f88713 0x187438e85e31455) (w 0x317437a843b11ce 0x2a443ef882f0afa 0x237443c82471352 0x238447580f901ea)) (q (w 0x23940d783891442 0xc5402b816d1132 0x121460684cd0db6 0xd447482b911a2) (w 0x4605580110012 0x1f0237cc0b71071 0x114437c47598e3a 0x1ccc37346f98876))) (q (q (w 0x3132515c6b90e16 0x15f440787df0cf2 0x2d9437c480f8d36 0x1d6447346f98c86) (w 0x131c40786f916cb 0x12c46e8879030a 0x15d407c805101ea 0x287c05586db02da)) (q (w 0xd4474801111b6 0xae44688349051a 0x22644728a2b11d6 0xae4468803511d2) (w 0x2b5c2c886908157 0x1a9c35286e10db2 0x1ec05584950922 0xd4474801111b6))))) (q (q (q (q (w 0x4615c88d1051a 0x60a01ac04b0165 0xc0c40980910166 0x13bc1ee89d90602) (w 0x15c4028804b07e2 0x50c25980fb16da 0x2464a088dc80f7 0x236a055c0550399)) (q (w 0x12cc46e40918122 0x1ab433c87051336 0x19c08143dd9352 0x21640bd88390923) (w 0xb5c173829b06ca 0x1a5419883dd14e2 0x1f7c2eb88e10d4a 0x112c2bc87eb0ea6))) (q (q (w 0x1c5c35185e711b2 0x31ec473801111a6 0x2ad45668ba087bb 0x1c0c34482a5042a) (w 0xd8c12786570c3a 0x112c00888d31132 0x315224ac7e5100a 0x1acc3818a090c3a)) (q (w 0x1ab433986770d62 0x1b4411486070c0a 0x125416b82ed0dae 0x238c46a889711ca) (w 0x175c47085cb1132 0x1f7c51487e1135e 0x179c46c844b0af2 0x4446987170d46)))) (q (q (q (w 0xf744688c7b11ce 0xf7600888d30662 0x19c4349899b0121 0xbbc13a8abc8123) (w 0x21e441c8859092b 0x5640b581631696 0x2a122c8c89911ca 0x236c4a088dd073a)) (q (w 0x26a404883dd0a0e 0x112c2c8857d0fbe 0x179c47388e111b2 0x1c5c3518c7b0bae) (w 0x2eba1eec01111a6 0x14bc4ec46d9897a 0xa5403d46f98606 0x281431a863d179a))) (q (q (w 0x204c19583671776 0x2264472830114f6 0x1ee38886a31862 0xd8c30e824f0ca5) (w 0x239c19887111776 0x18d2409c6030b96 0x1f944028813177a 0x27fc4ec84fd0af6)) (q (w 0x226447286a300f6 0x23a438885910aea 0x4446986d907ba 0x2f402a879480f7) (w 0x2a1c2bd43dd856a 0x18d639387c08b23 0x1b662eb858f18ed 0x239c409c61f11c2)))))) (q (q (q (q (q (w 0xf724ecc61d0c6a 0x2cec56b8a1516b6 0x22644728a1f851a 0x29c416b801111a6) (w 0x234403d88eb0d5e 0x2d2e26a83c6950f 0x27646044b5b91ba 0x234c03d88eb0d5e)) (q (w 0x2d2c46d49d98022 0x1a6424588dd11c2 0xa6c4ec86750d36 0x1f844f78a71150e) (w 0x1ec47586af0af6 0x280404888d893b3 0x238430f88e70e4e 0x302446d861d0db2))) (q (q (w 0x1abc4ec866b0d26 0x1ec475801111a6 0x2462bd87df1352 0x122a4ecc61f16c9) (w 0xa3446d88d101b2 0xe7446e82b51282 0x16bc2d688d9036e 0x19e435185cb0bce)) (q (w 0x1bbc18a866d0cee 0x1c8434c89d90dea 0x244474872118ea 0x1f7c4f78a29138a) (w 0x44469857b0fc2 0x2502048c07b11d6 0x27ac2d64a878e42 0x30f25a5c4a713d7)))) (q (q (q (w 0x15f437587e50c06 0x21644ec844b0606 0x142447088e711d2 0x172c2eb85e30a0e) (w 0x13f44a086a311b6 0x2d5634c8b5493b3 0x1f7c2eb89c511c2 0x112c46d857d14c2)) (q (w 0x23a447386af0a0e 0x27664ec87210e4e 0x1bbc409c61d1025 0x112c2be87df138a) (w 0x1c9c47488e70d5e 0x187c6394b658e42 0x1f7c4e286ef0d46 0x1a6c5b2844b0afa))) (q (q (w 0x23ac04889d911ba 0x2dae00888d300f6 0x1abc5b587c111cd 0x276446e869b16ca) (w 0x234c03d88eb0122 0x266c63a4bbd8022 0x15f433c87df1352 0x1d64473844b16d6)) (q (w 0x1a6c5b28bbd11d2 0x4446989d911ba 0x2766048807b11d6 0x23645b2c5e70d45) (w 0x137c5954b6b93b2 0x2ef62f38a489657 0x1c84474850711b6 0x2444ec88d916d6))))) (q (q (q (q (w 0x2982048c01111a6 0x237446d88d90bce 0x276626384cd09a2 0x2d54503ca070ca1) (w 0x1a6c46e4b6b8c3e 0x175c4e28a610dde 0x2dac32888e10ffe 0x2c9616b8b2497a3)) (q (w 0x1954338824f0d9e 0x20b452788050952 0x237434d86ef1056 0x1abc5e885cb14c2) (w 0x173452488d897a3 0xe741e54c0d8b96 0x292453088d911ba 0x315623d84989853))) (q (q (w 0xf341ce837b11ba 0x179c34f88d90796 0x15e427e8c0d1852 0x20ac4178a550fce) (w 0x2040144c0d96aa 0x139c39d839f0e8e 0x129c25485790732 0x20ac4178a4f0fce)) (q (w 0x67434d86ef1052 0x167446c88dd06f6 0x163c5248a610b36 0x181460688e10bae) (w 0x225c5e886030c0e 0x5ac0a888e311aa 0x21e408080fd02c6 0x1abc4ec809102b2)))) (q (q (q (w 0x239c409872111d2 0x23ac00888d30e4e 0x2ef446c402980f6 0x1c9c47380290896) (w 0x2c4a014c01111a6 0x19d437740818d36 0x1f7c4f789c50916 0x136c35344e78fc2)) (q (w 0x2364606c5e717a3 0x139c2bc844b1853 0x141c349808111ba 0x2d6a273c8130d5e) (w 0x2d5437788e10d36 0x236c0148817138a 0x239c357881309ce 0x234c390872711d2))) (q (q (w 0x3f403d88eb0022 0x2d5a014c9d90122 0x58c42c8029092a 0x56443c816b1072) (w 0x239444c89d90122 0x24c2008c01111a6 0x26bc24581490082 0x1f841be837f13de)) (q (w 0x141c3498925091e 0x5b447188d5112e 0x1e12014c0c70896 0x2c3401488e90e66) (w 0x239c146889911ca 0x236c2a384bd18f6 0x237426d88d91282 0x234435280110a86)))))))) (q (q (q (q (q (q (q (w 0x2ad203dc8d30572 0x288438387051496 0x5262dc81cc8123 0xd0c38386db056a) (w 0x2440fc807b10f2 0x14dc44c88e50d46 0xae4468828d0022 0x2b0c1f1407b91a6)) (q (w 0x27bc2ee87e1092b 0x1a4c014848b11b2 0x17446d850f08e2 0x2adc01d802d10b2) (w 0x2c340d681cd018e 0x31ec473816d03f2 0xad403d870b11d2 0x3dc46e853f098e))) (q (q (w 0xa3407887950022 0xae446883430db6 0x1d04245405d91a6 0xec46d8ba50d26) (w 0x298c0638ab70072 0x16f4287869108de 0x73457c870910b2 0x14dc44c88e5156a)) (q (w 0x1ec38588e90022 0x3dc46e84c7056a 0x3c43ca8b3b05ae 0x23441a186db051a) (w 0x6b602e88d30572 0xc44273c0e314c5 0x1740d682030b7b 0x1b6c07887951676)))) (q (q (q (w 0xae4468828d0686 0x176469807b0e16 0x3cc3ca85bd1675 0x6b614681f90406) (w 0x236c26680291851 0xad45108b0d156e 0x226447281ad039a 0x239c15c88d1051a)) (q (w 0x1ec38588e918f6 0x150c46e854711a6 0x6b6008805d10f2 0x2bfa2dec4db0fd1) (w 0x249415387e105ae 0xa340b685070052 0x1c2c4748c7b11ce 0x2364268854700f6))) (q (q (w 0x21e42a188dd0b7a 0xae4468801100ba 0x2adc598402991a6 0x236c53084d508f6) (w 0x234414681ad0052 0x150c46e88d30572 0x3e4008805d10f2 0x17443c854311ba)) (q (w 0x3dc43c40298022 0x1764758ae90a92 0x2a0a014c0110052 0x306c474407b85f2) (w 0x1c5c38241ad90b2 0x23ac2a488788a8f 0x19723a0c331065e 0x2e8232ec0f901ea))))) (q (q (q (q (w 0x1c1c3448a4b0292 0x52638b86a30e0a 0x14dc3a0865d00ba 0x2852008c0290022) (w 0xa6146892d07ba 0x1e5202ec0671885 0x2adc531849b08fe 0x26a45148b4087bb)) (q (w 0x237c26e8b3c8cbb 0x75c46e47418022 0x237c3948b4d0fd3 0x57c24848138022) (w 0x2d24270883911b2 0x1d4c40988eb1876 0x1a4c238848b0f92 0x236c261851301a6))) (q (q (w 0x1ca45a688dd0e82 0xbec17e885911d2 0x237c44c88e505ae 0x34c081415f8022) (w 0x5fc41c885900ce 0x4446f81510302 0x1d342a88a0e8923 0x237c0bc849110f2)) (q (w 0x285a248c69b0022 0xf2a3a0cad7064e 0x57c50f48138f4a 0xda20afc89911ca) (w 0x20424884fd127a 0x138426c88d911ba 0x22644728c3914f6 0x2d8446d80d90d2e)))) (q (q (q (w 0xcb400888df0e52 0x57c468833111d6 0x12a45288b548923 0x11c447388e111ab) (w 0x237425e85e30bae 0x1abc5a686a50d46 0x237c3948b6111b6 0x276619888eb0022)) (q (w 0x23a461c84bd0921 0x124600888df13b2 0x12442a88b4d11b9 0x23ac00888df0e52) (w 0x124619788790662 0x1a6446e87ed11c1 0xcc447584910d36 0x237a248c01111be))) (q (q (w 0x1f023f6c011167a 0x276600888df0e52 0x1232507c9a90955 0x283a1ddc4710776) (w 0x19c5a74a0f8d3a 0xd9c17782751072 0x2aa442c817f06ca 0xe7450787a50f7e)) (q (w 0x1a8c2e585d711c2 0x237423889d911ce 0x12f427084d911b2 0x236c44c88e50fda) (w 0x4446f872916c2 0x57e248815f11a2 0x204a0c0c1811241 0x31cc248c39d141e)))))) (q (q (q (q (q (w 0x60441c8067089e 0x237447385cb08e2 0x13644ec86a311b2 0x23a461c84bd09c2) (w 0x1ca45b088db02be 0x4446f889911ca 0x172c227849082bf 0x236c23884bd0d46)) (q (w 0x2e04470806716c2 0x237435284e111b2 0x30d400888df169a 0x160452e41818d46) (w 0x187430f88eb1456 0x19bc34985ad11d2 0xe7434e889911ca 0x138446c85e311ce))) (q (q (w 0x23743528b6111b6 0x172c00888df169a 0x234c15c88d10d46 0x31c586449182be) (w 0x13f42c084b90122 0xc143c24581851a 0x8ec03c80b68fdb 0x160c0e6805316da)) (q (w 0x1b6c15a85610abe 0x5f43f68a210122 0x20e4146889911ca 0x1a9427085a50302) (w 0x234400888df169a 0x14e0af88d30572 0x16040298a2b0359 0x1f344f7889911ca)))) (q (q (q (w 0x12ac3e887f30922 0x138446c839d097a 0x2d8446d84710d4a 0x23445a688dd0d3a) (w 0x237c0af88d30572 0xc5459940538022 0x16b40db8677056a 0x14c475861f0ed6)) (q (w 0x1f4454887f3105e 0x1a74238828d0956 0x23642f188e7073a 0x12f45b088db09c2) (w 0x237c5a688dd0d4a 0x234435185cb0022 0x14e0af88d30572 0x234c15c802911a1))) (q (q (w 0x14c639402982be 0x1fa446d40538d46 0x21641e384dd09b2 0x226447281cd15f2) (w 0x1c7c474871511d6 0x1b6c00888df00a6 0xae4468828d056a 0xa416b815f11a6)) (q (w 0x6b6238876a8303 0x21e418d85511269 0x1e5407980f111ba 0x238459788d909ce) (w 0x7e410181c90622 0xad401481b70302 0xae4468828d0db6 0x1c94473871511d6))))) (q (q (q (q (w 0x57c46980530e3e 0xf72014c01111be 0x272446d84fd09ba 0x13245ea8c1908e2) (w 0x3cc07888dd10f2 0x37453b82a705ae 0x23ac14684e70f2a 0x14c38f88e90e2a)) (q (w 0xae44688b2f11b2 0x4446f815f11a6 0x136461f88168303 0x75c28988dd0da2) (w 0xb8c55b88db0d26 0xa340c08859146e 0x1c9447382b911a2 0x23a438a88eb0d5e))) (q (q (w 0x57c46980530e3e 0xa418a801111be 0x236459a8c8882bf 0x2ccc4158a4f165e) (w 0x57c02b838911c2 0x23a4357872511ce 0x23ac01483150e3e 0x4446f80530e2a)) (q (w 0x4407c88dc8023 0x11ec5ff401182be 0x3122014c4d501e6 0x14e280853908ee) (w 0x181449289b10dad 0x163c348415f8a16 0x126401d849a8303 0x12460b1857e87bb)))) (q (q (q (w 0x160606985090911 0x15ea2c1c61d0db1 0x12fc2a0850902ce 0x20e6232858a8fd3) (w 0xab23a3c74700fd 0x2344dc48798352 0x236630686e2811b 0x236e319855f0e0d)) (q (w 0x46616582fb0231 0x1baa165c5ad125d 0x158438348dd8606 0x18cc2b6870691bf) (w 0x1ae418086e48c67 0x17a435443018c2e 0x24d62f68c169243 0x16024e4c70b1409))) (q (q (w 0x5742bd4581899a 0x283e0ac857a93b3 0x1a8a50fc61d0b59 0x15c25d4a838e2a) (w 0x2b0e23d84d5156f 0x2ba626c87250d41 0x167a57fc60d0b39 0x17743504b31872a)) (q (w 0x1c041e887049667 0x2d262f98a489683 0x2fba5a7c16b157d 0x89430d4b578c1a) (w 0x28d623f8a3496b7 0x13ea5d2c58f0b3d 0x1c1a27dc5590d7e 0xf7a215c42b085a))))))) (q (q (q (q (q (w 0xb8455c4bef870e 0x2ffe357880a9573 0x1a9260bc481156d 0x26ac60f4c1989b6) (w 0x112c262899b0b9a 0x16b2614c36f123e 0x187c2e68c1f0f5a 0xdc648f837106da)) (q (w 0x1a9a3d6c9e70de9 0x17cc5304c1f8bd2 0x118404480b8986b 0x30fe2a1857a88c3) (w 0x315262cc3b90975 0x70c0f34c55870e 0x183438686e298cb 0x1c2c352470d8d72))) (q (q (w 0x148e291849898df 0x2c3a639c3f10ae5 0x6a453b4c758bb6 0x321e03981e6990b) (w 0x643d74c898bc2 0x322e4ae8015001e 0x4ba555c33d1555 0x1902646c5270112)) (q (w 0xa3c1524c8f847e 0x98c5014c918352 0x103427283ea9407 0x1a8626e86a089cb) (w 0x1a4c28386af1369 0x3256184885c9927 0x16b42d982330371 0x32662c789f8992f)))) (q (q (q (w 0x141c64dc6af1811 0x1b942cb8ad6993b 0x327e35186b90e66 0x82a62bc5cd18ad) (w 0x1b9c3718223058e 0xe401681e09943 0x30962408c249947 0x28ce35782e71465)) (q (w 0x792652c2e50da1 0x79603881a304e2 0x18fa64cc5d91931 0x2ee2653c24b0872) (w 0x2a444d14ca98d12 0x3cc53187889957 0x32b614688b101f2 0x32be28782e314e1))) (q (q (w 0x3212658cc1310a9 0x143c456885501ce 0x1504263857b075e 0x32ce15e801102da) (w 0xad428781bb1961 0x19c418a834b153a 0x268c25489a1115a 0x1f7c4d789a9138a)) (q (w 0x22fc0c58cb30fc2 0x150434d84c7051a 0x1e22658c2bd0022 0x32ce59d82a7017a) (w 0x1b6c15a81bb14d2 0x32d614688bf0316 0x7a265bcca3114d 0x20da65cc04b0bd2))))) (q (w 0x32dc65c8789017a 0x32ee15e8896996f 0x90411e889f196e 0xaf444f4cb7865a) (w 0x82c44b8327197b 0x29a415281af0352 0xa3445f818b196e 0x196f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(7,1053962173398220933),(8,1376296),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,968391028947189894),(21,7674638256168252850309),(26,7674638247921714299015),(38,1044962122310688903),(41,37783285731457754704044064),(46,314470925933316346883594387473),(48,1071984270166614182),(50,1843241),(61,106115020243117),(64,314471832295657679477908611092),(70,4462669916623847844076646281920645),(71,108313439240333),(72,77380661348778229594685602),(85,126455515512999),(93,10404224882845128286229),(100,168797668150216573936684183447023231483908),(133,102762974757773327792111636),(135,47525620721578902731620967879989755922),(140,8043649714781443809426),(164,9408839382824771715206),(165,7674705809612907577480),(175,309520072839514945129158246432),(192,137454457340082),(207,1315075283132653572),(214,314470925933316346884399898662),(218,810742502202318980),(220,1324083581899038726),(226,8560329678483520290951),(230,1035923583082487942),(232,14093884498192089227295),(233,2393604140929220610521119093817382),(234,77380661380303427791585442),(235,4686035992510107975709),(236,633896030576466281221019943071),(237,8707908145668477493415),(242,8560068465856640852101),(248,1432213955031851038),(251,14499618255385133416482),(270,6383316631413488566420),(284,130870278536229392593764366),(291,12618036868861905264725),(302,11990861078954968186946),(309,8892384591956164354210),(314,8633945523490613641361),(315,12617949347),(354,126941712344346214680379418),(356,130857454854310),(357,886434585716887172540965371971),(366,14020088509750529450013),(373,117268165960611931365933084),(374,8633945525140149616802),(379,9335106447525364908189),(384,1153061709319512237),(389,1062977070576345257),(393,309519165997544756919897989124),(401,106115690905630),(402,21103847432788343848839105142306635796),(404,8633945526239057166495),(405,9408893426020367302818),(409,977380080823631924),(422,38388006895679902000398401),(440,495214403462865439220048724035),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(448,188188649182078803550041849860),(449,1459212463857246212),(452,15503769735),(458,954875284611965060),(463,31240913386210107012432263249245265173528812208132),(467,9408812373322977894601),(468,4868332964281059952614886513688712),(471,12987070831177568526368),(475,963883583378350214),(476,1035941177416278150),(477,292188911367137385996664471572),(478,1035945575865442438),(483,1892568),(487,8265118743802991403205),(488,1080995317645164735),(494,990910679573217413),(496,38388006855146405641027613),(499,116558702747783),(501,15053020595190753755202),(503,923326993851793540),(506,932334193106534532),(509,986377388634980484),(511,119860593524899),(524,1540284404713701407),(531,128452427041132916653998094),(533,1153061706366836926),(536,29319661241973535297241117),(538,1040437078246555688),(553,2271892346101135253292025345753104),(560,72845344589573134576918664),(577,981902380739747986),(580,12544200349672429617172),(583,2352999702199755993894608833871892),(584,12986944727638820388893),(586,58490737831276090447835880844184715296),(595,1540282755513507910),(598,981897982156210240),(604,35062649212482430412857364),(626,123314455468334038047637570),(627,99517748977797),(630,126035018123768025208995866),(637,9408852908469007302810),(657,9335065929974743187652),(675,1148555358832697534),(704,1531277205324726301),(705,15503056993),(712,2576168112700238546999185020272672),(731,108203546823956623799140390),(733,15571099841),(734,15503909065),(735,1157564750667579456),(772,1639371844329504812),(773,1639378441399271468),(781,1135039063399170220),(793,9445881516149314142367),(794,1974465),(799,1080995317645164718),(800,1144046262788145326),(814,1022574139820154865835433451590),(833,126035018231867610875183154),(848,140753059455189),(858,14093884494344469831742),(865,1017933926738911410),(866,1144052860663316666),(874,103065538357668497993728060),(876,15973802081),(877,12752167047),(890,1720444884026638398),(891,117110941851805),(892,1148557007496159389),(894,5213210682848442147901098020618372),(902,140204713058524),(918,114852565098911132782338093),(919,14351864145614343290884),(920,314466089824209518745889587232),(921,77380661434353220322762914),(922,14352044302795457003554),(923,15089733908562725355524),(924,77682782123219643855609992),(925,14352044320389790793794),(926,12654903335411828588624),(927,1153061709319880894),(928,8633945526240131063985),(929,3547445),(930,1589822351414583366),(931,14315015698960621871108),(932,3350797),(933,3350799),(936,257518127491198472072242298888),(937,3547417),(938,3318043),(939,3350811),(940,2072817),(941,3547421),(942,3547423),(943,3252517),(945,3350821),(946,3252519),(948,8633945520741901713570),(949,314470925933316346884198572070),(950,1144046262788087982),(951,14794766178158820032578),(952,122408425186410819356295234),(953,14610298719827390726178),(954,14905446625006743552034),(955,15089914065743839068194),(956,3252537),(959,3416373),(960,93394131665628081068408852),(961,14647012050793696116740),(962,12617949357),(963,3350847),(964,80273342496803),(965,4549831185262757827352177112546658621428334621),(969,80273342496875),(970,756685010740740136),(971,2576145825245690521095919175467039),(973,1967626490880917485956264448360480),(974,3547457),(975,900800198816596040),(977,77380144839928223009882272),(980,2576145825245727450618361171550216),(981,3481929),(982,314470019017617729175188652064),(983,954843394345042004),(984,12950091770787864870978),(985,66497856775239681491239059),(986,864771401797632064),(987,1134987379439861884),(988,1143994578694602878),(989,1080944183911415920),(990,1153061709319749791),(992,2097393),(993,62870636653085369849487502),(994,869298644079460476),(995,14093884498194169970750),(997,2576140873485644109582156943425570),(999,8855473062466562695209),(1001,487341176321185540725606491530273262977062),(1003,963850593599782998),(1005,9298023808193998979227),(1006,1035908187637710950),(1011,3514721),(1012,106390158035979087915786269),(1014,12148121757),(1016,3449191),(1017,3481959),(1022,1008886589873487968),(1026,3481969),(1027,810728206269186100),(1029,124826092412252981700476978),(1030,657604719426961424),(1031,2576106208444387287372542238785567),(1032,9408970012502665863330),(1033,124523196739434889154707464),(1034,945863870582062508035707240510),(1036,8855391997672062066729),(1037,9445872513899875238061),(1042,3137845),(1043,9445602264932722991264),(1051,99517144924307),(1052,77380144799411771899379857),(1055,8486403092793753395252),(1067,106115020120092),(1071,8855473082259450224692),(1084,103366241099924),(1088,711649014467035166),(1106,815249400431542405),(1107,99517144924293),(1130,2576168112700828883343039884091474),(1131,810733703222796349),(1132,1153060609606951132),(1133,9445881516150522241214),(1134,9445872506202152771741),(1135,9445881514501254660255),(1144,9408979016953409847456),(1156,77379886400860856299815057),(1168,17181638825),(1170,12987016787981905764384),(1172,12987016787981905764417),(1174,103366241173637),(1176,2150145892881844370974053398265860),(1177,812122821762973238486863740936),(1178,140203907547337),(1180,2109610786955935926285395390889992),(1182,633901773306272447823716139170),(1184,17181630677),(1229,103366958043230825345597513),(1230,103366958043227526810714191),(1231,846776247090651269),(1232,14093884498194169839678),(1233,12618104422856315822165),(1234,7708157486397560813708492415868996),(1235,1720444882952806462),(1236,3383639),(1237,2810185),(1238,255044061096568090692025655304),(1239,3416445),(1240,3121505),(1241,2535603292888878138225496202870864),(1242,2535603292888878138225496202870816),(1243,115457101795695841719935038),(1244,544759509646406076895413289100),(1245,12618036865563303231561),(1246,77379886400854259230048413),(1247,1153061709319864540),(1248,841834288957420180642357387284),(1249,102762974726247580644745236),(1250,3383679),(1251,3137917),(1252,140204712902846),(1253,2535603292889062664220725840937040),(1254,140204713017564),(1255,8707854093673433104436),(1256,1067452076055724084),(1257,141304223498304),(1258,141295566454848),(1259,977386677893398592),(1260,106389051217826615440973855),(1261,114852565098911130903347229),(1262,141304357945408),(1263,141295700901952),(1264,1153061709319733436),(1265,2892119),(1266,3137889),(1267,14130642861308324216864),(1268,140204712984792),(1269,103669742959008987713650758),(1270,140751985516713),(1271,3416405),(1272,106691983639995675218427924),(1273,128105990062120),(1274,2393564522011669832017055712854048),(1275,3137895),(1276,1044962122311188649),(1277,3449173),(1278,14093884494345342271571),(1279,140204713017532),(1280,140753663336649),(1281,8633945523490613698722),(1282,1153061709319749822),(1283,14130714927699797540944),(1284,2150158270771006118241827568320546),(1285,103366241001619),(1286,117110606307475),(1287,12986944728738600517663),(1288,846776247359185044),(1289,123314603042287727034376258),(1290,12617949332),(1291,1053947328648847525),(1292,1148548761762881695),(1293,1071984270166769833),(1294,139100368904340),(1295,108207678930658481849253958),(1296,1148546560659128482),(1297,3514709),(1298,17114833128),(1299,127554691555464),(1300,3383655),(1301,9408979016955221942434),(1302,8633927509092104257698),(1303,945889557857612051978576912446),(1304,703187724824897537175839735820),(1305,114852638899398225428914205),(1306,972894630990479507),(1307,76169411045732989051043988),(1308,7822320306140880773172),(1309,15200680120022714744861),(1310,1044959372391325892),(1311,9482765988852080984242),(1312,990910679573217485),(1313,1157541660923166784),(1314,105565197238336),(1315,1044959372659728548),(1316,15571001545),(1317,16040476847),(1318,1044959372659425413),(1319,3449175),(1320,3137879),(1321,115759001083088888255889478),(1322,3449161),(1323,2109610787560398836092709978243080),(1324,2109610786955935926285395525107720),(1325,2109610787560398836092710112460808),(1326,1153061709319880926),(1327,64079746868077093224218708),(1328,15571017941),(1329,99517748904069),(1330,76171182126846889913057476),(1331,76171182140357687318487176),(1332,9335106447525834768546),(1333,9335106443127318438036),(1334,14020592917858611003452),(1335,15385147574505182036028),(1336,2535603292888472296343975930331168),(1337,2535603292888472287334577115463712),(1338,633902377769191254640641196191),(1339,12148048020),(1340,314471832406338143370275766292),(1341,9335106449725394895010),(1342,2793801),(1343,8560081976655388745861),(1344,1139538264241840292),(1345,17114661089),(1346,29319919509905216216023072),(1347,139102651064513),(1348,106389051208818866430148639),(1349,137454121795771),(1350,15827743316089871466576),(1351,14130642861308592717904),(1352,3514711),(1353,262470492037476336092465086468),(1354,139100368904339),(1355,139100368904325),(1356,102762273731957281459183645),(1357,127558516768837),(1358,14020097521899197399100),(1359,106389641527148872540430368),(1360,2535588435190149223542019976560672),(1361,1148548762434330850),(1362,12581116359116990382112),(1363,309521886043754414385807376404),(1364,102763306749625409194074141),(1365,77078245219249011094184093),(1366,102762974726248130534875156),(1367,12654903335411828588576),(1368,140753059373269),(1369,990910679573217481),(1370,1148555905367113890),(1371,999917878962176135),(1372,114852565098911132782436397),(1373,3514697),(1374,77379886400854259230040221),(1375,106389641527148872540094481),(1376,98966516178965),(1377,122060220833927),(1378,3121493),(1379,4706078626515515369947978233716756),(1380,7708157486397560741648699153154068),(1381,15772155945),(1382,1153027620096827559),(1383,42540184515162581868990440970974199952),(1384,14020376745076497219676),(1385,114852565098911131373248581),(1386,277331515939624790701357154348),(1387,12617949348),(1388,14362632350),(1389,314474553079800153585719427120),(1390,70730683680981960566825122),(1391,812122821504678280811744927752),(1392,12101573072442572193833),(1393,66497856896837421320347788),(1394,1153061709117513823),(1395,105565196288041),(1396,132506722246871),(1397,137454121820307),(1398,109964048269365),(1399,37783322674486047780020244),(1400,14020088509751603462227),(1401,127558517104804),(1402,14093884498192089202719),(1403,14610298737421724516418),(1404,8633927506343123763357),(1405,7084401004151520624668),(1406,14020088509750529646652),(1407,1139543212446990500),(1408,3023201),(1409,141304357945456),(1410,141295700902000),(1411,9408830389920510238877),(1412,1080949679992774677),(1413,1657386792460812336),(1414,99517749108884),(1415,16980517096),(1416,16980443329),(1417,292188911588520834529724375060),(1418,900799097895395409),(1419,1139538264241578148),(1420,6896593737730156223338284726239252),(1421,105563586043937),(1422,287229897655069168270947024904),(1423,138549740404801),(1424,123707943616576),(1425,128106527326280),(1426,869291495844470845),(1427,2535603292888287801877792377241620),(1428,16175079625),(1429,17181614281),(1430,1769673),(1431,1843401),(1432,70126036420845093461983364),(1433,140752992272585),(1434,12618144960200697258015),(1435,2576175540341064627155384631164976),(1436,102763306749625409193877524),(1437,12617949317),(1438,15101264065),(1439,108203214782563847118676038),(1440,77380661420845722727334094),(1441,8597155632980245651604),(1442,1013430327178879174),(1443,77379886400857008009109649),(1444,14295834793),(1445,2393596711475411674350242604179526),(1446,17181712599),(1447,12987016787982040104977),(1448,2535603292888140214412753074626580),(1449,314474552157359355011298205716),(1450,14093884496544566927454),(1451,1153060609002537147),(1452,9372081014208897974367),(1453,1135039063399170189),(1454,314473646569812802011128143903),(1455,272378244514519284621985234982),(1456,17181712597),(1457,16175128801),(1458,2097353),(1459,1144019871287582878),(1460,15503769766),(1461,314473646385435442613838397520),(1462,14362591365),(1463,307042076882473917298936135724),(1464,633897844481704544924962390160),(1465,15101255873),(1466,76169411045732988648333445),(1467,106390158035981287140532256),(1468,7084274891259944075280),(1469,8117540288163510395037),(1470,1148557008100139198),(1471,106389641527147773028835360),(1472,2097383),(1473,8633945525139679756445),(1474,9445881521098324426911),(1475,115457101795695840444506143),(1476,1657386792460812368),(1477,1950107019310694408),(1478,118210385412126),(1479,869283249304879120),(1480,106390084249003342833516576),(1481,1711506404651393084),(1482,1711436585663029340),(1483,127005539819679),(1484,14020088509750529458235),(1485,14093884496544902029359),(1486,75564874335441879278280861),(1487,14130737436900499054677),(1488,140200686010534),(1489,103366240837765),(1490,127558852575396),(1491,1153060609606951100),(1492,8855473099851636269140),(1493,1035945576267300947),(1494,8855401035659521876039),(1495,17114529985),(1496,124807187701924),(1497,124806717800596),(1498,1067447680156934276),(1499,14093884494344268161071),(1500,1153027619425738912),(1501,1148557009173881022),(1502,1745097),(1503,14020088509750529499195),(1504,125732639166975970152038438),(1505,869298644079050780),(1506,14093884496542821785631),(1507,9298023808193663434908),(1508,1153061709118161007),(1509,117110136520837),(1510,1153061709319389359),(1511,1017928977191755954),(1512,15571017929),(1513,11946737727),(1514,38388006855147505152696351),(1515,139101174407316),(1516,139101174407332),(1517,63477086919457340732263470911231213598),(1518,1720444884563615838),(1519,99135754527527676485877801),(1520,108312969494662),(1521,76170185763930494244798588),(1522,8117535783463230546077),(1523,981902380337037398),(1524,1148548762098712766),(1525,125732639139953822296227878),(1526,23386178458785995238754311203464449587774843256852),(1527,8560262144832692625606),(1528,9372080983420290474079),(1529,2576175539736011349473519827648544),(1530,2576175539736011340464119670374431),(1531,70730204155725630730969234),(1532,2576153251072795861969193006268445),(1533,120960709206164),(1534,812165441415759651551266258985),(1535,1022576860456714378504642904114),(1536,3995892212767469942516154976436232),(1537,106390084249006641569333277),(1538,959366236432547868),(1539,72845455265533976401526924),(1540,2576168112700718175857000131002400),(1541,2352999702804366491168061698342932),(1542,1761481),(1543,2576168111189302646921681728897056),(1544,14093884498194169970782),(1545,70730019575680607756501149),(1546,53198639737299335484866695),(1547,999919528296767623),(1548,17181630665),(1549,12544348968460132958237),(1550,7084310912915574169664),(1551,1769641),(1552,106389051190798420002734111),(1553,104465551450281),(1554,1148538315999994054),(1555,108207678930658481849253926),(1556,60450460408816211336028227),(1557,1144052860663316671),(1558,119861130461395),(1559,106389641527148872808988745),(1560,16980312257),(1561,12986944728738331959313),(1562,118211795820713),(1563,2576175539736601708340871393149008),(1564,16980386008),(1565,17114603736),(1566,15680241429891399876688),(1567,106389051208817217095598111),(1568,1153027620096704671),(1569,2576145825245727513670405222178824),(1570,12618036868861905264713),(1571,15237474527328661594185),(1572,292183169190877665041144496160),(1573,240188780625143527393370308625),(1574,15237542081323072151634),(1575,1974488),(1576,15089778950056423038980),(1577,124255820685381),(1578,990910679707459785),(1579,108203214796074095909396553),(1580,569519521424225367597751271558),(1581,14093884491596093440062),(1582,115457101755155197662339103),(1583,2292184663456931934276724996833312),(1584,16175005889),(1585,547205164254908450115043344416),(1586,1044962118485704840),(1587,20771581045703950444968155034079952928),(1588,1044942877837525140),(1589,8560194582591139020881),(1590,62870636653085369849487496),(1591,17114833112),(1592,2535603287145963963700646479626272),(1593,9371954918370355814558),(1594,16980517095),(1595,1071984270166999137),(1596,129757943226532),(1597,2089201),(1598,15839584452),(1599,15503753325),(1600,52896666541324006669254792),(1601,14093884498192559169598),(1602,12148088980),(1603,8560194566646207381637),(1604,8523301078498788278405),(1605,981901280825409620),(1606,68009641239055374371422353),(1607,1144046262788145329),(1608,103366643851433),(1609,314474552895283167754157989920),(1610,9334917296341484306460),(1611,7261830582517546880698291272876038),(1612,15503769769),(1613,2576175540340953888138649525747744),(1614,2576175540340953888138649257287712),(1615,9445881522748195774626),(1616,633901773896631326170330546338),(1617,792726454291046533),(1618,114852565098911131373051949),(1619,131957436235919),(1620,1153059506269577376),(1621,15827837891681777803349),(1622,99515735130147),(1623,2535603292888472296341775363342365),(1624,54708579373559977955827747),(1625,846776247694442531),(1626,1139515171477463075),(1627,139101040189475),(1628,96768366002311),(1629,11274821667),(1630,12885237795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614022,get4 s2614022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2459d82fd1979 0x32d444b86db017a 0x1e5c43a4cbd996e 0x22e40b080f1195a) (w 0x72442a878904b6 0x287453182d7113e 0x32f41538bd714d6 0xa3415a86db117e)) (q (w 0x1d644628cb5112e 0x1c2c64f4797996e 0x22fc0c58797119a 0x29ae21d80b28f2f) (w 0x215407a80e30f11 0x2f40ab816110ea 0x32b62708c3a993f 0x2f5446687ed1441))) (q (q (w 0x21d445884c308e2 0x1e2407a86db01f2 0x62c07380e3115a 0x2f43cb88c9117e) (w 0x1540ef8cb8996b 0xb1c11e8a2c83bf 0x440ef8ad703c2 0x22fc0c586a7057a)) (q (w 0x28b636d80550096 0x68456b821703c1 0x233415e80111442 0x28b426e88b51962) (w 0x3e402a80ed1162 0x62c00486db0096 0x232465a80bd117e 0x85c6514a2d8f2e)))) (q (q (q (w 0x2dd61598b75196f 0x1984550844b1189 0x136445a85a30c06 0x22e434984b91162) (w 0x101c6284cb9897a 0x28c43c5857f014a 0x1d6c3f088c5050a 0x23343e489ef0e26)) (q (w 0x22d42388cb11672 0x22a426d84e11162 0x7ac25e82171972 0x70c2f486a70d46) (w 0x145ba82b50376 0xa3445e88a303da 0xb8c64f80c70692 0xb401c803b1676))) (q (q (w 0x1e2407488ad0a26 0x1e5c46480bd145a 0x22a2002ccb510aa 0x133c35381ed8bce) (w 0x1465d478b897a 0xa607c8028800b 0xa445884c903d9 0x12f4353878b115a)) (q (w 0x146428cba8053 0x22c407b8874800b 0x187c60485410a92 0x233446286af0d32) (w 0x2fb2516c7170e4e 0x1a4c06988cd0a92 0x12cc43a88ad0122 0x22fc0c580f709aa))))) (q (q (q (q (w 0x29625bac50f02c6 0x1a41ce8bed8896 0x179c2f188a9118a 0x1a942e58b751162) (w 0x58c2878a2d0d46 0x29dc0148065116a 0xbe43cb88c9051a 0x22e411d82fb10aa)) (q (w 0x227c45f82ed0392 0x2332014c18b000a 0x2ce40a487bf17fe 0x1a7458984710a6e) (w 0x144c34981930322 0x28b45ba86a48293 0x21d40a98b73116a 0x144c0a488b101ee))) (q (q (w 0x1e2407488ad0f16 0x22e401480c7017a 0xbe442a81c90476 0x22fc0c582fb05da) (w 0x227c3cb88c9051a 0x15415981cf000a 0x1da414680551966 0x227c14688bf0316)) (q (w 0x1d040f44029800a 0x1b6c025805503be 0xa9c15280bd0f12 0x52614688bf1676) (w 0xbb40efc32d1845 0x227c01488970292 0xa3445f818b000a 0x1a741ce85b2800b)))) (q (q (q (w 0x2292014c193031e 0xb40f3414981d2 0x14dc254418b834e 0x72416445b39352) (w 0x1d064fe84a88593 0x2c5a3b4c5e90d45 0x17a4530478b835e 0x215620b83948f2f)) (q (w 0x1caa43ac4d91875 0x160c45c48a58bc6 0x1bba45fc6ef16aa 0x1a8a4fec6af0a82) (w 0x141c5564a2d8e2e 0x170c21983b6955b 0x15e44f288be96eb 0x201430e865097ff))) (q (q (w 0x22fc45c882d0db2 0x15045ff86cb16d6 0x3fc600849e917f 0xa7427e80c701fa) (w 0x1dfc0c688bf17fe 0x226c34a868308de 0x13240c88193000a 0x7a207fc5410896)) (q (w 0x10cc1db8c8f009a 0x1b642c781c31932 0x128c07f85cd1172 0x233439388c5077e) (w 0x225c2f486a30e2e 0x136002889b0576 0x1a9c02684dd1169 0x226c15d88970bd2)))))) (q (q (q (q (q (w 0xae444d404d800a 0x2ef445440ff800a 0x22b407f889f009a 0x6360ac8c3e809b) (w 0x226a3bfc5cb1459 0x225c45fc0050576 0x30063518b6b8bd2 0x233407f889f0e2e)) (q (w 0x2aca026c04d0d5e 0x17b45244ab389be 0x30fe15c889e9877 0x176c3518c8f8e4e) (w 0x30ec45480291172 0x1343f780051136 0x1e3c1904c9f915a 0x142c1a481590ede))) (q (q (w 0x26842be86250a02 0x15044fe8bff0e56 0x7d40f786ed0d5e 0x1f8436388bd1146) (w 0x112c35184bd1052 0x22a435384dd116a 0x2314456804d1492 0x1c5c61f478f993e)) (q (w 0x1a8c3c788cd193f 0x225a3c7c0051136 0xa445c85df0576 0x1e3c0f680051136) (w 0x226a014c04d0fde 0x7b63518005191e 0x27f4466877f187d 0x137445a86d90c3a)))) (q (q (q (w 0x20a4002889b0d4e 0xa42e588ad009a 0x17340f688c4809b 0x2924454804d1172) (w 0xa601485cb115a 0x1a8a026c2930569 0xadc44b477f8e4e 0x30fe1cb8c988f1f)) (q (w 0x138c647c5e91505 0x227c44b8baf1963 0x1444d80ff0576 0x32ce1df84850946) (w 0x22d465ac5e90b75 0xaec44f8507112e 0x1a543df80ff0916 0x1444d80d908e2))) (q (q (w 0x327c3514cb98986 0x22a42f380051136 0x202c35788cd1966 0x1a540c981911972) (w 0xa4002889b08e2 0x6462828b7e8053 0x1c8407fc0ff113d 0xa660080291192)) (q (w 0x127a405c9a91345 0x100c28c4b7f8d0e 0x30061498b9c8a33 0x2eea64fc057076d) (w 0x2e0445c4bbb8662 0x1a6c46687170d3a 0x176c3514cb38052 0x175c45c45db8e26))))) (q (q (q (q (w 0x322265cc0290d3a 0x15c3c483b70356 0x70c64c82b5052a 0x1b6437f86370946) (w 0x2a0c45a869d1172 0x1a6c4668cb90d46 0x1444d878f0052 0x7b2014ccb3113e)) (q (w 0x298445841ed8bc6 0x22fc44b85e90052 0x163c25a89f88f13 0x20b43c88bda8f1f) (w 0x18143f985490ee2 0x63c61b85af17fe 0x228c0fa81ef0326 0x1444d8697117a))) (q (q (w 0x1e2445685070d5e 0x1a640f688c50c3e 0x112c3c788b90b9a 0x22d445488cd1192) (w 0x136426d87170e42 0x22c435386a3097a 0x2dac0f688c50052 0x3fc45f88970692)) (q (w 0xa601e8394800b 0x2d6a07fc4b51931 0x1c44180418f883a 0x7b62698c548327) (w 0x13920f7c17d1919 0x134461941f58bea 0xdc634c83708603 0x2dba20ec6951465)))) (q (q (q (w 0x13040d644d38bea 0x139634e865c835b 0x2fe232ec69b0e81 0x1504407474182c6) (w 0xeee26483ba8f13 0x1d023c8c69b13f9 0x645fb4741899a 0xe060028380901f)) (q (w 0x2c3a41cc7191071 0x105c37548978bde 0x132423c84aa9137 0x1a8a23cc69d073a) (w 0x17a40f1489f8bde 0x22a61ce85ac9147 0x121a456c6b90d21 0x26bc4f7851115a6))) (q (q (w 0x22d62878bf49163 0x22e62a4854312e1 0x22e444385411129 0x1bee37d86909173) (w 0x11444a682751081 0x11344a748bd8896 0x6440648bf88a2 0x212e4258015001e)) (q (w 0x24c2462c70b14b9 0x1814245848906fe 0x195a365c0050d96 0x134a119c22b0466) (w 0x134e3288657041a 0x1b42464c9e716a9 0x115c00748cd85c2 0x1c3c3de49e788be))))))) (q (q (q (q (q (q (w 0x27f6345849e8e1f 0x100e2be84030af5 0x1f2a355c71d0d55 0x1439747cb800a) (w 0x24c600289308e5f 0x1e0a39bc0050e6d 0x140034783800a 0x1dd60028774800f)) (q (w 0x1dca3bbc0050eed 0x1439a4773800a 0x7de00281f68e6b 0x322504c0051411) (w 0x141cf40c9800a 0xe7e2778570800b 0x42519c43d1411 0x112c3cd4b0f8bd2))) (q (q (w 0x14643b787d88f37 0xade15b80108a33 0x28225adc0070ee9 0x260a12bc45304ae) (w 0x17bc2ef85f3175a 0x2dbe2ef86a696d7 0x163c0e185d90b85 0x2fde44f899497b7)) (q (w 0x1dcc5fcc7650371 0x2f462f98bd08ee7 0x195a5ffc4d91871 0x12fc1924c338896) (w 0x13fc60543258a82 0x543fe4c398a72 0x31564bb8019001e 0x300a646c73707d5)))) (q (q (q (w 0x105444d4c0382ce 0x7a401781e29137 0x36406888629967 0x2b760cb8adc9973) (w 0x168a65dc4c31345 0x80c18641b18362 0x28843844cbd83f2 0x32361be8c8c997f)) (q (w 0x12a2660c3571701 0x1b92661c69b0aa2 0x1672662c5fb0c02 0x17ec1f9859b0052) (w 0xcc44c94cc78bfe 0x13e02783b69993 0x17f42e180590b81 0x310c4b540598bfe))) (q (q (w 0x17f413f8ace9887 0x2b3e2fd83f907e6 0x166a4dbc6af136d 0x332e2ff85fb070e) (w 0x1da2664c6991991 0x2d344bb4ccd86ae 0x201459a8c3317ce 0x2534415882d149e)) (q (w 0x1abc30f85e70de2 0xcbc4c9888f0d46 0xfe41f985cf0662 0x263c664831507fa) (w 0x13746634ccf998a 0x166c1ec846919a3 0x9fc2f186650d52 0x33344728ccf1316))))) (q (q (q (q (w 0xd5c1a98cc11302 0xfe41f985fd049e 0x2b3a13fc5ff0bf6 0x199435483d919a2) (w 0x17f439385e30b36 0x331a1a9c5ff0bf6 0x11ec62c43d994c2 0x3dc5f344699586)) (q (w 0x2cdc2a48541111e 0x824461824f117a 0x173c1fe83f907e6 0x187c34c8721131e) (w 0x121a332c7171326 0x141c25f847113de 0xdec4ae88290d26 0x25ac2cd8ccb0f22))) (q (q (w 0x187c3328c0d0bce 0x1c8438b898f1326 0x19462a85ff0bf6 0x23941fe83f907e6) (w 0x264a332c3531316 0x1944bb4acf8e06 0x33062f38cca98b3 0x25ac2a08b37117a)) (q (w 0x824461824f1282 0x26bc5688364998f 0x12fc64e882902a2 0x141c35785410f22) (w 0x152407b888e95a3 0x93c60c88bd166e 0x25aa104c2091186 0x82445ec69315a2)))) (q (q (q (w 0x82613f8cc712ba 0x822461c6071411 0x1a6433288e50b9e 0x31641a9898b0c3e) (w 0x2a34404420991ca 0x2a36619844b098a 0x15045468cc11299 0xfe41f98c550a66)) (q (w 0x173c03284fd07fa 0x18042fd86e30c3e 0x2d344a08532951b 0xc0c3718a8d17ce) (w 0x93c104898f198a 0xff41fc83f30c02 0xd4c4c588e50bf6 0x18043328acf0cca))) (q (q (w 0x1c0a104c27f0bfa 0x73415a43538e2e 0x2a361cb8c6a8ccb 0xad2567c7211989) (w 0xa343324ad18156 0x1f1466246658db6 0xd4a3e2c205131e 0x316630085fd04fe)) (q (w 0x25342708ccb0a65 0xfcc2e585cd0d52 0x137c2994c6b87fa 0x33061fe83f309c2) (w 0xe744e18a7d0795 0x14cc34b8b4d12d6 0x13f41fe83f312ba 0x270c4a08c429387)))))) (q (q (q (q (q (w 0x33044a6844f00ce 0x31ac43680d1097a 0x1f1418188ff1242 0x263c3908acf0dc6) (w 0x212c2fd8601049e 0xfcc1fe83f904f2 0x9ec4c58c591326 0xe741e246018412)) (q (w 0xf641bd896b1387 0x17fc2fd85e90b36 0x195c4018a55077e 0x200e30f85cd089e) (w 0x136c62a88bd12b9 0x200c4a684e109be 0xfe41f98921097a 0x93c30f869907fa))) (q (q (w 0xfe413c884b04fe 0x262c30083f307fa 0x31644c9820904f6 0xf6660683d884ff) (w 0x141c2a0816b1811 0x1ca44ae896b18aa 0x17344a68ccb181a 0xff41fc83f30b96)) (q (w 0x22f6357861f0d32 0x29842bf850712b9 0x15044048be70fce 0x5ac2f98b370cae) (w 0x200c62a894d08a2 0xff41fc83f30e52 0x262c45e861f0d32 0x30d44ae48039326)))) (q (q (q (w 0x13442668be7129a 0x200c3948c55098e 0x212c62c860104fe 0x93c104827904f6) (w 0x8261fe83f907e6 0x9fe1048b331301 0xfce10485d71301 0x25dc39484d90d51)) (q (w 0x170402c8c77076e 0x17fc1fc85fd07e6 0x9fa02cc2091302 0x31dc4bb872909c2) (w 0x17fc2fe80590bba 0x4202cc2091302 0x17ec185420980ca 0xf8a13fc8ff0bfe))) (q (q (w 0xae413f430b8cc6 0x23921f9c059122e 0xfce1f980591596 0xfca1fcc39d0fa5) (w 0x7fc0e782810bc6 0x239202cc20500b2 0xfcc02c81ff8bd2 0xfce1a18b8480b3)) (q (w 0xfe21fec5e90411 0x76a1fcc9a91452 0x188c50441db83ba 0x141c25f857a8bf7) (w 0x198e2638c448c03 0x293c3318a491299 0x263c30f87911056 0x1c5c4c985410e42))))) (q (q (q (q (w 0x17fc2fe8c771302 0x1ca44bb87271316 0x268c4ae46638d46 0x1e444158a4f0cc6) (w 0x1c844c784c70a82 0x31dc4c0861f0d32 0x17fc2fe872912ee 0x1c5c4c987271316)) (q (w 0xf644b545fd8d46 0x28a445443d98bfa 0x15f446487df0cee 0x187c34c844b0b9a) (w 0x9fc47245fd8a82 0xf6448b82bd0572 0x325c003876684ff 0x17fe2eb827e87b3))) (q (q (w 0x58c1b482fb10d9 0x232202cc05902a2 0x262a331c54902b2 0x9fa3b3c27f0bc6) (w 0xaec47f47d38bd2 0x1f163e988e50f8a 0x143c4ae86f710d9 0x1abc2a48c09193a)) (q (w 0x264c44784bd0c3e 0x3324198832f0d4a 0xaec47f80590cca 0x239410489770f8a) (w 0x17fc4c082050fa6 0x134433140598ece 0x223c2f3894d0896 0xaec47f8665065e)))) (q (q (q (w 0x263c35787d311ca 0x1ca4390899312ee 0x26043b380590e2e 0x16613f82050bfe) (w 0x112c26285410af1 0x17fe26285fc840b 0x245c15e81ff04fd 0x294c5aa405980b2)) (q (w 0x1fc445441ff8d32 0x2d540ff882b0cfa 0x9fe1ce861f0d32 0x1bba332c0390369) (w 0x1fda314c5450c52 0x1a41e647678e6a 0x162623185888f8b 0x1f4e35982db0d9d))) (q (q (w 0x19423fbc6af16a9 0x1dd2401c657041a 0x31c642484b84a6 0xc6418b877490db) (w 0x22c623888b0911f 0xf4e1eb83d30b45 0x2d541ebc6770b5d 0x8d42d748bd8c3e)) (q (w 0x158438748e58462 0x1dbc3ec85168e1f 0x1dbe17e8c948a2f 0x22223ecc6511311) (w 0xe0247fc17302fe 0xfaa1c0c0210786 0x152c2a786af1162 0x245e0e585c48787)))))))) (q (q (q (q (q (q (q (w 0x1bca4a6c6b7170d 0x28824aec6b70582 0x25ae02c83311142 0x25de288850315ed) (w 0x2606449852910a5 0x2414481870d1201 0x262e1988b7c8e1b 0x263e0cc81970569)) (q (w 0x6d24c9c3310e09 0x1641954a538c2e 0x82e02c820a8657 0x2af2194c0590651) (w 0x16439c4abd80b2 0xbde02c82f68e73 0x2992565c05915f1 0x1641764a6580b2))) (q (q (w 0x2b3e02c8b8285db 0x1e8a4dec0591379 0x16450b47a380b2 0x288602c8a20942f) (w 0x29ea0ecc05903b1 0x1645344a7b80b2 0x29d602c8a7494d3 0x3a399c0590e65)) (q (w 0x164484400f80b2 0x24f602c893c9213 0x5213ac05904e9 0x16400c401580b2) (w 0x2be602c8c128033 0x9aa599c059168d 0x164515426b80b2 0x23c602c88f09457)))) (q (q (q (w 0x3282048c0590121 0x1645014b4780b2 0x279e02c89e69407 0x32fa407c059101d) (w 0x16456e4b4d80b2 0x5960b2857e80b3 0xa341988bb915a1 0x2df617d8a1495bb)) (q (w 0x3c4034b8390ce 0xbae39a82ea970b 0x2de40bb81731065 0x2e1e0cb8ba096f3) (w 0xd9c1b482f90655 0xbb419583649773 0x2ee65dc826304de 0x23fc433817910a5))) (q (q (w 0x304e17d887282f3 0x2e1600c80151709 0xd941b4826f0655 0x2e1e0cc8b86986b) (w 0x310e1948a0306c1 0x31161958a0306cd 0x280a62cc40b0ca1 0x31ae1b48365064e)) (q (w 0x31de0db81ab03cd 0x21ea1a2c3450415 0x17ac6344c9581b2 0x325e2ec8ba498d3) (w 0x267a650c0d911f1 0x3c40dd87b71596 0xd0c4c782b501ea 0x6541544cbf851a))))) (q (q (q (q (w 0x3644804cc18332 0x224c65f8870998b 0x331e0d48ad6997f 0x17c613e85f103d1) (w 0x308a664c1a9192d 0xa341828afb1442 0x2b2c5084afb9142 0x3112508c3411442)) (q (w 0x1c6c61a82ef05fe 0xbdc13280ae986b 0x20c0978135028a 0x332e04e80ae988b) (w 0x33361cb8c99107d 0x1eda5c3cb8711e1 0x5fc43e4ccf81ea 0x5fc61a4cd182ea))) (q (q (w 0xcfc19c820a986b 0x2b5a669c7ed0673 0x5400d4cd58342 0x1baa66bc00f0032) (w 0x6a46344cd98436 0x299c20883e298d3 0x13b635884ec99b7 0x82a66ec04b03c1)) (q (w 0x14244394327864e 0x34c50e887299bf 0x287442e4ce1818e 0x4546214ce39236) (w 0xd8413781311887 0x6545ec88ca99cb 0xb5616a820a99cf 0x23ea193c32d064d)))) (q (q (q (w 0xdfc6464ce998b6 0x2b2c19c8c22991b 0x3c407a87fc99d7 0x1cda677c8a719db) (w 0x2a4a678c0cd01ae 0x29a46634cf386d6 0x2e9267ac8bb130a 0x2f6c42f4ba58352)) (q (w 0x1db45ed4cf78c3a 0xb5c6634cf99932 0x33f61318ace99f7 0x1b5267fcc6b137a) (w 0x1b56554851305ce 0x2aa60ca8a771139 0xa341538b0d19d5 0x340610b88a299d7))) (q (q (w 0x51c10e808b025a 0x3c440382b50672 0x1c9442f421d81ea 0x2cbc66686a316be) (w 0x70c5afc8fb0bd2 0x2aa4238821d036e 0x11c45af4ccd82ea 0x341659788f29a07)) (q (w 0x31c5548ceb1999 0x2dd65ba85c49a0f 0x2a6c1e44d098bbe 0x1cdc02f85e90356) (w 0x1f343e883c30f56 0x342447d883f1376 0x23bc23884a3077e 0x17cc27086a68787)))))) (q (q (q (q (q (w 0x3d41e188069537 0x2d8c3b685c28787 0xf0a5b1c5df0b8a 0x2a6c47980d7019a) (w 0x6dc0e18d028787 0x341c34682950786 0xf0e0638aa919d6 0x2b02681cc8510f5)) (q (w 0x154468183c3190a 0x34c43343c3818e 0x23e44448ceb1a0f 0x15040638aa90786) (w 0x1c7c3b443c38aa2 0x33ac686c9031a17 0x28744494d0f9552 0x33bc47c4d1190f6))) (q (q (w 0x6a677cd111a1e 0x69c07a80f101a6 0x343e063828d0552 0x2b0468780d310a5) (w 0x15042a883c319de 0x13844f643c3818e 0x3214647890499df 0xd0445c897c9a1f)) (q (w 0xa9c56581bb056a 0x307a1a0c28d19d6 0x344e1df8d1189c6 0xfdc31f4d158946) (w 0x345e34887090906 0x63e2d1818f007d 0x1a8c389838b0356 0x345447985f300e6)))) (q (q (q (w 0x3d424280f1100e 0x241443d83431392 0x20fc2724d159a1e 0x24a468487df11f6) (w 0x82a68cc4a3077e 0x32cc0f3823f042a 0x346447985f300e6 0x201c149868d0562)) (q (w 0x195a10ac61d052a 0x150c68a4d199602 0x128c687834111f2 0x21ca1a0c5371552) (w 0x21b45604d1581a6 0xf0e06383c30682 0x342447d85ab16bd 0x1a3415886831536))) (q (q (w 0x3d46668c11050e 0x1f345488d03105e 0x11c425189a317aa 0xf0c06386af0d36) (w 0xa1e4368d0d10da 0x141c34d816d1891 0x311440345ab88e2 0x43a341c0f102e2)) (q (w 0x1a0c43d831b129a 0x23cc3ab80750082 0x1104509883b0192 0x2afc5bb84fd0896) (w 0x5b462484030afa 0x1f7c41780cd01ae 0x1f544d48a910eba 0x1a6c06384711346))))) (q (q (q (q (w 0x225c480811d11de 0x177c47d40c99206 0x23cc27185fd0d4e 0x32aa087c8f90946) (w 0x16ac06445fd8d36 0x31c554828711f2 0x21b4560886d0786 0xa1e0638d0e8193)) (q (w 0x27e22d5c70b0ed1 0x91c25388fb072e 0x128c2428d108d07 0x23ec2c786829957) (w 0x141c2388c490d3a 0x180630087df1352 0x17cc351870b1206 0xa1c47c816d1956))) (q (q (w 0xf0c064886d120a 0x33ac17d887c8193 0x1bca143c28d054e 0x268c18a8a91105e) (w 0x246c0dd86af056a 0x1a6c50e82fb1596 0x31aa1e1c28d054e 0x1ca4197836719fa)) (q (w 0x154447c887b11fe 0x1ca467f46838a82 0x84417546f382fe 0x1b34160823505d7) (w 0x141c4d08c110da2 0x17cc3514c6b8d5e 0x240c3908c3109c6 0x17f4410882f18d6)))) (q (q (q (w 0x47434186f311f2 0x23b434d84a3090a 0x31c554886d1582 0xbec57d891c90db) (w 0x34c42e4afb823a 0x33f60ef82ec99d7 0xa341538afb19d6 0x17cc6554ceb818e)) (q (w 0x241438b86f30d46 0x33ac5608cab91da 0x31c55480c910da 0xce45658cd48193) (w 0x14244f8486d867e 0x2d423f4c4710fd2 0xc924f8c6af05c6 0x3ea192c16d0a0e))) (q (q (w 0xad4436823d19ba 0x21b61468acb0376 0x26bc2468c530d9d 0x11c44dd87cd13de) (w 0x2d8c54d88bb0f3e 0x1bb435783250ffa 0x8040cd81970026 0x21b44c783151196)) (q (w 0x128c16b83090546 0x252192c0e301ba 0x145c3a587890152 0x10941b5840907d6) (w 0x123437a84e9046e 0x20bc081813d027e 0x2a443a9875d13de 0x2c4c65d87d50f9a))))))) (q (q (q (q (q (q (w 0x1a6c238855102ae 0x32141928cc6812b 0xa8c43640a98192 0x4f62518cc701ba) (w 0x233c56c8343131d 0x2a464284a3027a 0xacc65b83388153 0x21bc30f81d2846f)) (q (w 0x180c12786610b1a 0x168c35181eb0b3e 0x11c44f888690bd2 0x1c945fb41d38d36) (w 0x25440d68325932a 0x26143f4897b1536 0x70c53481d310e2 0x8dc15a81b70376))) (q (q (w 0x2db40d3802d0076 0x321405e80ed1676 0xa3406484a3090a 0x3b466041d38152) (w 0x74c212c017001a 0x227a0e9c0a9090a 0x27dc2da44e98e4a 0x3ea28bc61f136e)) (q (w 0x27de05e80ed046e 0x2b5c3dc81a11441 0xa3415a89f71676 0x121407649f7817a) (w 0x1cac1cb830a96a3 0x2a6c25586a303d6 0x1efc4a989a90be6 0x144c59c869d0972)))) (q (q (q (w 0x11c44398999130e 0x128c6588c1e8617 0x84c6284b63890a 0x6442bf86d71426) (w 0x1d6c3f088210242 0x30e43e489ef1446 0x260c0b085131672 0x11c4497886912e6)) (q (w 0x28a42c68c2697ef 0x14dc3df8d171432 0x3124613c48b1433 0x1214433816d0a0e) (w 0x314e34e84710946 0x144c59c8a191625 0x2945fb869d18a6 0x85c142820b156a))) (q (q (w 0x2a6c35181eb0e26 0x128c2428b630be6 0x29616b834908e2 0x12e42848c8f12f5) (w 0x82c55a8c269433 0x1c4c10b85091892 0x2a6c35181eb12f6 0x1a7450c89510be6)) (q (w 0x29465f898502c2 0xb401d81370616 0x29a45a8801d16da 0x2f414684710546) (w 0xacc0e181bb036e 0x3241a48c8513ee 0x121425180a903a6 0x29459d8b50814b))))) (q (q (q (q (w 0x2960548c85017a 0xf9c052800d01d9 0x2a42428c85017a 0xa9c5348a36814b) (w 0x7ac1ed84e28153 0xf0a09bc5a30d4e 0xa9c1438afb0aa2 0x22820e9c28d1552)) (q (w 0x4740e9813d10ae 0x2c6c24a413d814a 0x2a6c2558911072e 0x242c4d487e10be6) (w 0x2ce425c87bf13de 0x244c48d869d0a26 0xad40dd81c314d2 0x2cec016803b046e))) (q (q (w 0x2f41f380fb01da 0x128c242885d190a 0x308a0e9c28d08e2 0xa9c58682ed064e) (w 0xa3467e4287851a 0xc2c59d80ec8617 0x12140e98287017a 0x29409e8485084a)) (q (w 0x10c09f40a58192 0x1f543a9875d0206 0x55c2a880951346 0xc3c19c86c710f6) (w 0xb1c18a8349113a 0x50410e40438d36 0xd2444e8b67027b 0x10c37682af0566)))) (q (q (q (w 0x86c680413f823a 0x4fc4828a2103a7 0x324052889d0566 0x17a40d58b18827f) (w 0x11c441f84e50f7e 0x278c55f421d91f6 0x5b441d82879346 0x32cc47c82650a82)) (q (w 0x1a6c10e85f31536 0x21ec18d80948787 0xf0a020c04101ea 0x32ca04ac90110be) (w 0x2542ef8061047e 0x225c0208807012b 0x324187820b0d8e 0x4741a480a5113a))) (q (q (w 0xf0e14982950d1a 0x109609f82b503a6 0x23e42a085070101 0x12565ea887b199a) (w 0x6ec15882f71206 0x22740648471084a 0x16ac1874425814a 0x74e15a829303a6)) (q (w 0x141c2d5cc8f11f1 0x23ec481869d1626 0x74c0dd81c305ee 0x4fc2128341120a) (w 0xd24052889d0192 0x2f411b80ee827f 0x8dc5b38042846f 0x1bb41a4889d090a)))))) (q (q (q (q (q (w 0x85c65180ee8087 0x10c15a83c3046f 0x4fc05e811d090a 0x1caa021c0c9014a) (w 0x1a8c0f583c38cc2 0xe42f48b5f0b46 0xbdc403802d0076 0x6dc0dd81c10386)) (q (w 0x227423886ed0086 0x2941a4813f017a 0x74c11b8a208087 0x74e05e889d090a) (w 0x14dc5a68ca7029d 0x1c4c47c85071626 0x1a7444e86a31506 0x7ac10b8ab511f6))) (q (q (w 0xb401c80fb0bd2 0xacc17b88071206 0x74c0dd81c10386 0x49c0918043120a) (w 0x324251813f017a 0x10e1a480a5113a 0x11c45ea813d10f5 0x1bd2091c2af113a)) (q (w 0x268c548882f19ee 0x240c44b869b0aa2 0x201c045812c824f 0x3c419c81470282) (w 0x48c093887b01ea 0x10c052889d062a 0x17bc1338cb28247 0x321a04ac68d012a)))) (q (q (q (w 0x13a447c413d8be6 0x20fc10e834d10be 0x82c0d1813d1a12 0x21ec07a8807012a) (w 0x227423884a317aa 0x4fe14982950d1a 0x4f4684885f0439 0x201c04a820b0346)) (q (w 0x4fc48188970082 0xad434682950526 0x227406484a30246 0x2782020c11d014a) (w 0x23e428389030e16 0x1a7458984fd191e 0x240c0b68600812b 0x1a8c541870b11f2))) (q (q (w 0x241404a88fb0bbe 0x29406480410682 0x11c424a40418086 0x1fcc41788bc8247) (w 0x150412387d11522 0x225c38f890111f2 0x1a7409189030d46 0x25448241238bd2)) (q (w 0xac447d81230682 0x32402081b70386 0x23ea020c043014a 0x13f447985df0972) (w 0xb4099813d03ce 0x504077808b0346 0x21ec15a8339028e 0x2f444e8bd5027e))))) (q (q (q (q (w 0x20ea045c48508e2 0x93c13888f300ba 0x3bc0d18ca3027a 0xc54093887b0672) (w 0x240405e889d090a 0x1760528903112e 0x3bc01c813d0439 0x217c02e82b50d1a)) (q (w 0x225c24280bd11f6 0x10c020808b1206 0x322202ec0a50192 0x48e07784e30072) (w 0x177c35386a30e3e 0x1214045890300ba 0x10c05280c90946 0x23ca02ec041017a))) (q (q (w 0x3bc25c8039027a 0x121464788f90a0e 0x2a0c091408b817a 0x48e05e85df0d4e) (w 0x1c2c3de8b6d01dd 0x25404585371206 0x174482812311f6 0x29406484a3090a)) (q (w 0x10e02080bd0086 0x1762518b5f09c5 0x20bc44b88bd1201 0x1f4454889030fe6) (w 0x15040408cbb0a0e 0x1a9c02e8a9b11f2 0x23ec2f4869d090a 0x2a342bf405d88e2)))) (q (q (q (w 0x27bc4d487e10956 0x5b4283848b0f7e 0x1c2c47c84e31206 0x241435386a31506) (w 0xec34e85e900ba 0x70c40388fb005a 0x2f402181b70382 0x11c425184850082)) (q (w 0x23e2020c0a50192 0x11c43f489f11a1a 0x12e428485aa8087 0x23ec021890511e6) (w 0x19dc472835080bb 0x1b5c1098a090c9a 0x15fc0c88bbf0da2 0x1f844108121133a))) (q (q (w 0x1e743ad89a91452 0x1f243df89ef1446 0x240461c848b11ae 0x1c4c0b085091206) (w 0x2a6c35188f90e16 0x23ec34e805d0be6 0x10c48288ef08e2 0x324052804110b6)) (q (w 0xad407a821480bb 0x150c43d83430db2 0x2ce44f787e11806 0x1c2c47c89030a12) (w 0x70c3518a831202 0x241402e85df0bb6 0x11c4020885b0086 0x106052889d0192))))))))) (q (q (q (q (q (q (q (q (w 0x288c4e2882118d5 0x10e283848b0f7e 0x24040a885f3021d 0x1c8444b8cff0d46) (w 0x1a0c47c80431206 0x47465586f30d36 0x23b444e8471090a 0x2dac3bf885e8087)) (q (w 0x150453c87910fee 0x1efc4e28cb511f2 0x11c425185131672 0x1c843b4405d91f6) (w 0x17602e89030117 0x23e42a085091625 0x1742ef86a30e52 0x1da202ec8ed0d36))) (q (q (w 0x3be48280958e2e 0x23b4021885b00ba 0x130c06480a50082 0x21b418488ca8083) (w 0x1a8a021c1a9198e 0x128c021405d8bbe 0x33d2052cc8501ba 0x6dc0dd81c3035a)) (q (w 0x1c7c07689950316 0x17a464286a3017a 0x1a9a064c48509d2 0x324688410f89c6) (w 0x29424286930946 0x1c7c27140c98d26 0x17a4091c6a30d4e 0x1a4c25180c912a2)))) (q (q (q (w 0x29a41e140c9890a 0xec0dd81eb03b6 0x3b4006818b00e6 0x32140d48cc7017a) (w 0x2941a486ed090a 0x3242f98a9b0d46 0x29a448d40a58d26 0x340c5830b0376)) (q (w 0x331c05e804301da 0x128c24285e9190a 0x2662052c693014a 0x17a464786a30e3e) (w 0x11741de83e28193 0x85c142861b07da 0x70c0f581db14d2 0x62c039803b0376))) (q (q (w 0x138c1f380ed001a 0x2f458280430c86 0x6a466386a30d4e 0x10e06485e9190a) (w 0x339c064c30b198d 0x128c24280a50086 0x160c47d40438d26 0x2c5a052cb550dde)) (q (w 0x2e7c0524127834a 0x1c2c47c89050a82 0x1a9c35184bd0e3e 0x240c44b85e91202) (w 0x19ac33686930086 0x1d42f840418082 0x4fe31885c28087 0x5061058ab51555))))) (q (q (q (q (w 0x6b613381bd03d1 0x82a0dec6170415 0x29a46488bb1162e 0x74e0f381eb0476) (w 0x1a8a0edc17b06c1 0x8762f782158e26 0x74a11bc8550b39 0x78a0e9c1a9144e)) (q (w 0x21520dfc1bf04ca 0x99e2cf859d0076 0x261a157c24f1145 0x3122158c9130e2e) (w 0xf6c39c430b82b2 0xd062f9858f174a 0x33ba1e1c6051185 0x20dc1b944258e3e))) (q (q (w 0x1ed224accc118d2 0x2c443b7885d1416 0x149c00c45ab8a12 0xcdc2a345db8a36) (w 0xc2e2a1830a8be3 0xef2300c5f309c5 0x10a61f283e90852 0x1a6c2a783a31695)) (q (w 0x193615c80408c63 0x17ac0d5838b0b45 0x1bce0e18d088d07 0x326402b875d8b1e) (w 0x1dfe3398a708edf 0xdd23f4c54313b1 0x3c4667483780ae 0x33940a3813090ab)))) (q (q (q (w 0x51e2ec8c648263 0x187c1ce84e51025 0xc7c3128a0890af 0x1cb457a86ef129a) (w 0x144428189af105e 0x32ec58987cd1522 0x1abc06c86970aa2 0xd6c621813290db)) (q (w 0x31dc3b548bd84de 0x1d7448948c388e2 0xefc25188c30ebb 0x113c42b875c9187) (w 0x230c02d8c1d107a 0x128c07a80f10f6a 0x21b443e85e9077e 0x246438a891d0d36))) (q (q (w 0x193402089070e4a 0x19343948b210e52 0x128c2428d129187 0x2b3c0dd8cb291af) (w 0xcc45e48e586b6 0xce472813106c2 0x2a9c433817909fa 0xcbc45b86970daa)) (q (w 0x1a0a098c88919da 0x222467681310c06 0x21b446b89470be6 0x25f44bc869b0d5e) (w 0x244465087170e4e 0xa5c23888c31256 0x19344ea864d0082 0x5e63b386088263)))))) (q (q (q (q (q (w 0x1e444d082db046a 0x20bc36886cd194a 0x1f3454889af1162 0x1abc28386971346) (w 0x190c48e80410a82 0x193448d85750e56 0x1cf44cd46d58262 0x12e43ae473d8896)) (q (w 0x336a3aec4a3077e 0x17cc03986830716 0x3c43da875d1216 0x246c283871301ea) (w 0x10434b81310c9a 0x26a436a84ab072e 0x1f840c6887d0f7e 0x11c406c848b13de))) (q (q (w 0x246c28380410d2e 0x2a9a36ac64d0262 0x11c435787910c8e 0x27143f085790a0e) (w 0x11c424587bf13de 0x19dc4f5475d8a0e 0x9fc1ce899b10db 0x1d9a458c61f0a82)) (q (w 0x8345db860b0d6e 0x141461986510dde 0x20bc36c82050c3a 0x26a454888050fbe) (w 0x261422585410fa2 0x2c4a3b3c4711162 0x36428389970a82 0x15043ae48bd8d2e)))) (q (q (q (w 0x5ac228857e8ebb 0x17a40ce81369187 0x1b44301867b053a 0xc8c1b082d70dae) (w 0x230c428827902ee 0x63445e875d112a 0x288c3a187e11042 0x141c24587c913de)) (q (w 0x1a5c23884a3090a 0x1eda09bc0d90aea 0xcbc07881730066 0x2a4a019c8cb01ea) (w 0x15f4010818d8882 0xcc44981590206 0x2544438848d0be6 0x13fc3a989ef0fbe))) (q (q (w 0x1d9c27e85090a0a 0x2c4c3ea87cd1352 0x36434b84711976 0x277c2a089951276) (w 0x1b5438b8727026e 0xce098864d0082 0x2a6428481631549 0xf1c1e78c7c826f)) (q (w 0x364577860316d2 0x277c0e78485086a 0x280c1ab804c879f 0x2c740ac8894809b) (w 0x12c3dc80f101b2 0x1340f48cb300b6 0xf3c38b88cf0386 0x277c15885070bbe))))) (q (q (q (q (w 0x15d4019869b0d3a 0x1a5c23884a30262 0xce261864d0082 0x19a2026c5f30d4d) (w 0x884097413188b6 0xce01987688443 0x246a1e7c117025d 0x65c0f144358572)) (q (w 0xf540f4445b832a 0xa721eac1c313f2 0x7c1e446d5833a 0x9c4132820a803f) (w 0x84225818c8ecf 0x316a0c6c1030afa 0x1a6c14348bd8636 0x1b1c32689d4850f))) (q (q (w 0x19344ef48d78066 0xcc36388d70a82 0x5be0b78abe91cb 0x22c42718b6f1225) (w 0x11c42518485077e 0x1a6c40548b18d36 0x1ed401c8c449017 0x228407a80f118ca)) (q (w 0x19dc318499d80ea 0x244c30f8b5509a6 0x56441e887d133a 0x241c2be815102d6) (w 0x242c2f9813710ba 0x1ffc3ef871f1162 0x122c27f850509fa 0x1c7448c880b0f7e)))) (q (q (q (w 0x1a5c23880d90e42 0x2a4441788d70082 0x277c34d88e51346 0x4de01986c70c9a) (w 0x241c09b85770319 0x141424687df0e9a 0x202c3df848b09fe 0x1b1c4ef871d1232)) (q (w 0xcc39088e50c9a 0x10434b847101b2 0x1292019c76911ae 0x187c1ce81ff10da) (w 0x2c042be41378d36 0xb5c36a44a58ca2 0x1a8c30086a48c63 0x193611e893c8c03))) (q (q (w 0xcaa36ac69b1899 0x10dc50241938326 0x42195c6b90e06 0x179c271480b8576) (w 0x1a94458c6a310db 0xd9c178827491af 0xbc619781771212 0x235a1b5c36b1919)) (q (w 0x121410488e58e42 0x202a4cec0330946 0x2b3456849d98066 0x160c48949e1856a) (w 0x2a444178b550dde 0x1bbe34d85411346 0x128c242820911ad 0x19b437749e38066))))))) (q (q (q (q (q (q (w 0x31c0698ce293d7 0x20541c4891293e3 0x1ed402b86db062a 0x142442e8a95152e) (w 0x276447689f11626 0x268c548882f133a 0x1b1c4ef85410d36 0x24644f589e313a6)) (q (w 0x277c4e9899d0eb2 0x22a240ac6c713c6 0x15d447248a98d3a 0x205448a84a3090a) (w 0x25d43b4820891cb 0x205448a872111ca 0x20542e58b10902b 0x26762e586a291cb))) (q (q (w 0x277c35149d9902a 0x33e411f83d493c7 0x1a9c271858f0db2 0x244c4ec871d1016) (w 0x20542e584a3090a 0x27ae37688e50aea 0x3c40f581ab0f69 0x27c63018655049e)) (q (w 0x27c437486310b45 0x20f443e807501ea 0x6340b581590aee 0x20143ef848d06f6) (w 0x1ab43a9874313de 0x13f428284ff0cf6 0x1f543e687d11352 0x11c44d180810dde)))) (q (q (q (w 0x150434d89070b96 0x234c30f80d90d2e 0x24642e6890b0b9e 0x27ac4ec88150e3a) (w 0x30b4545418d91ca 0x190410583f70d7a 0x2b5c2c786d9035e 0x12361468b9714d2)) (q (w 0xe241858b3b0b55 0x292c3b6887d14d2 0x244c14686d9091a 0x172c23884a3090a) (w 0x1a6c37688a1102a 0x23940c688ed0eb2 0x168c36f8bb08713 0x74c35383db0b3e))) (q (q (w 0x242c351848d8352 0xe242e785cd11a6 0x63447687591232 0x278c47288150b96) (w 0x63640a85cb0d8e 0x172c0c689d30d45 0x2c4448a418d902a 0x63640a85cb031a)) (q (w 0xe262cd8a530b3d 0x15de1c581b30b3d 0xe1440784550cd1 0x16742cd86bb04d6) (w 0x289c50181e884d7 0x2d5c342826a88ab 0x170a135c60d174e 0x6ac64b45ab8c72))))) (q (q (q (q (w 0x1f842bc46318716 0xd5c63683268cd3 0x1aee19382b486af 0x1e7a135c5e504d5) (w 0x1bbe00c800f002a 0x263a3b6c27b08b5 0x1642d5480f865e 0x300410545ab8416)) (q (w 0x234e0b08866902b 0xa219ec33d0689 0x1a142cd859d1136 0x178c306871d174e) (w 0xd162ea8c788053 0x6f22eac63f0e7d 0xce440a41bd8d7a 0x1b8a374c6e90c2e))) (q (q (w 0x63239fc6150a62 0x19b460442b7856e 0x63244dcc0b102b 0xadc46888e5857a) (w 0x276630b89fe856f 0xbdc37381bd0dd5 0x175619585d4837b 0x2c5a186c2c70619)) (q (w 0x1682375c61719b2 0x27145ee49e38436 0x17ee31085fa93d7 0x46a4f8c3950b41) (w 0x13e424144f789ee 0xa340a440c5818a 0xdbe1b789308293 0x11a227cc699136d)))) (q (q (q (w 0xdb41c0446989aa 0x1cb634a872c8703 0x502314c6990c51 0x5743c441419596) (w 0xfe634e83f88f13 0xf0a1eac5e107a9 0x17dc2fd43c38bea 0x17ee23b8c388bc3)) (q (w 0x2a213fc5cd04fd 0x131439e40a99982 0x4de2e681368e7b 0x12185c4c70615) (w 0x1b2436540058992 0x1b2e38f8b608d93 0x17ea022c0450701 0xbdc3744381897e))) (q (q (w 0x1b262fa86c88bf7 0x2b6439989d91441 0x1c2c5e68ad10686 0x11c460546e9851a) (w 0x239647280109263 0x26de2e985d11305 0x24124ecc94b0065 0x1214300870b0572)) (q (w 0xca4fbc18d0946 0x1a8c4a58a058b96 0x23944fb871f084a 0x172c2f989d8884b) (w 0x1af4093820a93b3 0x632093c5fb0d0a 0x1c7c35145fb8572 0x1bd41498bd28d7b)))))) (q (q (q (q (q (w 0x9c413286490416 0x1f7c41781e90afa 0x20ec4d48a9100ea 0x1a6c0e182871346) (w 0x23f40208541113a 0x6ac09e42879202 0x6ec07a80f1100e 0x3172093c89d024e)) (q (w 0x4f62a0869b173e 0x142443d812710b5 0x217c44d84fd027a 0x225c480828711f6) (w 0x23e4479854102da 0x1af434d84710bf6 0x1094472818d13b2 0x1bd43248040827b))) (q (q (w 0x1f7c417857d17ba 0xc544d189a91522 0xa5c14681c3056a 0x168a212c5410d36) (w 0x123430045fb87b6 0x1af42518485021e 0x4f6472813d13b2 0xefc25184850245)) (q (w 0x31d448041238bd2 0x48c09e448d91f6 0x2162091c4c311ca 0x28740c680d3057a) (w 0x130c15b84c3018e 0x18dc551413d8246 0x4f215bc58f0bae 0x318c09346378ed2)))) (q (q (q (w 0x1c2c482869b0a82 0x11c406c816d0c6e 0x17a40c681231582 0xa4c3b34127827a) (w 0x43a31bc2b503d2 0x121425185e9024e 0x49e0918ca1027a 0x4f402085cb1449)) (q (w 0x192609180d911fa 0xa1c662882f19d1 0x241444b85fd0636 0x150c0c6816d0c92) (w 0x172c6508127192a 0x36447e813d0082 0x1042e5810f0246 0x121425180d911fa))) (q (q (w 0x102093c13d0246 0x4f406c88fd133a 0x130c09181270e3e 0x31c50e8b08824f) (w 0x109403a8848850f 0x5b40f4816f18b6 0xc5411e87df105e 0x12a415a89a91522)) (q (w 0x29a468381bb0a82 0x11c450a828d143a 0x1a6c09180c71982 0xa1c09e8127031a) (w 0x128c0878ce1112e 0x49c5128123090a 0x342c09e85e9027a 0x1dda087c4c3027a))))) (q (q (q (q (w 0x1ee2091c25904a6 0x64440412781ea 0x1a3414985aa827b 0x5be0e18a21056a) (w 0x420c6c24919f1 0x34642be4259857a 0x109627e8924850f 0x29122d5c3310655)) (q (w 0x17f612c85d71622 0x2e02324c52f11b9 0x206c4df46bd8e42 0x72410547678d72) (w 0x20c07281349037 0x5144f380b090b3 0x19341b44145822e 0x15c4fc464d86ca))) (q (q (w 0x82a379c5df0de6 0x187432e489b847a 0x1f7c2e389a9138a 0x1504542857d072e) (w 0xce40f287b48b8f 0x21f441e80f501e2 0xad42e3815902d6 0x277c379844b0d1a)) (q (w 0x174524891913ae 0x22842ef88970d4e 0x43c36384a3121a 0x171a0f2c4c70386) (w 0x289419989050896 0xae424685df0d4e 0x169426381e502da 0x24420f2c1c3021e)))) (q (q (q (w 0x17f40f288f90572 0x79438f805c83cb 0x1c8402e41e58bfa 0x27e20f2c5fd03ca) (w 0x2f6a246c37906ea 0x5d40a2418d831a 0x203c56c41458106 0x171e06f880682eb)) (q (w 0x29222fec0df0f65 0x641b9465d8bba 0xe4c1c683ff002a 0x1c7e34d8a2e871b) (w 0x15c61f683f10ae1 0x1ece28e852b1709 0xde01b80310161 0x27a223bc4770951))) (q (q (w 0x1a3c15a480f8bce 0x27240a188f08d1f 0x137c4f648dd866e 0x1684332849e91cb) (w 0x23c605e80ea8ccb 0x26dc4a785cf1291 0x242c2e68912933b 0x58c43449b79232)) (q (w 0x1436286857e937f 0x1b524ebc24f016d 0x4da36acb550cf2 0x227209bc27f0cf2) (w 0x1124286427784ee 0x14365ee899084ff 0x27660d783270db5 0x1f662fa85f70fb1)))))))) (q (q (q (q (q (q (w 0xf2c1e280210705 0x262e4c5887c8043 0x32e06a80cb0e6d 0x49a06ac9c50da9) (w 0x271438f412781e2 0x1b5618a87df1352 0x199238fc62b0de1 0x11f4583466593c6)) (q (w 0x278e1d284a68e6f 0xf661ce847907b1 0x13922c4c17d0b11 0xf624fbc61f073a) (w 0x1f621ecc9a91452 0xd9a50cc9890896 0xae448a4a1d8e2e 0x26445c08717145f))) (q (q (w 0x1b6425886fa946f 0x25d42c783c71702 0x28dc47e828d10ea 0x12c64bf899112d2) (w 0x262237dc0951229 0xae437d4a3798f6 0x25a237dc9911016 0x2dec4354a45981a)) (q (w 0x13f4283850f12b6 0x2e2440487e7124a 0x2624522894b0896 0x1a944c685cb0e26) (w 0x22340ac8c6f0d4e 0x272a404c96901ee 0x1a4c28385cd0896 0x1c2c389898d1312)))) (q (q (q (w 0x294e2fb85f90bea 0x13f42838a2b1319 0x249451b4a2b9182 0x1a4c5ca88210fce) (w 0x165c4ff4a2b9456 0x165e351873315ae 0x294c2cb8a2b1319 0x136c26a894b12b6)) (q (w 0x3dc44681591012 0x21d44ba86fb11fa 0x12c44c889691182 0x1bee26d880e8963) (w 0x96c4a585f311c5 0x172c4c48b0b1432 0x202660f82088e67 0x175c2e0480f89b2))) (q (q (w 0x28ae40789689433 0x28de07980f90f25 0x28da529c0f71119 0x27ac40b4a799676) (w 0xbf44468b930a92 0x256a4f5c2d701ee 0x21ac4928a610a12 0x225c18489890e66)) (q (w 0x26bc40287e71726 0xb5c414882d105e 0x1524529473382da 0x252c47187330a1a) (w 0x27ac48a8a45057a 0x14364b486ed14f2 0x17140d3818b1765 0x177c0e18a37096a))))) (q (q (q (q (w 0x22d44c6418b96de 0xb5c17d82fd10d6 0x1ccc4968a368e67 0x245407b888d02b2) (w 0x13440c588e3057a 0x1a644bf85bd1296 0x14364b4828d0a1a 0x143c60889c70da5)) (q (w 0x2234435898d0a92 0x17d407b82fb05fa 0x16f616b85f70bf2 0x2634530869312b5) (w 0x294a2fbc8970bde 0x17dc4c4844b0cc6 0x238c268818b12fe 0x245452282bd1296))) (q (q (w 0x14343358a790b7a 0x62e4ba89690bf2 0x2322286c80b11f9 0x17bc4c4897f0896) (w 0x28ba2dec5f90bbe 0x324c4c686a30e42 0x15242de8a6112b6 0x143407b888d02b2)) (q (w 0x252c26888fd0bea 0x28ac4ba818b181a 0x29c20c5c9690962 0x58c28784b185ce) (w 0x25ec39289948a1b 0x17de20586088b7b 0x327a2fcc7390ed1 0x170c2e2862f096a)))) (q (q (q (w 0x19ae12088268c13 0x1cce0cc819b0d21 0x209e0b481571069 0x22d647a810f11ed) (w 0x1c8e10487230ed1 0x1a2449e8acd0569 0x206a471c6e706c6 0x206e2c785c9032e)) (q (w 0x22cc4e3c10f115d 0x2f9c0878c8a93d7 0x1b4c33686d69457 0x1b5e28f87368da7) (w 0x286239bc5cd1385 0x13c429a49c38b1e 0x293250cc4a1093a 0x114a517c1b31766))) (q (q (w 0x12ea128c25104a6 0x1bc2129c37506ee 0x2f9400d4825904a 0x13f4283850f0f5e) (w 0x1ddc3fd860a946f 0x1dde39387a28c17 0x27d23d1c541026d 0x269c21e84450a32)) (q (w 0xc6c0e887890d6a 0x129c548882f02ba 0x1ac41e141d18a86 0x143c16e86d10a33) (w 0x146635985188d6b 0x129a3fdc4c50f45 0x269e4d484e515ca 0x29160bf8acf06c9)))))) (q (q (q (q (q (w 0x299a529c0bd01f5 0x66c2e24a798062 0x22cc1d68a8b832e 0x2a4e2b18b84951b) (w 0x2ffc4f54a958ad2 0x65c2e449eb8d96 0x1c2c2ea45c98336 0x112c2628a84952f)) (q (w 0x18341a24aa3873a 0x2a9623d8732868b 0x66c0cb801316e9 0x2a9635c8aa49557) (w 0x16722aac7b10aa9 0x291a3d8c19b032a 0x17960cd81950bca 0xb7e16b82df04ed))) (q (q (w 0x291e0cd819515e5 0x17a456cc2bd0f29 0x2b96009800d002e 0x2bbe2ce8a470c35) (w 0x233c43b870b0f79 0x2bce29b85410a86 0x28964678ae51449 0x28942a480f710ed)) (q (w 0x5c0068af30fae 0x177c56c4a258026 0x3400b85c315cb 0x2bce0cd81970026) (w 0x4c006801715c9 0x27a4257873295cb 0x2aac54588cf0d72 0x2bcc30e8ae50dea)))) (q (q (q (w 0x180c4f844af877e 0x187431f865107da 0x8040cd81950c86 0x5c3ee85cd077e) (w 0x23124f4c013001a 0x1f5c55289e9096e 0x1ae4399846f1336 0x12bc3ee8c5b119e)) (q (w 0x1f944d489c5100a 0x5c512857d0fbe 0x5b42258013001a 0xaf41578010895f) (w 0x1fac3ce82df06a2 0x232c0b68197032a 0x301415442af895e 0x22740ca80130332))) (q (q (w 0x141c3d7850f0572 0x232c0b682af124a 0x4c00b800d095e 0xabc18a898e855f) (w 0xe5c5708794855f 0x22ec2e185c90bbe 0x295437a8c5b0c3a 0x15f43ef87e3138a)) (q (w 0x112c0cd819702b2 0x25ac4678549062a 0x263c197888103f6 0x4c00682af1142) (w 0x7ec57742af802e 0x269216fc19b032a 0xaba257c37d0c0a 0x106c2d042af89a2))))) (q (q (q (q (w 0x13cc36283a707fe 0x1f5c23d87330932 0x5c26684c70f5e 0x66c0ca8013001a) (w 0xabc45584bd040e 0x13341c387ae8337 0x4c00680170336 0x1ed20cdc2af1156)) (q (w 0x1f5c6188bd115b2 0x4c0068017098e 0x66c25e82af1156 0xe9e2f382de8337) (w 0x79c22d80750509 0x43c52487ae87ff 0x22ac0098017001a 0x190c1d3441b855e))) (q (q (w 0xffa22dc2af1156 0x8040cb819503f6 0x22cc26f89c68403 0x17cc1ffcc190d52) (w 0x179c1ff44b78e42 0x2a321d3c3a70e42 0xabc45585dd0836 0xaf4019889887ff)) (q (w 0x5d4450441b9182 0x137c45988af0836 0x12dc22d441b89b6 0x263a22dc2af1156) (w 0x202c13b86a506aa 0x22ac0cd841b08b6 0x17cc100419b855e 0x66c3da82bd1132)))) (q (q (q (w 0x22ac009800d002e 0x8020cdc643055e 0x22ac1a4819b0b96 0xb7a100c643055e) (w 0x1e542e788bb07fe 0x4c00680170402 0x66e0cd85cb0c86 0x22ac0cd83a71141)) (q (w 0x33ba0cdc643055e 0x149425042018e52 0x66c4f588b6855f 0xe9c1fe82de874f) (w 0x66e321819b116e 0x9dc15480e70621 0x81c0ca819903f6 0xcc438341fb913a))) (q (w 0x9de26c84ba840f 0xb7e0cd837506ee 0xb7c2ae81571101 0xb7c0b68c5485bf) (w 0x66c1f783f507f6 0xe9e28186d085bf 0xddc1ba855b04ed 0x2778336))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,465525886210949823445525536671426889138180),(3,1823994134176776196),(7,119860593524869),(8,1376296),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,812120101089475198925517660165),(16,6653432566578523140756518742859846),(20,1139543211104600252),(21,7674638256168252850309),(25,6235476935654840655957),(26,7674638247921714299015),(27,7674732831760427630725),(32,6235476935654773530676),(33,1085478022457639057),(34,342312608973602825),(38,14497161385),(39,963883583378350217),(41,37783285731457754704044064),(44,1040433780048076967),(46,17181761705),(48,1071984270166614182),(50,1843241),(61,106115020243117),(64,314471832295657679477908611092),(69,16980123817),(70,4462669916623847844076646281920645),(71,108313439240333),(72,9445881505702007373986),(74,17114341545),(82,7748326165396977148652160050511924),(84,58035486812987758201766036),(85,126455515512999),(93,10404224882845128286229),(98,117661972979867),(100,106115020169378),(101,1842008535035191302),(106,124826276857168573565173847),(119,869293695471435828),(127,127008157393065),(133,102762974757773327792111636),(135,16979255381),(140,8043649714781443809426),(145,15089945617330784911409),(147,139648648118398),(152,77380144848956864352297136),(155,38387564200847579227545673),(158,65894058146376852752597022),(159,8892375605650314879142),(160,77075699505508196780597405),(162,68007944125088694094856325),(163,127004935749768),(164,117110136447109),(165,7674705809612907577480),(175,309520072839514945129158246432),(178,106389051208817216625811473),(183,9408884439710558396578),(186,14362878115),(188,33853944816841031409844268),(192,137454457340082),(197,876630),(198,1144046262251151529),(199,623994323909180582197724250245),(200,106389641527145573804253216),(201,1148557006153965730),(205,1335409),(207,1315075283132653572),(214,8892375574860163776647),(216,1062977068563013765),(218,810742502202318980),(220,1324083581899038726),(222,9445872497402972487837),(223,8560329677933764706449),(226,8560329678483520290951),(230,1035923583082487942),(232,11601985134576597469001371658811780238950424371228),(233,1139538261221646472),(234,77380661380303427791585442),(235,4686035992510107975709),(236,77379554359460933129224351),(237,7121298999746992775313),(239,106114818891945),(242,139103724535895),(246,120960709206217),(247,8301958157414907936913),(248,1432213955031851038),(250,15053034108739421585474),(251,1769972931565568044),(253,1135024216971960372),(255,2576168111189302633407583976308806),(256,123708548587689),(258,106390158108042179981795401),(259,1153061708313116865),(260,1843368),(261,102266259734690),(266,17114734824),(270,17114734761),(272,66497893727275173822021780),(281,13577312602188096593959),(283,70126036420842894237401220),(284,130870278536229392593764366),(291,12618036868861905264725),(296,17614096561584327188257083269163917359),(297,67103352950414751847989380),(299,1248986025796747394734326425294449235749904430),(300,1376321),(302,11990861078954968186946),(307,8560307180278673342613),(309,77380587593315588282744994),(314,869296994543485073),(315,77077323003619972412899441),(319,106389641527145573267013661),(323,2292184663456931943283924251574304),(343,8302007727799953236116),(344,1157551556527964224),(347,17114652879),(354,126941712344346214680379418),(356,130857454854319),(357,886434585716887172540965371971),(362,619027450555899340452879679642),(366,14020088509750529450013),(367,64985149857110766748442657),(373,269902967459890680502558244892),(374,869298644079460514),(376,9445872482558760181905),(379,1139514621251829917),(384,1585320401457192977),(389,4353868501142683140127),(390,7084410015749225414812),(393,309519165997544756919897989124),(401,106115690905630),(402,1135030812497903728),(403,106115691282594),(404,869299742987010207),(405,1153061709319626942),(409,977380080823631924),(412,105014904504479),(414,1148522919883980959),(416,77682782109703898513449129),(418,139104396042404),(422,38388006895679902000398401),(425,1148555359906439358),(427,5213094309532540199461927445995656),(437,262470492295739760873408970758),(439,32039670540121858879045636),(440,60450976962689569609351235),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(448,35062427847049946270531604),(449,1459212463857246212),(452,76473118397796776538341508),(454,119861063303365),(458,954875284611965060),(463,8265145769249180598430),(467,114852565098911131306205244),(468,4868332964281059952614886513688712),(471,12987070831177568526368),(475,963883583378350214),(476,1035941177416278150),(477,292188911330234884052920860692),(478,1035945575865442438),(481,309519165997544756919495245870),(483,1892568),(487,66499000473372251483439244),(488,1080995317645164735),(489,1062960026334036105),(490,8523413694880100516009),(491,108203399286036679835312166),(492,562166078375953813200379337884863182192644),(494,990910679573217413),(496,38388006855146405641027613),(499,116558702747783),(501,15053020595190753755202),(503,923326993851793540),(505,1153061709118447775),(506,932334193106534532),(508,1022569908321500267456127115302),(509,986377388634980484),(510,1908961),(513,12986944728738331992096),(524,1540284404713701407),(525,977391630997586008),(526,14020097521897922011165),(530,12987503185538090344480),(531,128452427041132916653998094),(532,574473699433001609407595872390),(533,1153061706366836926),(536,29319661241973535297241117),(538,138551351017525),(553,2271892346101135253292025345753104),(554,8560158547195238596744),(560,72845344589573134576918664),(564,8486502191235465855176),(571,12618104422856517156951),(572,1540287703248609299),(577,981902380739747986),(580,12544200349672429617172),(582,70126220694607953212260484),(583,2352999702199755993894608833871892),(584,12986944727638820388893),(586,7416406362082459566212),(594,2292184664666116030829683314130976),(595,1540282755513507910),(598,981897982156210240),(599,63145226128568818370367410607894405193),(600,20771662175342365051649850820803166237),(604,35062649212482430412857364),(617,61147003104704681136571173945312116802),(626,124825649627337670391423046),(627,99517748977797),(628,16175079593),(630,126035128804232467466305562),(635,1004404982089474194),(636,14093884498193834369086),(637,9408852908469007302810),(646,309521886338924840862033027101),(651,2576175540341064600133235500367910),(652,37783470270965980770877486),(657,9335065929974743187652),(675,1148555358832697534),(682,2150173131189928875084353894891550),(696,1008928926440464542),(699,1044959371854258309),(704,1531277205324726301),(705,15503056993),(708,68010268698602296885616785),(712,2576168112700238546999185020272672),(715,1153061709319413922),(725,1153061709319626945),(729,15238014972478085587026),(731,108203546823956623799140390),(733,15571099841),(734,1157563651021733984),(735,1157564750667579456),(739,64381941429492603098791988),(746,77380661434356521609183406),(749,1013431426018943123),(752,279808000370424893023302664236),(754,132505446981795),(760,1148555358832697503),(763,1639371844329447468),(764,1135031363059392648),(765,8707908157214960156809),(766,66498779238544706425299091),(767,38387564200849228427763744),(768,1153044664272191657),(772,72846340961487382308782246),(773,37480722275684918933962796),(781,1135039063399170220),(788,14093884496543895789647),(792,127007083274373),(793,9445881516149314142367),(794,1974465),(795,70124708061596109126115464),(799,1080995317645164718),(800,1144046262788145326),(804,9445872506201683009693),(806,77380587498735597725696160),(814,15503892681),(817,314473646385412920766404100127),(818,4787208281858330549579497157853352),(820,15348127970173423124560),(821,1153027619224346784),(833,129755862343813),(839,14161526950),(848,140753059455189),(853,139104396050648),(858,517249969260299925194123394567616422330397),(861,869292596161462434),(862,16980435137),(865,1017933926738911410),(866,1144052860663316666),(868,3791296843711222844304677996411036128646430726),(869,16980386005),(873,1711436585126035516),(874,13024261573393068523607),(875,1148538315798208669),(876,15973802081),(877,12752167047),(884,9408979014755796033704),(885,9445872504003532390573),(887,981897982156275784),(889,1040455773099458729),(890,1720444884026638398),(891,117110941851805),(892,1148557007496159389),(893,140204712845513),(894,5213210682848442147901098020618372),(902,8117378109642684366900),(903,140204712927391),(911,115457101795695841048510511),(913,16980385985),(918,14020088513050473570349),(919,1751936540138848260),(920,314466089824209518745889587232),(922,1751958533056086060),(923,812122821726039217393512292420),(924,9482761485249768923272),(925,14352044320389790793794),(926,279805582297442758076450619465),(927,1153060609606656157),(928,38387674854290423519100957),(929,3547445),(930,1589822351414583366),(931,14315015698960621871108),(932,3350797),(933,3350799),(936,257518127491198472072242298888),(937,3547417),(938,3318043),(939,3350811),(940,2072817),(941,3547421),(942,2576175539736601658792478325252116),(943,3252517),(945,3350821),(946,3252519),(947,1153061709319733421),(948,2097321),(949,314470925933316346884198572070),(950,1085495066498506915),(951,127007955943593),(952,122408425186410819356295234),(953,32038674249289998237229062),(954,1819512527466643500),(955,1085473625216401568),(956,3252537),(959,2535595865248236584062326535585824),(960,93394131665628081068408852),(961,1787965337157812228),(962,12617949357),(963,3350847),(964,38386973837479377283588127),(965,1139538264241643693),(967,1044962121707348137),(968,14093884498193632993367),(969,80273342496875),(970,756685010740740136),(971,14430150825),(973,18777313066952817363997813958974504992),(974,3547457),(975,900800198816596040),(977,38387564200849228494987337),(980,2576145825245727450618361171550216),(981,3481929),(982,314470019017617729175188652064),(983,954843394345042004),(984,15839592611),(985,9335047913926496256052),(986,864771401797632064),(987,1134987379439861884),(988,1143994578694602878),(989,1080944183911415920),(990,1153061709319749791),(992,2097393),(993,62870636653085369849487502),(994,99135754527527676485861417),(995,14093884498194169970750),(997,314470321470415540720478142508),(999,8855473062466562695209),(1001,14020088509751603191861),(1003,963850593599782998),(1004,1657456611449176144),(1005,9298023808193998979227),(1006,1035908187637710950),(1011,3514721),(1012,106389051208817217095868447),(1014,12148121757),(1016,3449191),(1017,3481959),(1019,14093884498193834369118),(1021,4685981958111478079561),(1022,1008886589873487968),(1025,13577312605488242360365),(1026,3481969),(1027,810728206269186100),(1028,1843416),(1029,1376309),(1030,657604719426961424),(1031,1843415),(1032,9408970012502665863330),(1033,124523196739434889154707464),(1034,2576158208878172437911143644332064),(1036,8855391997672062066729),(1037,1071983718196265132),(1042,11400659861783307993150),(1043,86871082803233),(1051,109412279795844),(1052,77077913344508114605703313),(1055,8486403092793753395252),(1061,122105677222655503525879852),(1066,138549136490620),(1067,2576145825548512375407572159111176),(1068,66498779238544706290983045),(1071,8855473082259450224692),(1078,1049461873044013268),(1082,17114603735),(1084,103366241099924),(1088,711649014467035166),(1095,14905541226988472623148),(1099,16980517033),(1101,860289795288826018),(1103,17181843625),(1105,96768366002340),(1106,9482770506746164936896),(1107,99517144924293),(1108,108202919607636519910301769),(1110,1148557008368713906),(1112,1153044664473534676),(1114,1139528367697461300),(1116,1144031963700273247),(1118,115457101755155197461012511),(1119,1080973868241920017),(1121,12987016787981905887249),(1122,140204713033950),(1124,2576168111189302646921681460396064),(1126,114852565098911131373150253),(1129,1008892084880941089),(1130,2576168112700828883343039884091474),(1131,140752522494164),(1132,1153060609606951132),(1133,9445881516150522241214),(1134,1148557006153728159),(1135,9445881514501254660255),(1137,77380587498735597860126882),(1138,140751784190121),(1144,98966516703364),(1151,869283249305419806),(1156,9445602263832338890897),(1163,1044962122311188615),(1168,17181638825),(1170,12987016787981905764384),(1172,12987016787981905764417),(1174,103366241173637),(1176,2352999702804366491169161411297300),(1177,812122821762973238486863740936),(1178,140203907547337),(1180,2109610786955935926285395390889992),(1182,77380587498732848208527522),(1184,17181630677),(1190,14093884494344268242975),(1198,14093884494344268259387),(1205,140200551743552),(1211,119688268305299409180672066),(1216,8302030215556687446044),(1221,9408979010353990467614),(1223,1556643),(1225,1153061709118423233),(1230,1080990367828746281),(1231,846776247090651269),(1232,14093884498194169839678),(1233,12618104422856315822165),(1235,8377269068686498840691419797708870),(1236,3383639),(1237,2810185),(1238,255044061096568090692025655304),(1239,3416445),(1240,3121505),(1241,2535603292888878138225496202870864),(1242,2535603292888878138225496202870816),(1243,8855473093258928529472),(1244,544759509646406076895413289100),(1245,12618036865563303231561),(1246,9445602257235269124253),(1247,1035913683048079393),(1248,841834288957420180642357387284),(1249,15973802182),(1250,3383679),(1252,140204712902846),(1253,2535603292889062664220725840937040),(1254,140204713017564),(1255,8707854093673433104436),(1256,1067452076055724084),(1257,141304223498304),(1258,141295566454848),(1259,7674566190327676338225),(1260,869294244959109255),(1261,114852565098911130903347229),(1262,141304357945408),(1263,141295700901952),(1264,77379738826909367880007848),(1265,12618036868861905264647),(1266,3137889),(1267,1013429776952729733),(1270,140751985516713),(1271,3416405),(1273,128105990062120),(1274,2393564522011669832017055712854048),(1275,1022576860013929463193333850185),(1276,1044962122311188649),(1277,3449173),(1278,1022438075987951764),(1279,140204713017532),(1280,140753663336649),(1281,869296994543542434),(1282,8596943904965699231829),(1283,14130714927699797540944),(1284,262470492037476332793191841836),(1285,103366241001619),(1286,117110606307475),(1287,12986944728738600517663),(1288,77076068471913219095765140),(1289,123314603042287727034376258),(1290,12617949332),(1291,105015844151461),(1292,623989487615682896509439017108),(1293,1071984270166769833),(1294,1148524020603682976),(1295,108207678930658481849253958),(1296,140200551743650),(1297,3514709),(1299,127554691555464),(1300,3383655),(1301,9335034403677772824780),(1302,17114661057),(1303,1044952223686230149),(1304,703187724824897537175839735820),(1305,17614238560735380151456110419145769004),(1306,972894630990479507),(1307,4361203391989789400602839052197981),(1308,7822320306140880773172),(1309,15200680120022714744861),(1310,1044959372391325892),(1311,9482765988852080984242),(1312,990910679573217485),(1313,1157541660923166784),(1314,77379554359468629844836509),(1315,15570935971),(1316,15571001545),(1317,16040476847),(1318,1044959372659425413),(1319,3449175),(1320,3137879),(1321,117658348593286),(1322,3449161),(1323,2109610787560398836092709978243080),(1324,2109610786955935926285395525107720),(1325,2109610787560398836092710112460808),(1326,1153061709319880926),(1327,64079746868077093224218708),(1328,15571017941),(1329,99517748904069),(1330,9298240004618700030148),(1331,76171182140357687318487176),(1332,1139514621721690274),(1333,6493907013966452818001),(1334,14020592917858611003452),(1335,15385147574505182036028),(1336,2535603292888472296343975930331168),(1337,2535603292888472287334577115463712),(1338,77380661294708645384437919),(1339,12148048020),(1340,623994324093810174514926264453),(1341,1139516821281816738),(1342,2793801),(1343,8560081976655388745861),(1344,1139538264241840292),(1345,17114661089),(1346,29319919509905216216023072),(1347,139102651064513),(1348,106389051208818866430148639),(1349,127558852591779),(1351,14130642861308592717904),(1352,3514711),(1353,77077249216676667621539892),(1354,9408843898519966613556),(1355,9408979020254427988142),(1356,102762273731957281459183645),(1357,15101141161),(1358,14020097521899197399100),(1359,106389641527148872540430368),(1360,2535588435190149223542019976560672),(1361,34155954870293305093595168),(1363,309521886043754414385807376404),(1364,10939957300),(1365,1044962121505898659),(1366,841837009926003066741935742996),(1367,12654903335411828588576),(1368,140753059373269),(1369,120960574963913),(1370,1148555905367113890),(1371,999917878962176135),(1372,114852565098911132782436397),(1373,3514697),(1374,9445602257235269116061),(1375,106389641527148872540094481),(1376,98966516178965),(1377,122060220833927),(1378,3121493),(1379,4706078626515515369947978233716756),(1380,7708157486397560741648699153154068),(1381,851279847053607069),(1382,1153027620096827559),(1383,869298643609600157),(1384,1035932379846656168),(1385,114852565098911131373248581),(1386,277331515939624790701357154348),(1387,12617949348),(1389,314474553079800153585719427120),(1390,77380661330747888367894688),(1391,812122821504678280811744927752),(1392,12101573072442572193833),(1393,66497856896837421320347788),(1395,105565196288041),(1396,132506722246871),(1397,137454121820307),(1398,109964048269365),(1400,14020088509751603462227),(1403,14610298737421724516418),(1404,7859128224801036189853),(1406,14020088509750529646652),(1407,1139543212446990500),(1409,141304357945456),(1410,141295700902000),(1412,1080949679992774677),(1414,99517749108884),(1415,1908776),(1416,16980443329),(1418,900799097895395409),(1421,105563586043937),(1423,138549740404801),(1425,128106527326280),(1426,869291495844470845),(1427,2535603292888287801877792377241620),(1428,16175079625),(1429,17181614281),(1430,1769673),(1431,1843401),(1432,70126036420845093461983364),(1433,9445602259984048185489),(1434,12618144960200697258015),(1435,2576175540341064627155384631164976),(1436,102763306749625409193877524),(1437,12617949317),(1438,15101264065),(1439,108203214782563847118676038),(1440,77380661420845722727334094),(1441,8597155632980245651604),(1442,1013430327178879174),(1443,77380587633858430155210914),(1444,14295834793),(1446,9408965508355497230498),(1447,12987016787982040104977),(1449,314474552157359355011298205716),(1450,14093884496544566927454),(1452,9372081014208897974367),(1453,262463237744553761983627837444),(1454,314473646569812802011128143903),(1456,17181712597),(1458,2097353),(1459,1144019871287582878),(1462,14362591365),(1463,15503917225),(1464,633897844481704544924962390160),(1465,15101255873),(1467,106390158035981287140532256),(1468,725166955476254736),(1470,106115020071060),(1471,1130524467044843668),(1472,2097383),(1473,8265010639265696841756),(1474,981897982156111924),(1475,140204712665248),(1477,1950107019310694408),(1478,118210385412126),(1479,869283249304879120),(1480,106390084249003342833516576),(1482,1711436585663029340),(1484,14020088509750529458235),(1485,14093884496544902029359),(1486,75564874335441879278280861),(1488,140200686010534),(1489,103366240837765),(1492,8855473099851636269140),(1493,1035945576267300947),(1494,8855401035659521876039),(1495,17114529985),(1496,124807187701924),(1497,124806717800596),(1498,1067447680156934276),(1500,77380661164108104280064160),(1501,140204713033921),(1502,1745097),(1503,14020088509750529499195),(1504,125732639166975970152038438),(1505,869298644079050780),(1506,14093884496542821785631),(1507,9298023808193663434908),(1508,1153061709118161007),(1509,117110136520837),(1510,1153061709319389359),(1511,1017928977191755954),(1512,14430052521),(1514,38388006855147505152696351),(1515,139101174407316),(1516,139101174407332),(1517,15973802153),(1519,99135754527527676485877801),(1520,108312969494662),(1521,76170185763930494244798588),(1523,981902380337037398),(1524,1148548762098712766),(1525,125732639139953822296227878),(1526,2292169806060655839924442538180616),(1527,8560262144832692625606),(1528,9372080983420290474079),(1529,2576175539736011349473519827648544),(1530,2576175539736011340464119670374431),(1532,1787954343518199814),(1533,120960709206164),(1534,812165441415759651551266258985),(1535,16980386007),(1538,959366236432547868),(1539,72845455265533976401526924),(1540,2576168112700718175857000131002400),(1541,2352999702804366491168061698342932),(1542,1761481),(1543,2576168111189302646921681728897056),(1544,14093884498194169970782),(1545,9371815288088531288092),(1546,53198639737299335484866695),(1547,999919528296767623),(1549,12544348968460132958237),(1551,1769641),(1552,106389051190798420002734111),(1554,1148538315999994054),(1556,60450460408816211336028227),(1557,1144052860663316671),(1559,106389641527148872808988745),(1560,16980312257),(1561,111225344864159682557190192),(1562,9408852893622244491421),(1563,2576175539736601708340871393149008),(1565,16174981321),(1566,15680241429891399876688),(1567,15503532103),(1568,1153027620096704671),(1571,15237474527328661594185),(1572,292183169190877665041144496160),(1573,240188780625143527393370308625),(1575,1974488),(1576,15089778950056423038980),(1578,1008926177124515936),(1579,108203214796074095909396553),(1580,111225344864159681416372293),(1581,14093884491596093440062),(1583,2292184663456931934276724996833312),(1584,16175005889),(1587,20771581045703950444968155034079952928),(1592,2535603287145963963700646479626272),(1593,9371954918370355814558),(1597,2089201),(1598,15839584452),(1599,15503753325),(1600,52896666541324006669254792),(1601,14093884498192559169598),(1604,8523301078498788278405),(1607,17114603689),(1609,314474552895283167754157989920),(1612,15503769769),(1613,2576175540340953888138649525747744),(1614,2576175540340953888138649257287712),(1615,117661570236615),(1616,1008905279020638229),(1619,131957436235919),(1620,1153059506269577376),(1622,17114603721),(1623,2535603292888472296341775363342365),(1626,15101075625),(1628,116558701961237),(1629,1540295950055694421),(1630,864795044384989340),(1633,12618144951954360123423),(1634,1080962874132307989),(1635,12617949353),(1636,127006747828393),(1637,53199193144132843315757192),(1640,1013398437381013534),(1641,860287045503017117),(1643,981897982155915292),(1647,9371648620262064889941),(1654,123155973701728),(1655,140752589496489),(1656,1842018981268070406),(1657,32039854985043498058162180),(1660,1144046262251012265),(1661,12148088893),(1663,9445602253386978427037),(1666,123707138310196),(1668,69823804974946434319433862),(1674,1144000075715485717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2c15c8597100d 0xa3437e43ff8336 0x33ec368445b8d4a 0x1a4c3ca87e1135e) (w 0x1e7c3d782bd124a 0x1a4426d84d50d5a 0xddc1bc828d08b6 0x201c1b98a3705be)) (q (w 0x31541ff87b70572 0xfec1fa837504ee 0x22b213bc19b07de 0x18744e143ff851a) (w 0x271445e86f50fba 0x1e7c225857d0fbe 0x15cc12984bd09b6 0xdd41fd85750a92))) (q (q (w 0xc6c16f819b07ea 0x9de13b87b91102 0x1e5216fc5df0919 0x136422dc065183e) (w 0xfd41fd827718aa 0x9de07b819b07de 0x1a246c511095d 0x1902066c0cd01ae)) (q (w 0x12be2e285c1048a 0xa9a25bc4d50939 0x12ba279c28d05da 0xde4321855d8bae) (w 0x1bb40cd83f506ea 0x9dc5b984ac8b93 0x66c1f783fb07ea 0x112c26d86ee8c83)))) (q (q (q (w 0x94c35684bd0cc6 0xa3444085730d22 0x1bb41bb837901ee 0x190462a85c90fba) (w 0x66c1fd83ef07ea 0x17a43908a6484a7 0x17263ca85738ed2 0x172412982bb100d)) (q (w 0x12b41b983790c86 0xfec1f783f504ee 0x33243ca42538336 0x12cc52587068b93) (w 0x201c198828d15a2 0x15cc5c086a51016 0xdcc1bc86430e2e 0xfec1fa8277095a))) (q (q (w 0x94c3dc819b07de 0x15ce38b894084a7 0x1c1c1b3881106c9 0x1bf62f38a648c83) (w 0xfbc1bc86430d8e 0xe22399c19b06e6 0xde439987b70bce 0x66c0e7829706e6)) (q (w 0xfbc1fa83fb0dde 0x137c24c43898336 0x1bbc1bb83730e67 0x66c1f783f507f6) (w 0xf9403a846c9023 0xdcc32185eb07be 0xfd41fd86ef06ea 0xe243ca819b07de))))) (q (q (q (q (w 0xe2429280ea8713 0xa5c1bb8373093a 0x1bbc26f819b1022 0x66c1f783f507f6) (w 0xde432186fc81d7 0x28ac1c4c6ef06e6 0xfbc1fd825301d6 0x127a075c19b07ea)) (q (w 0xf7e27e850f180a 0xfbc1fa83fb0711 0x1a921c4c6c70336 0x137c399828d147e) (w 0xde41c487b71456 0x1bbc129837706e6 0x66c1f783f507f6 0x1f72075c0eb100e))) (q (q (w 0xdcc2e685d30b92 0xb7a1c4c0eb0336 0x17a453242df8336 0x17e2236c3790c86) (w 0x17262258a5900b6 0x58c25686f719ad 0xf7c2e4816d0bd7 0x1e8c3dc88ad0f6e)) (q (w 0xb7c3ee839d06f2 0x1e4c02087af0992 0xdcc1bb8389052e 0xfd41298be701d6) (w 0xa340cd83fb07de 0x315426e8c1e85bf 0x1e4c02087af05be 0xfbc1fa825317ce)))) (q (q (q (w 0xe2414b819b07f6 0xb7c032879485bf 0x80c525881a8b93 0x335c6028af9161a) (w 0xffc2ae45f9851a 0x15765c587ea87ff 0xf7c24f8925018e 0x58c1ff87b70a6a)) (q (w 0xde432185f9023a 0xb7c3ca806906ea 0x3ac1b983770992 0x172462a825317ce) (w 0x66c1fd83ef07ea 0x249449485ea87ff 0x1ba43f287b707be 0x1e8c1e587b90f56))) (q (q (w 0x112c1ff87dd073a 0x1a426485c918aa 0x94c5f3837706e6 0x66c1fd83ef07ea) (w 0xb7c3ca838901d6 0x2b844d589ba87bf 0x3ac1ce84c108e2 0xfbc1fa825317ce)) (q (w 0x2b421ffc19b07f6 0x3ea169c20305a6 0x17ae14680910ac2 0x17ac3f680ed1619) (w 0x315416986c50e2a 0xb7c3ca87dd07fe 0x94c1ef8a2b0f5e 0x1a441fa83ef07f6)))))) (q (q (q (q (q (w 0xde40cd8377051a 0x112c2c189ca85a7 0x315216fc6930a0e 0xb4c63f82df0b92) (w 0xde414686910d5a 0x1ebc1c4837706e6 0xf7c51587b701d6 0xfd41f783fb04a6)) (q (w 0xaec3ca42d38336 0x190c53285e905bf 0xb4c403837306f2 0xfd41298be7021e) (w 0xf7e0cd83fb07de 0xffe62a84dd0a45 0x12b413c83371439 0x5ac0b68881101a))) (q (q (w 0x11b2256c15102b2 0x11b60cd83ef06e6 0x2d0429b84ad1545 0x1e8c3dc86b90e16) (w 0x7943ee8643098a 0x94c5f382d308da 0x66c1fd83ef07ea 0xfec23683ff01d6)) (q (w 0xddc1f783f506e6 0xb7c1ef87af0336 0x22a2075c2d3100e 0x155c55b42d38c3e) (w 0xf7e22e83e285bf 0x2c9a1ffca3d14c9 0x1e0414e867b0d02 0x141c4cc445d8d26)))) (q (q (q (w 0x1a9a256c10f08db 0x1a741ec45238b32 0x7121ecc06300be 0x6a448241c580d6) (w 0x1b6c57587b88aaf 0x2be410580a9059a 0x163c36c8a4b09e6 0x233c14f821b0366)) (q (w 0x1944be40a98546 0x21ca054c8eb0152 0x1a9c0b08599055e 0xabe39484dd123a) (w 0x5b40b18c131239 0x137415786a489e7 0xabe15184f312fa 0xad2279c06511d5))) (q (q (w 0xfb42b7814f0486 0xd7417d81191432 0x225445282ed06aa 0x1a9c4b8869d0616) (w 0x11fc23e84fd0dc2 0x1274250846f08f6 0x13cc291897d119e 0x16fa08cc2a3053e)) (q (w 0x254c45c82bd1546 0x28bc093435592e2 0x137c26a869f06aa 0x13cc4be88eb0232) (w 0xa8c0548987055e 0xabe53181268233 0x1f443e087ab17f9 0xe7415788950832))))) (q (q (q (q (w 0x1a944b884df12a6 0x13cc4be81191282 0xa8c14f80a9130e 0x142c2bf40a991d6) (w 0x27643dc4119888a 0x283415e891d1676 0x155c05488eb119e 0x2ba054c963120a)) (q (w 0x5ec14fc0b9085e 0xabe1348ace8547 0x49a1aac5431545 0x12da1aec80b0356) (w 0xe425b441988f6 0x2a201cc47b007a 0x5641aa435d86ba 0x17bc4be8997085f))) (q (q (w 0x23944a986a316c2 0x250402e8971130e 0x30fc542447d912a 0x150c2638355130e) (w 0x25c2250c44b02b2 0x2d244a984a10f2e 0x1ca4393897d132e 0x247223ec89508fa)) (q (w 0xd7423e84a18572 0x2a64b180a91016 0x14b428f82a3001d 0x2f4060812c8547) (w 0x11f627a811a86bb 0x12de17486070da5 0x13ce09787db0269 0xe3227ac4010705)))) (q (q (q (w 0x1a452d45238aca 0x29822abc16309a2 0x9ac01445658bc6 0x4c630981308053) (w 0x9ae1f683f70a69 0x2fca2b7c5e717dd 0x13345c845838a82 0xfc4293808c8b7f)) (q (w 0x28e12580a2811b 0x2502125cb710e05 0x23b22e4c9030e16 0x1da43d985ab04b2) (w 0x2cac47945eb8e16 0x23e443d81591546 0x14dc5c285590ace 0x185451089c90656))) (q (q (w 0x17ac4e787670e1a 0x172447b81e511f6 0x240c38586ed113a 0x27241958a928ab3) (w 0x227430a86171442 0x12cc61845c98e16 0x1f042ea45eb997a 0x14c463e85eb0bab)) (q (w 0xcac2b18b85082a 0x17244ff870b1392 0x96c29b879a8657 0x24045a088f31472) (w 0x31f42d185e30bce 0x172647683ed082a 0x112c2e9825b18bd 0x23cc51c87c11202))))))) (q (q (q (q (q (q (w 0x96e476876911a2 0x14cc30e85631189 0x21ec0ae85c904b6 0x64c1a188d111da) (w 0x22741958769062a 0x22d437d870b0d72 0x27fc16b84fd0aea 0x156437689cf023a)) (q (w 0x18f4462425b9206 0xbdc2908b850ad2 0x27fc12d885b0e7e 0x1ae4376889d139e) (w 0x240c2ac88b50e16 0x1f942e68c3c84b7 0x2e1415b857f11f6 0x22740de84fd0a42))) (q (q (w 0xf4215bc44b0e16 0x14cc1fb84f10302 0x21ec0ae82b7168e 0x23b41058a75059e) (w 0x23140c9861d0492 0x185430b8a951392 0x2274301860d13a2 0x15d4479870b0d72)) (q (w 0x156445a86fb1472 0x92410541819206 0xade4e488c5058e 0x1c2c53d830d0ba9) (w 0x2a5420a8c7d0a62 0x27fc12d821b056e 0x240c2ac88b5113a 0xb3e0c086ed139e)))) (q (q (q (w 0xb3c65e81930655 0x86c15b8a950a62 0x6044e789ff04b6 0x156445a86ed113a) (w 0x2ffc47c41819206 0x240c2ac88b50302 0x121460688b48303 0x2cb20c9c90311e6)) (q (w 0x64e0c988f30666 0x23ea10dcc0d11ed 0x1d6448087a303ca 0x64c2628181120a) (w 0x17bc35541e59206 0xade07b887a84b7 0x24140b687ad0a92 0x112c0f288f70302))) (q (q (w 0x241442f819309a2 0x96c48085a50302 0x23dc26a8c3111da 0xada12dc90303ca) (w 0x23b412d82cf8636 0x241448184d51862 0x96e0f288f70302 0x24140f282cf11ed)) (q (w 0x3dc47b42cf8302 0x152443d81e505ef 0x112c30f82cf0f5a 0x24140c983bf1472) (w 0x240212dc25b0302 0x240c0b6825b112e 0x96c04588ec84b7 0x1e3c5b7425b9206))))) (q (q (q (q (w 0x23dc12d88fb0bbe 0x1d64481425b83ca 0x24042ae8924859f 0x13445608509059e) (w 0x96c468819300d2 0x23b2167c85b02c6 0x234426a82bd1862 0x240c0f288f704b6)) (q (w 0x962167c2cf11ea 0x1af4476430d84b6 0x317a195c903061a 0xd9412784fd02a2) (w 0x185c193836311c6 0x234447d85d109a2 0x604482885f04b6 0xa4480844b0656))) (q (q (w 0x240c16783030e42 0x310212dc193113a 0x1ab4331887b02e6 0x2404225825b0dca) (w 0x604482889d0052 0xc0c19588fb09a2 0x64c4818721059e 0x2ac42ca86488053)) (q (w 0x11ec29784990303 0x240c390802909aa 0xa616781e511ee 0xa6014830d11d9) (w 0x23e448186cb1169 0x23e44818bff0052 0xff42dd40298052 0x79610082088327)))) (q (q (q (w 0x227a12dc675090d 0x9e453f42cf8e4e 0x21ec2a082f6861b 0x105c53c42f78a92) (w 0xcae0d5859d0b3e 0xf460c982f711f1 0x20ec47d816b1191 0x6ac195830d0b1e)) (q (w 0xa435786c70bd2 0x23e416789010896 0x141c47a430d8326 0x23dc3f38a610af2) (w 0x1abc5aa87a3105e 0x2921fec44b0052 0x27bc4e2837b04b6 0x180c3f087df18fa))) (q (q (w 0x141c34989b30af2 0x96e22580290d5e 0x10563ef89c50149 0x1a6c01486af040a) (w 0x10563578414840b 0x342220bc0290d36 0x2b3c02c81bf0b26 0x17f424f82ff05de)) (q (w 0x714075847f01be 0x56441d887b04f2 0x105c2be830102a2 0x81427e850f10b6) (w 0x96c47a8a6111ee 0xefc44e83fd11f6 0xc342f4844b0052 0x23e4167890107a2)))))) (q (q (q (q (q (w 0x1e5c47b40598326 0xefc02c84c51472 0x166077819311f2 0x129a077c4b311ed) (w 0x1e9438389a90a6e 0x20fc0348adf0662 0x23441df857311ee 0x31ec4808baf097a)) (q (w 0x64c47c86d90e2e 0x1f7c62380ee837f 0x12f422585370af2 0x23ec63d8901175e) (w 0x6fc47a85070db2 0x81c014819311f2 0x16e405540ef8e2e 0x1a243518ba11496))) (q (q (w 0x23da055c7171326 0xd9c0a884b31546 0x240447d863f047e 0x2ebc5c084370a6e) (w 0x3bc05583310e2e 0x2ae0c988f918f6 0x3be07b866310f5 0x23ec22587a311ee)) (q (w 0x12f43e08b811202 0x1abc0c988f90d4a 0x6fe01480ab120a 0x11bc1bd86030cc9) (w 0x12a4499865106c2 0x293c52a8805049e 0x1874415882d166e 0xcbc36c80a50b1e)))) (q (q (q (w 0x15f40a8815910f6 0x174c3578069082e 0x23ec34d844b11a2 0x23d427e84c50f46) (w 0x1c9c48082050a0e 0x23e40558905037e 0x2d52052c0290326 0x15e447d87df138a)) (q (w 0xa4357850704b6 0x3bc47d41c58896 0x1344480844b0d5e 0x71447a84d5078e) (w 0x241405288f709a2 0x1c9c48080290156 0xbdc0c988f9037e 0x64c47c80ab120a))) (q (q (w 0x1054014405980b2 0x1a4c25f8080814b 0x1c9c50040ab8a82 0x15e421d856e81df) (w 0x13f455940a5814a 0x12a41cb846f014a 0x2d544158a4f094e 0x197447d80ef1202)) (q (w 0xa435788f50666 0x79447c84c70d36 0x3122052c05911e6 0x141c23880ab01fa) (w 0x131c34d8029014a 0x16447981e511f2 0x141c3498930814b 0x23cc052821a81df))))) (q (q (q (q (w 0x150410d40a580b2 0x23cc0f288f9014a 0x1c5c5b240a580b2 0x164052890511e6) (w 0x2962b5852280b3 0x3f64de82af1211 0x6fe6128c170771 0x1e0a051c4390145)) (q (w 0x12ea0e2c06300be 0x962102c4d508f6 0x18142fb42078ed2 0x1e8446686cd0706) (w 0x1cbc33786770ff2 0x17c03183d9000e 0x1f844d78a59078a 0x26a423c87e314aa))) (q (q (w 0x5b4263857f0fbe 0x1360268258800f 0x1bd210dc05915cd 0x33ca12dc5490636) (w 0x96243848b004a 0xabe2a481590af9 0x15e2167c3ed18e5 0x121a177c545087a)) (q (w 0x9206bc0d706de 0xc2a012c4710a72 0x282217bc50708e2 0x1cac4a042ff8a7a) (w 0x164404872a861b 0x1bb401486c71282 0xf1e07285c686df 0x81456180bd06e9)))) (q (q (q (w 0xdbe627836e840b 0xf3a1e8c549141d 0x13541b743cf8a3e 0xf2c27a83c886df) (w 0xff656783608793 0x9a413a8acf15c5 0x9d635f8b4084d3 0x13f454a84d51481)) (q (w 0xdbe1b7890508f6 0x1c145a3824914b9 0x8145fd42498d72 0x105623d84d507ba) (w 0xdbe44e84fd06de 0x12c221bc43d1841 0x11be357850f0d2a 0x2f4016804b0f5d))) (q (q (w 0x12c634482b4890f 0x12ee16382171135 0x34443244f183c2 0x59e0b38cae89eb) (w 0xa921d8c3b1122d 0x14860d7859d0446 0x1a4416680bd1429 0xb36146858f0186)) (q (w 0x163c0e485210415 0x14861668017051a 0x6bc2ce82230555 0x148c525820a8a47) (w 0xb3429085c3017a 0xb36146858f002e 0x6cc2bb826714c5 0x12bc0e583f48a43)))))))) (q (q (q (q (q (q (q (w 0x163c29088370b8a 0x2f3a298c2cd051a 0xfdc155820b0906 0x16741db82670c1e) (w 0x14ce00481b30aee 0x14f60e580570b89 0xd1446345598b1e 0x166a1a2c1950336)) (q (w 0x14c42ac860d06e6 0xa342c783450a42 0xbd41054345859a 0xe4429182ab0c36) (w 0x14cc2cf859d04ce 0x72c1ba81b30aee 0x170c2e082c9032e 0xb26166828d0b1e))) (q (q (w 0x28840628a6905a9 0xd1445686b90c72 0xb24146858f0f16 0x2f841d88394818b) (w 0x186c532859d0366 0x2ad4348848307e2 0x314166828d0b1e 0xdca062c2c90c5a)) (q (w 0x167c01d82670762 0xa342c781af0a46 0x196c35141af859a 0x12bc1a2c59b05ab) (w 0x15641ba83f506e6 0x31416482cd0b1e 0xa342c78521035e 0xdd42bb83b6818b)))) (q (q (q (w 0x72431d85c500ae 0xb24166858f018a 0x231c16a859c818b 0xb2406281950336) (w 0x179455540c58b1e 0x327a164c19b118e 0x29341b943b78c5e 0x2f841a243f18b3e)) (q (w 0xedc2e281cb07e2 0x31416482cd0b1e 0xdd40d983f0876f 0x163c2e185c10396) (w 0x72e06282c9059a 0x6cc241c0eb0f75 0x163c29e84af87e2 0xb2606282c9059a))) (q (q (w 0xb241db83870689 0x3162c780c50396 0xdd42cd82d50b81 0xfc425781b317c2) (w 0x170a0e5c58f059a 0x66c46387b105aa 0x72e2c781cb032e 0x186a164c3b5122d)) (q (w 0x167400782f50c5e 0xec5f083910556 0x1eea17ac58f06e6 0x166c0d9825305aa) (w 0x82c36182f50b3e 0x170454581c9035e 0x72c166828d0b8a 0x94e2c780c50592))))) (q (q (q (q (w 0x72409f86dd0c35 0x1b0c240820b0d22 0x99c1c882ab001e 0xdd40d9859f0b3a) (w 0x72c166828d035e 0xecc1d6858f0592 0x2cc209fc0c504a6 0x4fc0068195148e)) (q (w 0xb240e58253075a 0x231a062c58f018a 0x175c062413f8336 0xc9c1768784818b) (w 0x7260ab8852835f 0x72e06e80e30905 0x94e239850309d9 0x3aa155c2c105d5))) (q (q (w 0xab40d982a70522 0x66c2f288c6855b 0x5f60be88388337 0x15ec2be85011465) (w 0x35c24442c18806 0x19dc50f870881af 0x8d460842c98d5a 0x4540a742cd9906)) (q (w 0xb5638885aa822b 0xf1a175c76d027d 0x3a451742f581ce 0xdd634a87d2868b) (w 0x6ba16fc48105bd 0x1c2c2cb41af865a 0xeb62fa860a8723 0x2321d9c4bd0835)))) (q (q (q (w 0x1734169400b8016 0xaae2fa82aa811b 0x9a2077c4bf01dd 0x173442b426982f6) (w 0xed6513863685a7 0x14321dbc69b16b9 0x7cc12843c78d2a 0x94603483d883e7)) (q (w 0x7420f9c1f304ad 0x189460841d1898a 0xf6606c890284af 0xfc614a86310905) (w 0x44c20dc00f0905 0x6a411b4117822e 0x2f1a11bc58f1992 0xb741e141f983f2))) (q (q (w 0x8d431289af136a 0x164460487e10ce2 0x1abc287857b1892 0x2352240c69b00a6) (w 0x12be26385410d36 0x7f4101863f1699 0x14a4184813489db 0x14361c5859e8613)) (q (w 0x301a290c5e315d1 0x27f42cf452388ca 0x14c60d583930a53 0x331c15a81bb1595) (w 0x17b43514533851a 0x1f3c62f453d8e4e 0x17cc228861d11c2 0x28b442487070b96)))))) (q (q (q (q (q (w 0x261c1588b33066e 0x14dc2a185411116 0xcde4c189131176 0x320c24082cd0555) (w 0x26d426f8baf130e 0x19c433c8bab14e2 0x244c251892f1892 0xaae2bd87df138a)) (q (w 0xaac34d82b116c9 0xa5c29e8983066e 0x2b740a884e31226 0x2ebc2ba83490946) (w 0x8c411a85b48557 0x12062e68032866f 0xc9429ec951131a 0x132402e898512c2))) (q (q (w 0x25bc4748cef12a2 0xc9426e8920864b 0xae4481432591d2 0x3d407887b70292) (w 0x2dbc4c2813716b2 0x16f44ea88e909ba 0xc9438a89990aea 0x26122acc96f0992)) (q (w 0x15644b0853d0ede 0x15d42de88e90992 0x2a6c4a8896f064a 0x136460f432591d2) (w 0xc9603288e9064a 0x1a6c4c2816f1331 0x14f64658cbb048e 0x15660e183d50c11)))) (q (q (q (w 0x213c18a827903b5 0x21c45a78c5b159e 0x2a4428487df105e 0x77c12380811352) (w 0x25ec2a084bf1196 0x1bc22a4247864a 0xa4c19587b70382 0x1a5c123868d052a)) (q (w 0x25841ec896f1206 0x25445a48c0d0192 0x26644ca88cb0b9a 0x13a064c5cb145a) (w 0x115421983d5096a 0x18435389f91406 0x13e0e1868d0526 0x261402781df19f1))) (q (q (w 0x172c4658a2d0192 0xe141ef404f8c6a 0x92c654828280c3 0xcc41b38365042e) (w 0x27744588bae8193 0x246c19284850946 0x5ec5a7884e83bf 0x14244d488710fbe)) (q (w 0x11c40a88c491346 0x150434d891b097e 0x25ec4ca81df1332 0x1b41ab4247864a) (w 0x3f450a81cb0db6 0x112c4388bc312a2 0x31242be85090876 0x1f7c4ca84711196))))) (q (q (q (q (w 0x25ec25f89a31352 0x2cec42a406d864a 0x58c0ac8bc31126 0x1f7c5a7884f00da) (w 0x12fc01489a31352 0x25ec4ca85410d36 0x23a412382bb064a 0x18d40ef89991236)) (q (w 0x1c12036cb1f1236 0x25420efc6bf0ace 0x1b2123c9850ff6 0x13c21a424b8ed2) (w 0x12fc4c6803300da 0xce036832512f6 0x26142c7832b046d 0x26542e589510b9a))) (q (q (w 0xcc0278040846f 0x2dba027c98d00da 0x10411b805d0682 0x1b40198029131a) (w 0xfb4533405d890a 0x215429b868309da 0x142418588931892 0x85c188887102da)) (q (w 0x1ce43428bb11596 0x12fc23888cb0e56 0xc944bd804f1236 0x8ec34e8485046e) (w 0x26140d481eb03ce 0x1042e5802900ba 0x1764c6806d0066 0x1bc1c480bd0929)))) (q (q (q (w 0x8dc125805d00e6 0x26340208485132a 0x17603680330052 0x110c35b81f306a1) (w 0x1e2418d83b70f3a 0x224c3ea84ff0a0a 0x215416b853d1892 0x11c449d8a15161a)) (q (w 0x150434d8643097e 0xa3402e821d1332 0xefc4bd891b02da 0x138c03a884f00e6) (w 0x128c1928029009e 0x1042e586a7090a 0x2f40368033131a 0x138c039806f0f6e))) (q (q (w 0x172c24284a30d4e 0xcc036898d0082 0x61c0994237864a 0x10c56582d1011e) (w 0x6b45b3834707c6 0x20dc21d86db0382 0x38c2be87b710aa 0x14244d488710fbe)) (q (w 0x2f46248cbb09fa 0x1a6c25f84711196 0x17410e89990a82 0x246c0b68029046e) (w 0xc94271897b009e 0x172c35384850946 0x1b4019898d0082 0xd4421081f28087))))))) (q (q (q (q (q (q (w 0x1e2418d825b129a 0x13fc282879d105e 0x31243ea8a911126 0x229c16b853d10aa) (w 0xefc0218a15161a 0x128c49d816d09c6 0x246c25f8471090a 0x150434d8643009e)) (q (w 0x25ec02e821d1332 0x1a9c014828d064a 0xcc4c680410b96 0x11d41b5403380da) (w 0x10e244848b08e6 0x15fa027c5410599 0x16fa02ec45102b6 0xdbc47a406d82da))) (q (q (w 0x4c45c2408f8a0e 0x18cc0ea81df04e6 0x4c62f9889d0e26 0x1dba0adc4dd1011) (w 0x17346824187965e 0x2344020818711f6 0x23f40ad88f500ca 0x86c468415b8946)) (q (w 0x6b65258ad0830f 0x61c0ad84e91201 0x75656286d282b7 0x56e0ad880f11ed) (w 0x5760ae85490b21 0x56c47c808f0051 0x57618d815c811f 0x11cc12980bb1815)))) (q (q (q (w 0xb8444787cb0eaa 0x164464e87e105b2 0x1abc2bd8a7102ce 0x61a05dc6990d26) (w 0x1d143f441df983e 0x19e453741f38a86 0x12f420b8a9e8437 0x164476816d03be)) (q (w 0x8de0ad88f90a82 0x23b415e86f311a1 0x3fc0c3424b80b2 0x296a07fc1df0496) (w 0x3fa125c43d0732 0x9443ef40ff8b1e 0xbd4298880684a3 0x13f4287885b01e2))) (q (q (w 0x234400385e901ea 0x164476802911de 0x56c47c844b090a 0x16447682bd0b9a) (w 0x1c1aa887a800f 0x23b40ad88f902da 0x31ec480400780b2 0x29fa003c00704a7)) (q (w 0x11340d5883b04fa 0x3d40788a85100e 0x23e42a081df097a 0x74212dc5e302b6) (w 0x96c43d815d0a1e 0x1abc11b8901030e 0x138c2428007120a 0x23f4251883f0d3a))))) (q (q (q (q (w 0x77c25e802911de 0x56c47c816d11e6 0x3fc47d805911da 0x1a640ae82b6800f) (w 0x23e425e89050d5e 0x23ec02c88ed02b6 0x1c47b808f01fe 0x9da0c3c02903be)) (q (w 0x168c07c81ab01e6 0x74610e85e914ce 0x6ec31f8ab50e11 0x8de51084b3076a) (w 0x8dc0d286190b45 0xf141bd81d107da 0x16c0338a551076 0x17344928a590fc6))) (q (q (w 0x61c10e89010896 0xa4363889d0bd2 0x5b447981df097a 0x164476815b11f2) (w 0x23dc04780ff11f6 0x1644768259000e 0x1b344668ad4830f 0x35c29d8a231042)) (q (w 0x5b422283c10176 0x5741cd83a10d26 0x1dd205dc6990d5e 0x10c066888f0e3e) (w 0xb6417089ef138a 0x1b453987e10fbe 0x1a64357869302da 0x35c22580ba81af)))) (q (q (q (w 0x241205dc39b0742 0x135447a80bb04a6 0x23e40ef84bd011e 0xa402c88ed02b6) (w 0x317a05dc8fd11de 0x2ae41a787750c46 0x3341f586b114e6 0x10c2468bbf19e2)) (q (w 0x24943f089ef135e 0xe6c05d844b0b9a 0x23d434981870742 0x1c47b84d5011e) (w 0x23f40b680ff11f6 0xa40ad88f911de 0x77c25e805911da 0x169c64e400791e6))) (q (q (w 0x23e34e8541069a 0x1a7423885071891 0x16447684bd02da 0xccc0ad88f90052) (w 0x1c26d88f7077e 0x33442540bb83be 0x27bc402848b0caa 0x2a843f087e505c2)) (q (w 0x1a4c22486050322 0x2822066c16d0a0e 0x1b4c170834b0472 0x230c325864f0126) (w 0x288c3f0882100da 0x943a587c913de 0x141c34980cd07d6 0x92049c53908e2)))))) (q (q (q (q (q (w 0x29cc40e844913f6 0x24c35982d9177e 0xbdc0b685070d26 0xd0c09840938d3a) (w 0x14dc0498901019b 0xe8c2d485a70176 0xbdc43d88ef074a 0x10404789050d3a)) (q (w 0x5b447e82bd11a2 0xefc19984db11ee 0x23e40ef84bd000e 0xa402c88ed02b6) (w 0xbdc066887a8127 0x2344020808f120a 0x27d429b88fd057a 0x23b40b684710126))) (q (q (w 0x23dc34e84bd00b2 0xefc199850709b6 0x23e401481df000e 0x644012408f82b6) (w 0x1f344d489ef0fbe 0x23c48084ab0a7e 0x12f434e809313ea 0x5b423885070d26)) (q (w 0x23e4014805911da 0x23dc1df833302b6 0x23f40ef800709b6 0x201c0d18c88804b) (w 0x70c0b780f501e2 0xaf446885f3113a 0x1cc4482802511f6 0x7cc43d816d08e2)))) (q (q (q (w 0xefc1998507097a 0x77c00384db11ee 0x23b40ad88f90052 0x1a6c64e408f80b2) (w 0xad437f89050a82 0x286c346861d0d46 0x23c1cb81c313f2 0x23442f9802511f6)) (q (w 0xccc47b82bd02da 0x12f400383bf09b6 0x23b40ad88f903be 0x6c2003c02900b2) (w 0x8641e980770062 0x6940f1814704e2 0x32642ec805702de 0x143c24840258386))) (q (q (w 0x15e420286cc8053 0xdf43e240318a16 0x30d407e80c880af 0x111402b40598e36) (w 0x1de10683ac80af 0x8945da408f845a 0x18e03183cc8127 0x2d6a05dc3f704e9)) (q (w 0xbb400340c9819e 0x33e17e8006819b 0xe7a06bc40915a5 0x3845f140ff84d6) (w 0x51e28489608263 0x56e56782691995 0x2a9c4f786470cd1 0x6320b7c5070916))))) (q (q (q (q (w 0x960e182b5004a 0x29ca0c3c0c5000d 0x1a4c1738a990cf2 0x141c2bf87e113de) (w 0x646606896c831b 0x318435385e7129d 0x31c5be8b088387 0x77e38b8adc83a3)) (q (w 0xcc28381d10155 0x25b44af8997021e 0x17740ef41f392f2 0x7cc38b8bb9145a) (w 0x136c26f81750eee 0x22ac3bb417589c2 0x5d60e18175129e 0x77e4b7803312c1))) (q (q (w 0x253a0bac175000d 0x27b4405420d83ca 0x21bc20e8996843b 0x4fc2f98cff145a) (w 0x122c51188211016 0x43c01984710a0e 0x25b44af869701b2 0x87425e84db09be)) (q (w 0x141c245421d92f2 0x25b4556895e844b 0x120a116c4db09be 0x257a11bc0e501be) (w 0x5d211cc94f177a 0x3dc44842539016 0x15042a4896d04b3 0x3bc5e8896c84b7)))) (q (q (q (w 0x17cc524895f01b2 0x3dc040896c84d3 0x96c13481591122 0x29244af80d90a0e) (w 0x1c5c4cb85f30d2a 0x25b2040c721132a 0x1334263895f14c2 0x87412985f30102)) (q (w 0x5d44a7820d12f2 0xb5c22e40818c6a 0x8362a080ee82eb 0x16ca10ec6711891) (w 0xaac38387bf0d3a 0x18042ee81ad045a 0x28b419886930a0e 0x7440f989950e2e))) (q (q (w 0x25b44af810f08e2 0x138426d84df12f2 0x253c14681c3097a 0x17cc51641c38c6a) (w 0x8344cb81f39016 0x54406c810f132a 0x18d44a780810472 0x239a040c1c3000e)) (q (w 0x2044bc82010576 0x70c0038635129e 0x70e23987ca8103 0x18d44a780810321) (w 0x3e407984828103 0x80637b80068323 0x2660e380990499 0x218a0e3c47f01f5))))))))) (q (q (q (q (q (q (q (q (w 0xc82116c5070a1e 0x12220fbc1f70f1a 0x197c2ac423994fa 0x94e2c785d70ed2) (w 0x119a12dc2b9000d 0x12d43794269885a 0x9ae2c78c1f1932 0x1a129c253183d)) (q (w 0x2ab2062c0c51016 0x9ce263869501b2 0x25ea13ac9c50f21 0x43c4b24277864a) (w 0x941d883f08507 0x2f6c129813f04d6 0x962c785d7018a 0x3aa062caaf094d))) (q (q (w 0x9a2075c8590bfa 0x5fc02c42538826 0x1efc0b7827480b3 0x1a5c25f827301b2) (w 0x5be357854108e2 0x4b2134c6930eb9 0x146c007426b88fa 0x131412542758a4e)) (q (w 0x218c0718a5e8497 0x11c425f82248527 0xaae08780330d26 0x126215bc53908ed) (w 0x255a168c47b09aa 0x1abc0ae42838506 0x926385824885b3 0x106a170c2e303ad)))) (q (q (q (w 0x176c28d82ed802a 0x6417642f58a4e 0x4bc041846a85db 0x250a08bc009022e) (w 0x243a17ec4cd09a2 0x243a188c90d021e 0x2132190c91109b2 0x136c4a8432b917e)) (q (w 0x18941e1433383be 0x137c26a89448683 0x250c26d8954868f 0x137c4a84347868e) (w 0x27bc02143338666 0x147429582ec8697 0xd3e040890a869b 0x218412d8cd30a65))) (q (q (w 0x22ac5ea82e11106 0x96e4a9894308e2 0xc9412d8cb51215 0x13644a28943021e) (w 0x307c64784bd09ba 0x11c4257425b9536 0x8640d843578d5e 0xbee17d80068363)) (q (w 0x821b7ca8f0fed 0x8fc01540218c0a 0x19f462b8042870b 0xe6633c8c088713) (w 0xe7e220853f0af1 0x1e21d2c92d000d 0x1a1d6c0b70056 0x181455040e781ce))))) (q (q (q (q (w 0x1a6416c43b18892 0xfdc2b181be85b3 0xa461488006837f 0xed6358850114e1) (w 0x2b221dbcb3b000d 0xf1634987c91046 0x144c1e2875b0241 0xc161828006879b)) (q (w 0x1a0d0c1a1000d 0xaa400342a5854a 0xa9e15380068553 0x1a17cc2f9000d) (w 0x38c00343d3933e 0x37606e800681c7 0x1a070c0e1000d 0x69c00340e981d2))) (q (q (w 0xa361468006834f 0x1a150c2a1000d 0xbcc003428f851e 0x6a60d4800685e7) (w 0x6d20d9c1b3000d 0xa5c18741b5852e 0xc1e1838006861f 0x1a1eacad7000d)) (q (w 0x29dc00343d99596 0xf8e5d1800687bf 0x1a1f8cb0d000d 0x298c003440994d2) (w 0x105e5d880068827 0x1a20dcbb3000d 0x2f5c0034421914e 0x10d65ec80068867)))) (q (q (q (w 0x1a221ca15000d 0x3014003445595f2 0x11de36d800688d7 0x1a23ec7ed000d) (w 0x139c003449190f2 0x5260a48006892b 0x1a24cc2971941 0xa5c66241418282)) (q (w 0x12d66638006895f 0x1a273ca11000d 0x282c00344ed9706 0x74e0e9800689ff) (w 0x1a1a2c345000d 0xa5c47843918722 0xa5e14b84f28a3b 0x1a0d7c1af000d))) (q (q (w 0xab400341cb8396 0x13ce5e58006855b 0x1a184c309000d 0x4c400341d183a2) (w 0xa4e14980068263 0x2562003c07b000d 0x3c43eb407b804a 0x14b4176452b81ea)) (q (w 0x13dc05d451f8a3e 0x3c09e40bb8236 0x43c443411b802a 0x43c4b3413d910a) (w 0x154241407b80f6 0xa3415a83d30182 0x18fa02ac13f09ce 0x11c460d43d39496)))))) (q (q (q (q (q (w 0x106c2cf44e78986 0xf5e33983d689ef 0x1b421d8c50b0761 0x59a296c2e30d26) (w 0x24620b3c6710cf2 0x43c01945318102 0x1a4c17389da8067 0x9ae13581348a67)) (q (w 0x243a29ec4650759 0x15764b685598c6a 0xce448e88b91341 0xaa22b3c315064e) (w 0x31c1ef40e181c2 0x37c51a456b8206 0x150430f8c9a81bf 0x15de34c84c70adf))) (q (q (w 0x142c3028af10615 0x150c26384031362 0x3562a080d48807 0x25322bdc71911b5) (w 0x15a41c6457d8a92 0x163e2648136871b 0x14b2023c0470ee5 0x38c09a452d8a26)) (q (w 0x10fc32845938106 0x2d1416f83b88b2b 0x8cc1eb42df89b2 0x2e6c11583d68467) (w 0xfdc16f422b8d32 0x13c415a42df804a 0xf5e26b85888773 0xe9a26bc4b50021)))) (q (q (q (w 0x10dc17f43a78d62 0xb1c18742c18582 0x8b40a38870858f 0xbfe15c8918828f) (w 0x27820b2c45102c9 0x9406781af0e42 0x6a40084437851a 0x162644b801089e3)) (q (w 0x10da2cbc559057a 0x302a21bc8b31016 0xaf448743998732 0x228a21bc011086e) (w 0x1da421b45a58352 0x16a650386f08b4f 0x11dc24180f114a5 0x124624884368b57))) (q (q (w 0x307c24b83db0729 0x105c540859f07c6 0x12442f481a903a6 0x17a42ce41d3886e) (w 0x12c529441b8836 0x6ec2d583b90672 0xb41dc44918542 0x106c15081bb0922)) (q (w 0x1b7c18384090352 0x165c45985a703a6 0x10da0d4c2b9086e 0x22e0d4890f0116) (w 0xcaa0d4c1eb0021 0x28a462b41d3962a 0x2a8433b87df0a32 0x12dc16e80c883d7))))) (q (q (q (q (w 0x17444540c98d26 0x150c442405d9092 0x307c00842a192ae 0x1b4c1cf86b485bb) (w 0x19042a343078a1e 0x254008432b8e2e 0xe7e34e856e812b 0x25f220dc6af0a65)) (q (w 0x1b4a21bc7290e2e 0x42248c2e70a1e 0x58c53941e783ce 0x142c61b45198a1e) (w 0x944b345478c0a 0x10240dd83b88adf 0xa3421083a5005a 0x6ec1ec43b9834e))) (q (q (w 0x1086146898f056a 0x2b420d6c1ad11bd 0xe9614683a503f2 0x9aa0a4c1490411) (w 0x7f4182808706ba 0x33b4146849483fb 0xf52135c8671112 0xad40dd81410342)) (q (w 0xd0c1468421131e 0x120c38c81ac8283 0x12540a08343051a 0x9ac14680f501e2) (w 0x5060b6815702c2 0x157c22b87150b15 0x30c0f784fb0236 0x2db44408a530182)))) (q (q (q (w 0xf52061c4770183 0xc1404380af142e 0x1440258a210676 0x2be43b80c10186) (w 0x220c0fe80c70971 0x1a4c38a8cad0122 0x149408d88850abe 0x13f44c0851b0a4e)) (q (w 0x221c0578877051a 0x28c1c240af9116 0x1afc0df87090b0e 0x26e41ec82f30176) (w 0x164c1eb817d025e 0x2ee04180e30ab6 0x2c45f4802f0b41 0x156c050863d006e))) (q (q (w 0xaa01bc8771442 0x1c2402a80a30502 0xdc1ec8ab5025a 0x9d44f3857b0c36) (w 0xc2451080bb0a36 0x38c04181fd0016 0x156c07980f91102 0x5044138877015e)) (q (w 0x5b40ab816104d6 0xe92005c34902a2 0x218c2618a83140a 0x524432886b0692) (w 0x3dc07a80f10036 0x2c42983430e1e 0x5b40ab816104d6 0x6e0b081c88017))))))) (q (q (q (q (q (q (w 0xde0b681571111 0x2a02ac16d11a5 0xb8c5a9400b830e 0x4b2051c4710143) (w 0x2be04183e3028a 0xad2058c16d108d 0xce41ec802f1902 0xfc415382a90106)) (q (w 0x5b445b8ced01c6 0xa3401b81690162 0xbd408b403782a2 0x148c22b845f08c6) (w 0x27407180830056 0x120c594853c8163 0x3d40dd823b0162 0xcfc15a809d01e2))) (q (q (w 0x38c057409d851a 0x28ac6158ad0815f 0xde401284e90d22 0x120c1bb83ef07ea) (w 0x11541ec80af07f6 0x3c407a80f7051a 0x2b4403c814a815f 0x941ea812b113e)) (q (w 0x2aa42328b290e4a 0x2bc0068195027e 0x27614680f5013a 0x822057c15710ed) (w 0x2bc1ec8037096a 0x224424088828163 0x130c23284630412 0x221450b8887016e)))) (q (q (q (w 0x3e4028804b08ee 0x2c444080e70406 0xedc1ea82a709fe 0x55c445888d051a) (w 0x2c01b809d004a 0x1694104405182a2 0xb4a058c241047a 0x1a426488910876)) (q (w 0x2cbc441853d075a 0x222c44080f3110e 0x279a05dc011004a 0xac5b6846305be) (w 0x108411d82430176 0xf640588477056a 0xa340ab889500a2 0x2c01b809d015e))) (q (q (w 0x1254406400b82a2 0x5a441380f501e2 0x218a005c28d0016 0x17340208c1f09ba) (w 0x82412d84e910de 0x94434886b10ca 0x6c02a816101ee 0xee40c8400b8016)) (q (w 0x190c43b82bd0022 0x2ef4441401b9126 0x222c44a88890bfe 0x4f401283910d96) (w 0x224c005801b110e 0x1d64448401b90ee 0xbb200dc8930036 0x1ed2015c5630ad2))))) (q (q (q (q (w 0x137422d403785d6 0x291c59783948083 0xdcc02084830bc6 0x1da433088a28083) (w 0x943ee85d10022 0x65c0cd87b10f3e 0x120c5f085cb06e6 0x31c06c82a880a3)) (q (w 0xdcc0cc84cd158e 0x1ff43d785070d5e 0x2f8457f87b70082 0x144020c48306f2) (w 0x31ec46740518b96 0x1461b9848300a2 0x178c40582b9006d 0x1aa201bc3730906))) (q (q (w 0x7ec5548727092e 0x178c1bc8be115fe 0xde01b83730906 0xe5446783b31269) (w 0x178c52380370082 0xde02883730906 0xa4a020c0250561 0x3dc295405188d6)) (q (w 0x276273803280ab 0x2a5a057c02508d1 0x9cc01940b1804a 0x30610680328177) (w 0xca061c693074d 0x945a0411783ae 0x3f60bd80fc8237 0xca077c0ef0065)))) (q (q (q (w 0x1a6c16640ab8156 0x4b617b80328257 0x13a097c28d0d75 0x5bc019404f8d36) (w 0x5063498224827b 0x5e20a2c2e10065 0x17d456a41498bea 0x55e25781d08297)) (q (w 0xa8a075c17101d5 0x14fc12541618106 0x5b6117822a82d3 0x12320b7c6270681) (w 0x19cc16441798d26 0x56e0bb815a82fb 0x71a0c3c1590805 0x1a4c4e0419588f6))) (q (q (w 0x420cbc4710066 0x9bc00841998bde 0x68613880108337 0x420d1c1a30021) (w 0x9e400841ad84c6 0x71e13d8010837f 0x420e4c5f30021 0x99400841d184fa)) (q (w 0x7760ee801083af 0x4203ac0750021 0x1ac008407180e2 0x1be037801080d7) (w 0x420d3c1a70021 0x69400841bb8376 0x6ae0d58010834b 0x42039c0730021)))))) (q (q (q (q (q (w 0x78c00841c18382 0x7860f0801083c7 0x732008c1e90021 0x73c0da41cd839e) (w 0x1e60e78078836b 0x120a0e7c96b0acd 0x140454441e98bc6 0xaf4278859e83df)) (q (w 0xde431a87b50572 0xde0f48483006e 0xff20f4c1c10f69 0x6ec56741fb864e) (w 0x68403880b883fb 0x113c1694203810a 0xbc01685288413 0x8363108594805f))) (q (q (w 0x12605c80490169 0x16bc2d68231008d 0x2714514861f09f2 0x11e2fa82db05ca) (w 0x7ea05ac295006d 0x78405c81bb010e 0x39410241fb837e 0x8961c98190840b)) (q (w 0x2cb2115cb0f14c1 0x73415a422f897a 0x15cc48841f983f2 0x8c415e822a8463) (w 0xaec0e486a68463 0x2ebc0268910847b 0x8c44b284c9128e 0x30344b2404d897a)))) (q (q (q (w 0x8c626789470986 0x642026c04d12ae 0x251c264896509e6 0xa3425e8643165a) (w 0x250426489648497 0x8c4125895684b7 0x204393825a8497 0x255c488824b12f2)) (q (w 0x12f411e424b8462 0x89424e423d8496 0xfb41fb8535040a 0x12f445b80af082a) (w 0x251c264896508f6 0x3dc16740af8d8e 0x92e0728190840b 0x106416884ef0a6a))) (q (q (w 0x1b1c0578205044a 0x259425e8c61009a 0x25ea026c9470992 0x8c44ab804d150e) (w 0x251c26489651222 0x3e401b404d847a 0x3a401c83de815f 0x133c2b289568073)) (q (w 0x8164a384c912ca 0x255c10280390321 0x251c26484cf12ca 0xae40264205845e) (w 0x2c3c3514205840a 0x8c62e68516844b 0x12a211ec4f107bd 0x251a12dc4ab0846))))) (q (q (q (q (w 0x255c5278a49166a 0x2f545e284711056 0x1abc0128973040a 0xaf40cc821512fa) (w 0x69e0d38cec84c7 0x9961318ced1111 0x255c051c0a310cd 0x31c13280e901c6)) (q (w 0x98c44481a707be 0x8140cc821512fa 0x752071c2b9057a 0x168c04e85130c06) (w 0x125401d895710ce 0x125c27141d5868a 0x6a411185a307b6 0x7542d584bb1442))) (q (q (w 0x1a9c35182d70e56 0x2c3c11e84f109ae 0x128c45b86c701c6 0xae414682bd0692) (w 0x7560e48a4881c7 0x69c67680e907bd 0x25e42c785511112 0x25f40ea89470b12)) (q (w 0x38c4bd83910506 0xae415e802512e6 0x3052071c4a3116e 0x68404380e980d6) (w 0x1634587859c834f 0xad425d81e2842b 0x131c2a089e284c7 0x3340dd812e84cb)))) (q (q (q (w 0x6401b412f85f2 0x2432007c00f002a 0xf40da40158e46 0x66427885a28033) (w 0x6d609784d6807b 0x86610c821f0351 0xfaa10fc087053d 0x42c2d741238246)) (q (w 0x22404d82ec8217 0x3a024c049016e 0x4c01b4089813e 0xdaa006c017001a) (w 0x3dc449401398ae 0x26e2208c20802f 0x30c57b86050da5 0x16c0d440c392ee))) (q (q (w 0x26bc57e814084d7 0x7820a0c50713de 0x224a137c2b30976 0x6fc0ed427182b2) (w 0x76c0fe801083b7 0x6a20fec1bf00ea 0x2912139c1bf00ea 0x9d60bf8367035a)) (q (w 0xa7c113841108cd 0xa9213cc0870172 0x68405c427b851e 0x87a05cc171010e) (w 0x72c156421f8342 0xcc448d427d85f6 0xa0e16d8b988503 0x10b419e81a10f85)))))))) (q (q (q (q (q (q (w 0x2d043828701013e 0x1c4241413f827e 0x6ac0d4428f80d6 0x2492149c0730392) (w 0x337c4b142a38a1e 0x89e0d28226854b 0x2212044c089016d 0x118404442a981ee)) (q (w 0x3dc441408982e2 0x22422c800e8563 0x2252044c1d108c2 0x6940d442c981ee) (w 0x15f412b8a08859b 0xdc449742578a92 0x2260b88088859f 0xaa169c6030949))) (q (q (w 0xae4e682490c2a 0x13545fd83dd0a39 0x1cac11242df88f6 0x2bfc00c859a85c3) (w 0x178c30688d90d0a 0x10fc1e140198e3a 0x187c34c8adb166e 0x2c3c0d5850c85c7)) (q (w 0xbb626c82dc85d7 0x1b8c2f186850dd5 0x6638e80190c22 0xbd648885071235) (w 0x6627e80190b11 0x18d417bc2f51219 0xae462784d50032 0x1adc206808e8033)))) (q (q (q (w 0x56425282870f5a 0x21f422584d10cc6 0x7b405289b71216 0x244c30f853709fa) (w 0x105401289111232 0x23e00684fd05a2 0xb7c04787210301 0x6415c84fd05a2)) (q (w 0xaec16e408f8d8e 0x1adc18f8076814b 0x198c3d684a5050e 0x1de2a4861f02b2) (w 0x2e320c0c1d71995 0x141448986c700ee 0x112c01289b7099a 0x244448c84db1216))) (q (q (w 0x12c2052c90d014a 0x6f419686e7159a 0x7b615d8224837b 0x23c05282878e42) (w 0x16a2047c2b90032 0x6f2052c6990c3e 0x6f600687210606 0x1bb415c830d05ed)) (q (w 0x641258bfa85f3 0x257a125c4fd05be 0x256216fc9950a0e 0x5a182c9850a0e) (w 0xccc22585cd00ee 0x3dc138430985ba 0x14142668308861b 0xc26012830512c2))))) (q (q (q (q (w 0x112c196c6630551 0xb7425184bd068e 0xc1418486af0a0e 0xc2615d82df004a) (w 0x109c13080a70795 0x28243bd843f0736 0x20b430f82e30e6a 0x17343fb882b14aa)) (q (w 0x4cc05f8134814f 0x69413c8087051e 0x5ec0df81db064e 0x95459b40bf801a) (w 0x2b3c05f8847089e 0x344a389790452 0x25dc1d08bf88267 0x85462b85ad0b5e))) (q (q (w 0xdd414e8603033a 0x4cc053828905b6 0x13f460689470b9a 0x1a644958975009a) (w 0x144428186970c3e 0x20c43a1851310ce 0x26bc396882b0fe2 0x944b987f71052)) (q (w 0x42a053c9790d5e 0xdfc4f787f10372 0x67c414882b0002 0xb6c18e829d0de2) (w 0x28243af87650512 0x1a5c34c89770aaa 0x628885030d5e 0x154c085c0f71111)))) (q (q (q (w 0x418e88248267 0x155435786991412 0x40a000c5110a06 0x194c09c824f04d6) (w 0x271440281ab0f8e 0x205c40f81910ea6 0x1abc303872d1046 0x113c12a8656826b)) (q (w 0x2fc4168847100a 0x8a418f8acf0de2 0x4cc2aa81350002 0x2c3c60689470b9a) (w 0x24ac4ba84fd0946 0x944b9861f0d32 0x144428186af12f2 0x29c006851310ce))) (q (q (w 0x9dc24c82bb009a 0xbe4125830912ae 0x615c8019011e 0x7b200cc00d0055) (w 0xae15c86c713be 0x105416885630719 0x3427e891d05ee 0x23e2368962809b)) (q (w 0x1a2452581cd1741 0x944c9870701f2 0x1a92053c3310e2e 0x29e38b80a70966) (w 0xaec1158095011d 0x415c802b009a 0x244421b81ec8057 0x615c80010056)))))) (q (q (q (q (q (w 0x56a013c0270705 0x5cc42c808300e2 0x1c40fd402b801a 0x18a026c00d0356) (w 0x3402c406386fe 0x214c289888480b3 0x26f40cd8326811f 0x1ca41124133801a)) (q (w 0x1941768000826b 0x152460740018002 0x1d1c090415b8d5e 0x1d6c222844d0e76) (w 0x208c539853b0a8a 0x1a5420e86af08de 0xdf40a5412185ce 0x122c24486cd08e6))) (q (q (w 0x52a0d2c9ef135e 0x15fc5bb84010a8a 0x1fac24486cd075e 0x1d3c3a989ef135e) (w 0xe8402141b98d5e 0x28a44fd85ad18ae 0xdfc11c806283db 0x1b3433e804680c7)) (q (w 0x1d344f789af0916 0x1a6435786950e9e 0x16b2023c753078a 0x11d41be8103008a) (w 0x122c24481390cfa 0x27144fd86f116aa 0x187c40b881d1452 0x21c11340458d32)))) (q (q (q (w 0x1fc41c4848a8273 0x1fdc414882b13de 0x6c430d41fb8d32 0x6c60e482930b46) (w 0xca2105c00d0415 0x3455e4215801a 0x8e600683d8844f 0x2b3a066c00d0199)) (q (w 0x34510424b801a 0x76600681d884ab 0x1022130c00d14f5 0x3453a426b801a) (w 0xa26006893c84f3 0x242168c00d08a9 0x341934091801a 0xbc600682f085c7))) (q (q (w 0x237217cc00d0c99 0x341c84309801a 0x3f600680fc863b 0xcf20d7c00d035d) (w 0x340e74327801a 0x9260068248839f 0x6d2194c00d0655 0x3413a41b5801a)) (q (w 0x7f600681fc84eb 0x4ba137c00d04dd 0x34131412f801a 0x98e0e482cc801b) (w 0x117410780230241 0x8541b24121879a 0x18a44f282ee842b 0xa0c0bc8a08859b))))) (q (q (q (q (w 0x5e634b89ef135e 0x852177c7210449 0x85611381730336 0xcae2a481590731) (w 0x244c30f8699171a 0x246406c8697004a 0x135425e82ef121a 0xbbc4e9822485df)) (q (w 0xbbc4ef822485df 0xbbe00082b90d8e 0xce634a82e70a31 0x258422586af0659) (w 0xcb64ac895f1286 0x26fc434818d1309 0x200c0bc84d2831b 0x2714402816d0fb2))) (q (q (w 0x151429d837d1452 0x317c3f087df0fca 0x1a5c4928399091e 0x173434c861f0896) (w 0x67c592845c82db 0x6fc3b886070ec2 0x20cc1b78547186e 0x5ac435887110a6)) (q (w 0x5b40a88b1b02c6 0x187c34b832b00c6 0x112c0c685cd0d32 0x422582cf004a) (w 0x33cc2c04179804a 0x14ec22489fb0046 0x207422e83cd083e 0x58c1738c090672)))) (q (q (q (w 0x187c34c86af083a 0x252c4a4895110c2 0x5e6012800102f2 0x26540b182e70241) (w 0x24dc4c4808110de 0xcb465c81791232 0x401284bd09aa 0x11cc0b7832a8243)) (q (w 0x122c366888b0cea 0xb6c4f789af01ee 0x1a5c4928a730fc2 0x5be35780d90896) (w 0x5bc0ac80f71115 0xb8a0b7c025130a 0x4e60df81db0272 0xb5c07b887d106a))) (q (w 0x1dc43b0819f08ba 0x30dc2fa86030c0e 0x5ac186836f0a8e 0x17340b6832b00c6) (w 0x3640b7861f0d32 0xb3c2258697097a 0x12f426a832d0896 0x63804a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429167669),(2,465525886210949823445525536671426889138180),(3,106114818875444),(5,4362502177),(6,8560140528398481260584),(7,14631420108),(8,1044931881714384936),(9,3991994022591663856214842161615652056113233926),(10,1139534415010627648),(11,138552894521374),(12,1148557009308319959),(13,711636915207962654),(15,812120101089475198925517660165),(16,446504301669681561009203291700883523969094),(18,231),(19,1459212463857246245),(20,12987070831177165832221),(21,544757999706621171073201250344),(23,8560280159230396276869),(24,7708187196958725059795520710180941),(25,8322211925),(26,7674638247921714299015),(27,9798992004),(28,118211795263540),(30,1085497265722130472),(32,141295700721728),(33,56494542842844045061542538519756570630),(34,285123625092330582038747868319045734959319067996184596),(35,3133427584607427992072392370299008428951273492),(36,4868318109604165922084120947654791),(38,62871263783835430745579560),(39,14093884498192760496175),(40,671110017394835484),(41,37783285731457754704044064),(42,10671390806),(43,812120101421584154493641629737),(44,1148549861475885213),(46,7139977680661342310189806297776216),(48,8560212598639050236040),(49,188590712199465911772094452465676226143281349338243112),(50,1843241),(53,79723788034088),(54,12987070831176964505665),(55,110510113611816),(56,79723788017704),(57,110510113595432),(58,110510650499112),(59,21104009731682277039752605758757896223),(60,900795251014271017),(61,1139537163924963430),(64,12952928328),(68,72845824128356207287140392),(69,16980295766),(70,108203546837467422681391177),(71,7822131141764270759966),(72,1153061707239014572),(73,130302598029444),(74,17114341416),(76,8781505959783715446919),(77,106389641527145573401231391),(78,186922815889437),(80,314474552157359355011633750036),(81,37221548252350366554413507199040495636),(82,314473646385435442613838282814),(83,140202162528297),(84,139649050722388),(85,4685909894469455093780),(87,14429601924),(88,1148557009308074158),(90,12013584516),(92,62870525909568882736169000),(93,1531277205459083317),(95,4868332968512300397842676258578472),(96,4685909891720541372436),(97,8032775075259019681438149892390972),(98,29319919527920164951080992),(100,4237311747681774469810101278292298413587349508),(101,1842008535035191302),(102,106115557081140),(103,139101174472756),(106,124826276857168573766500439),(107,14020088513050675093573),(110,86321663205428),(111,972894630990553235),(112,959364588171845684),(113,123151745474625),(115,117108525670452),(116,53198639737299335484858408),(117,544757999522153730336105742449),(119,3579091736499086163988),(126,140750441652369),(127,76170591781490887186694300),(133,123159731503134),(135,16979255381),(138,67102393593621030745907342),(139,572004987136606237),(140,106390084249003342296588320),(141,9445881521099331322062),(144,343044507097994777308620850910730320781352),(145,2292174755704676234238833057022001),(147,139648648118398),(149,14093884498192559169583),(150,531478088182833183),(151,106115556081704),(152,9298118361792853803060),(153,9445602265481472090152),(154,15101075496),(155,38387564200847579227545673),(156,8707732500883621158952),(158,4685981954812272091189),(159,348491517940603312433144698252208163135528),(160,1032479775975951629076266450964),(162,572004987136647197),(163,1135023664799686749),(164,4132561606655657492524),(165,33853944744784538091667500),(171,1080970020957888533),(173,2576175538829538359202231343120415),(174,314473646569853337156956200991),(175,309520072839514945129158246432),(176,547233879785268492816664821893),(178,106389641527147773028442129),(179,37782510954694210417598493),(180,31435650370187261385113608),(186,467979117176333974136145870868),(190,886442145340542829720847048774),(192,52896408282395678191190056),(195,309520677413177285476096778271),(197,876630),(199,623994323909180582197724250245),(200,16107888772),(201,1843393),(202,117112149622918),(203,12544200349122673844244),(204,16175145000),(205,106114751766568),(207,1315075283132653572),(208,97318390079528),(209,95118829854760),(210,38091780385588636604844416561064007139407406923796),(211,52291945372594961009139752),(212,1044931881580167208),(213,11074052136),(214,106114751782952),(215,12953575476),(216,623994322876185449661385973800),(217,11074052148),(218,12952436776),(220,25669038773104548733799879189683754813042752487444),(221,11745419304),(222,139102986444957),(223,106114751537192),(224,11208286248),(225,2576140873485459673672115334627372),(226,1787969188669833225),(227,132504104607784),(228,15638011944),(229,1080950232232017972),(230,1035923583015108649),(231,945850874592810836704130506816),(232,132503030603816),(233,1080973871396167761),(234,14295834664),(235,97318524297256),(236,9445746381770133438623),(237,7121298999745717608488),(238,128104984272936),(239,138552828133500),(240,792724804889280552),(241,1044931881714614312),(242,15101141185),(243,1044926384022028328),(244,7084301905715446415400),(245,17727301640552726402224752350871506978916512330995684176412704),(246,2581031544888248453245760753394660959900567158082838798356),(247,106390084249004992301891615),(248,1432213955031851038),(249,140201223004213),(250,15053034108739421585474),(251,32038895686787773401235486),(252,5111736730573742177289567514705961),(253,11602063200798745824134465374109332606067369213958),(254,70125113998065315597131816),(255,2576168111189302633407583976308806),(256,117110941655092),(257,7674624745369370665000),(258,15033172057),(259,2097217),(260,314470925933316346883594133512),(261,12483674284),(262,111225344855152483705151561),(266,9445602263832137539624),(268,1067480666646577192),(269,15385147571205036466236),(270,292189213930665212027620483104),(271,62568294459168825069862952),(272,66497893727275173822021780),(274,2097192),(275,1153027619291390109),(277,14430150696),(278,954848891298914397),(279,1646681),(280,2576175540341064595613143198580774),(281,7464813136390581461053062255345711),(283,1080981019094589574),(284,103915527053364),(286,9932537896),(291,623991300413729154540505931863),(292,140204712902876),(293,106115557081245),(296,874017103607259134218629300233),(297,8855513638850856026253),(298,17114325164),(299,34894767858756205732264279960763345557466126843935),(300,131955824656414),(301,12618104419557713789007),(302,11990861078954968186946),(304,139101174472878),(305,905320293735661608),(306,12618144960201368461319),(307,8560307180278673342613),(308,314474553079750605192651513876),(309,139100905914420),(311,860291443683557416),(312,1134993975838253089),(313,8560194579840212541480),(314,9445746381771072839720),(315,16912449632),(316,9445881505701738938527),(317,103366643712052),(318,8855306436429323575348),(319,106389641527145573267013661),(320,1148556456263385152),(321,14020088509750529450037),(323,16980123701),(324,9445872497403912134830),(326,1466420),(327,1080944184649654312),(328,12013690932),(329,110512730841128),(331,5111711971772292256281481385705525),(335,7637744768020833730696),(336,8265096195010676318292),(337,106390084321065883868069917),(338,9371900838335818244189),(339,103366039601204),(340,118211727753246),(341,1531277205459083284),(342,846758102799622196),(343,12987079838376420573215),(344,118210922348574),(347,12618104424505784598615),(352,32154429962150614613394446988229873694625247789087),(354,126941712344346214680379418),(355,9298023809294114586677),(356,139652406165534),(357,886434585716887172540965371971),(358,314473646016451014945669767241),(360,959364588843016244),(361,4807210883763621785488106455695392),(362,140204712779969),(364,314474552710815725917550682143),(366,1769512),(367,9298239993615932465245),(368,9372081028506978877480),(369,12953575596),(373,124258303909928),(374,15101255720),(375,9335133484519042490408),(376,1153060605781074065),(377,103916399468596),(378,9298167925025503092800),(379,9298167936027263213632),(380,9445872497404247769248),(381,106115556941876),(382,116561655111769),(383,131954281152565),(384,1585320401457192977),(386,9298194957618987671645),(387,4237620726064983551705445587782019126869213213),(388,140204712665247),(389,4353868501142683140127),(391,9298023808194401632309),(392,1139528367697559616),(393,309519165997544756919897989124),(398,17114832948),(400,977386678698819648),(401,106115690905630),(402,16913277052),(403,140200551743647),(404,1148539963723727008),(405,21103888044654108532788318786090688532),(406,41875550215047132053771159514699726932),(409,138553028739144),(411,108203214755541697383882799),(412,37783433305408694575865885),(418,127557644099636),(419,119302783664200),(421,69288362302273860338241681474954887174),(422,1139542661952872654),(423,109958679560256),(425,1148555359906439358),(426,34155954870289455863037983),(427,38388006967746292936794197),(437,262470492295739760873408970758),(448,35062427847049946270531604),(460,172883050861806457100675712488001159561236),(463,2576175538829538359202231343570976),(468,4868332964281059952614886513688712),(471,12987070831177568526368),(472,309520072839514951176740634656),(474,309520072249205631669158510624),(475,12617556020),(477,292188911330234884052920860692),(478,1035945575865442438),(481,309519165997544756919495245870),(482,130568600618777928190623764),(483,37783433305411993647620125),(484,6653432566578523140752670048976900),(486,309511609325593316669022961676),(487,66196547657539709675143308),(488,12987079838376689074207),(489,1080995317645164722),(495,11007066164),(496,38388006855146405641027613),(499,116558702747783),(501,15053020595190753755202),(505,1153061709118447775),(508,1022569908321500267456127115302),(511,9298240004618700071108),(521,97866468073524),(523,124807187562548),(525,14020097521897116704797),(526,14020097521897922011165),(530,12987503185538090344480),(532,574473699433001609407595872390),(533,1153061706366836926),(535,4169428084752130842655),(536,29319661241973535297241117),(537,139101174136884),(538,139101174267956),(539,141300197212256),(545,12617678900),(553,2271892346101135253292025345753104),(558,309512818362206001125912772628),(567,314474552489441284032781615133),(571,12751790132),(572,1540287703248609299),(574,11611119668),(579,116558232887380),(580,12544200349672429617172),(583,2352999702199755993894608833871892),(584,14020088505352818434077),(586,97867072053300),(592,139650862661685),(594,2292184664666116030829683314130976),(595,1540282755513507910),(598,9371513496330056687701),(599,1080925488924762133),(603,14020088508101261893661),(604,35062649212482430412857364),(619,12616892456),(626,124825649627337670391423046),(630,8265010621120264962076),(632,11073388584),(633,117109934825524),(634,963856087936049173),(635,1044942876696543284),(636,14093884498193834369086),(652,309521886338924837562961330205),(655,1080985420899664029),(656,16175079639),(662,14020088513048594620445),(664,131948912115776),(665,14020088513048594522141),(683,257520848090832965900962177053),(684,132505513148480),(686,117655261069376),(693,10330915319998239211528),(695,14362132566),(696,1008928926440464542),(697,140202162692289),(699,314474553079777631738553622560),(702,14093884494344469569567),(704,1531277205324726301),(705,2576175539736011340464121482543136),(708,16980516904),(711,4685981958111276752969),(712,2576168112700238546999185020272672),(725,8855401030164447002676),(731,108203546823956623799140390),(735,12987070831176964505632),(752,279808000370424893023302664236),(760,1148555358832697503),(765,8707908157214960156809),(794,1974465),(817,314473646385412920766404100127),(821,1153027619224346784),(839,14161526950),(848,140753059455189),(868,3791296843711222844304677996411036128646430726),(869,16980386005),(873,1711436585126035516),(874,13024261573393068523607),(875,1148538315798208669),(892,1148557007496159389),(918,14020088513050473570349),(921,990909030104375492),(923,812122821726039217393512292420),(925,14352044320389790793794),(926,279805582297442758076450619465),(928,38387674854290423519100957),(929,3547445),(932,3350797),(936,257518127491198472072242298888),(937,3547417),(939,3350811),(940,2072817),(941,3547421),(943,3252517),(945,3350821),(947,1153061709319733421),(949,314470925933316346884198572070),(956,3252537),(959,2535595865248236584062326535585824),(963,3350847),(968,14093884498193632993367),(980,2576145825245727450618361171550216),(981,3481929),(990,1153061709319749791),(992,2097393),(1011,3514721),(1016,3449191),(1017,3481959),(1019,14093884498193834369118),(1021,4685981958111478079561),(1026,3481969),(1033,124523196739434889154707464),(1034,2576158208878172437911143644332064),(1036,8855391997672062066729),(1066,138549136490620),(1078,1049461873044013268),(1082,17114603735),(1116,1144031963700273247),(1121,12987016787981905887249),(1122,140204713033950),(1124,2576168111189302646921681460396064),(1131,140752522494164),(1151,869283249305419806),(1170,12987016787981905764384),(1172,12987016787981905764417),(1180,2109610786955935926285395390889992),(1198,14093884494344268259387),(1211,119688268305299409180672066),(1221,9408979010353990467614),(1225,1153061709118423233),(1230,1080990367828746281),(1232,14093884498194169839678),(1235,8377269068686498840691419797708870),(1236,3383639),(1238,255044061096568090692025655304),(1239,3416445),(1240,3121505),(1242,2535603292888878138225496202870816),(1243,8855473093258928529472),(1245,12618036865563303231561),(1250,3383679),(1253,2535603292889062664220725840937040),(1254,140204713017564),(1258,141295566454848),(1259,7674566190327676338225),(1262,141304357945408),(1263,141295700901952),(1271,3416405),(1273,128105990062120),(1275,1022576860013929463193333850185),(1277,3449173),(1284,262470492037476332793191841836),(1289,123314603042287727034376258),(1297,3514709),(1300,3383655),(1302,17114661057),(1304,703187724824897537175839735820),(1309,15200680120022714744861),(1313,1157541660923166784),(1317,16040476847),(1319,3449175),(1320,3137879),(1321,117658348593286),(1322,3449161),(1323,2109610787560398836092709978243080),(1324,2109610786955935926285395525107720),(1328,15571017941),(1333,6493907013966452818001),(1334,14020592917858611003452),(1336,2535603292888472296343975930331168),(1337,2535603292888472287334577115463712),(1345,17114661089),(1346,29319919509905216216023072),(1352,3514711),(1358,14020097521899197399100),(1360,2535588435190149223542019976560672),(1361,34155954870293305093595168),(1373,3514697),(1375,106389641527148872540094481),(1391,812122821504678280811744927752),(1398,109964048269365),(1403,14610298737421724516418),(1409,141304357945456),(1410,141295700902000),(1415,1908776),(1416,16980443329),(1421,105563586043937),(1425,128106527326280),(1431,1843401),(1434,12618144960200697258015),(1436,102763306749625409193877524),(1438,15101264065),(1439,108203214782563847118676038),(1441,8597155632980245651604),(1447,12987016787982040104977),(1450,14093884496544566927454),(1458,2097353),(1462,14362591365),(1465,15101255873),(1468,725166955476254736),(1471,1130524467044843668),(1475,140204712665248),(1478,118210385412126),(1479,869283249304879120),(1482,1711436585663029340),(1486,75564874335441879278280861),(1488,140200686010534),(1492,8855473099851636269140),(1494,8855401035659521876039),(1495,17114529985),(1501,140204713033921),(1502,1745097),(1504,125732639166975970152038438),(1508,1153061709118161007),(1510,1153061709319389359),(1519,99135754527527676485877801),(1525,125732639139953822296227878),(1526,2292169806060655839924442538180616),(1528,9372080983420290474079),(1530,2576175539736011340464119670374431),(1540,2576168112700718175857000131002400),(1541,2352999702804366491168061698342932),(1542,1761481),(1544,14093884498194169970782),(1556,60450460408816211336028227),(1559,106389641527148872808988745),(1560,16980312257),(1561,111225344864159682557190192),(1563,2576175539736601708340871393149008),(1565,16174981321),(1572,292183169190877665041144496160),(1573,240188780625143527393370308625),(1576,15089778950056423038980),(1579,108203214796074095909396553),(1580,111225344864159681416372293),(1583,2292184663456931934276724996833312),(1587,20771581045703950444968155034079952928),(1592,2535603287145963963700646479626272),(1597,2089201),(1609,314474552895283167754157989920),(1614,2576175540340953888138649257287712),(1619,131957436235919),(1628,116558701961237),(1633,12618144951954360123423),(1640,1013398437381013534),(1654,123155973701728),(1657,32039854985043498058162180),(1674,1144000075715485717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614022 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187c34c832b0561 0x1a5c031894901b2 0x9425e84d5065a 0x1f8417281a480c7) (w 0x5b634b85bf14e6 0x70a0b7c15904b1 0xcac60582db05ca 0x3dc448854917ea)) (q (w 0xb340b7816d088a 0x12bc4ca86990d5e 0x260c48c89370102 0xcb434b812100c6) (w 0x135425e80250002 0x18c1a482e080c7 0x7b2031c2ef09b2 0xf8440b881d0cfa))) (q (q (w 0x1a5c06c82e70836 0x4862e686990c3e 0xf0c4e2831f09f1 0x7ec364854d0f7e) (w 0xe8402f875082df 0x7ec2a9816e80bf 0x11414186d100be 0x11c35780f71112)) (q (w 0x30dc06c89751256 0x42a0b7c5cd0d2e 0x1abc34b86d1008a 0x1162e680d9008e) (w 0x22240aa8139108d 0x30dc301816f01ee 0xae448885cd0d2e 0xb5c4ba812110ce)))) (q (q (q (w 0xf0459f4047808a 0x27bc3f884890916 0xc5427c88291056 0x11c227884703b6) (w 0x484433804505ae 0x1a642e682b91222 0x25ec06c86970c3e 0x251c4ab897312f2)) (q (w 0x94000806312ea 0xbbc26c84d5097a 0x11d402f8012808b 0x122c33a867d08e6) (w 0x1f843ef89ef1452 0x3644c88925091e 0x4e22586970b9a 0x258c00981590591))) (q (q (w 0x261c4be899712a6 0x12f40128001008a 0x4e15d84d909aa 0x1bb415c8a430449) (w 0x4c3858224808b 0x178430189ca808f 0xdf433c84730b46 0x18e244848b06f6)) (q (w 0xb9403181ab0321 0x27bc4d781410506 0x26dc49289f30fc2 0x25448389131236) (w 0x112c34b80250002 0x2545c640638572 0x11415c806302b2 0x11c25e84d50026))))) (q (q (q (q (w 0x18e04a82fe808f 0x112023c013008e 0x4c26a804701b2 0xae404a890a808b) (w 0xc82022c013008a 0x128c02280950572 0x4e16e82bb0026 0x4a022c2b91225)) (q (w 0x4cc13a40138576 0x5043f0404782fe 0x4e60680128217 0xb9431584450291) (w 0xcac0b68c9305b6 0x2e340ac8bf50a92 0x1a5435780d9059a 0x1624530891b121a))) (q (q (w 0x242c0cc864309a2 0x244c48e8699120e 0x18d448880250c6a 0x31ec00980010a42) (w 0x303415c82bb0026 0x67c013801e8003 0xe8c2a781fe8027 0x330c52887f6803f)) (q (w 0x9e26184710aa2 0x2aec3ff8c590e6d 0x48622387f51452 0x7dc1e184470149) (w 0xa22052c6af1412 0x4ce1af81ad06b2 0x143c20e89b1185d 0x8540d6824a8273)))) (q (q (q (w 0x188412e4155844e 0x5b632c86570042 0x82a0b7c77f18cd 0x6b41304179973a) (w 0x1f820bfc36506ce 0x112c2bc873d0436 0xfc1c78466831b 0x80c04281a3053e)) (q (w 0x1fec4cc403f8342 0x25bc4ca8333130a 0x143c5394085804a 0x23220d1c69505ce) (w 0x219443788690a82 0x74c04286af0346 0x69625e80250002 0x21a443987fb10c1))) (q (q (w 0x1fec42041c390de 0x21344248851108e 0x143c5f641ed908a 0x21cc033839d0b9a) (w 0x261c4cb895312e2 0x41438085034a 0x69625e8151004a 0x25cc4b280670411)) (q (w 0x6944bc894712fa 0x940f68189097a 0x4e44a241898002 0x4e64b6897110ca) (w 0x246448987fb1215 0x7ee01282b9034b 0x404582870942 0x80e071891083ff)))))) (q (q (q (q (q (w 0x4dc2a8888902ee 0x251c4be89730413 0x404581ff12f2 0x7fe0c484bd004a) (w 0x261c4cb818d12a5 0x70c173850f08de 0x1a5401280010272 0x251422581a2831b)) (q (w 0x1504357896d10ca 0x854103891c842b 0x63445c81770e56 0x12f40a88001010a) (w 0x25920ffc1ff0312 0x251c4be89730412 0x12f40c481ff12f2 0x30c40c4c0250002))) (q (q (w 0x247415e82dc83ff 0x22c0c481ff03f6 0x30c410141ff8002 0x624000808b03fe) (w 0x25bc10a813883ff 0x91c4ca413992e2 0x4e40128541031a 0x1a416e418d8002)) (q (w 0xe742e6850f17da 0x261c4cb89531332 0x409c81c3031a 0x13444a24207804a) (w 0x41038209898e 0x113c0338812840f 0x940bb81ed13ee 0x2224101839d0b9a)))) (q (q (q (w 0x8144b2858f0aa2 0x25e44a3897d12e6 0x40c481ff040e 0x2a8a0c4c151004a) (w 0xaec0bf41ff9172 0xa1c0fd417f865e 0x5fa0fdc0010116 0x7fc250817f8e42)) (q (w 0x261c4cb895302c6 0x62401281c303f6 0x80a0fdc0010116 0x163c2a8888902fe) (w 0x944b9894712f2 0x7ec000808b12fa 0x58c09c417f8312 0x94209cc20910ca))) (q (q (w 0x24940c4cbed0cee 0xe7422585cd0a32 0x254c34a82e70a1e 0x2144c3893f132e) (w 0x70c1048207031a 0x94000817f0272 0x409c81c302c6 0x40a09cc17f004a)) (q (w 0x4c14e828b038a 0x2bdc3b182bb0f42 0x1cb428a81f50e76 0x1df43d286d10d9e) (w 0x3444fb88170e9a 0x1abc34a839d0b9a 0x45c2c7854f0a96 0x25d4102892b05ce))))) (q (q (q (q (w 0x33b2009c02512e6 0x4043d083c9003a 0x1e9436885150e76 0x222400989f7102e) (w 0x15442a5854f022e 0xe7434a82e70d5e 0x219c13b85cd0b1e 0x24ac102897512ca)) (q (w 0x25e44a3897d12e6 0x94000817f0272 0x4060d2891c8027 0x18742e582d31399) (w 0x138c29b86a3069a 0x2ebc4c982d51776 0x4e610486b90e16 0x262a022c0250089))) (q (q (w 0x5fe29b85430f7a 0x1c2c0bf85570449 0x2dc41a418d873a 0x2fb4127825f00b6) (w 0x13f40c2842d18be 0x1ef408d861d0872 0x14dc2a188c50492 0x2a8c22586b90e16)) (q (w 0x1141ce85cd031a 0x824045844b0272 0x29aa022c0130002 0x24c54281830096) (w 0x27340a18b6d01f6 0xd34653823f052a 0x5fc0588b87179a 0x264c19882d51776)))) (q (q (q (w 0x1c2c04580250692 0x2eb44af82ff0d72 0x4c01280451306 0x4104808b021e) (w 0x1094124404582c6 0x2a8c4d385370fbe 0x17341ce86b90e16 0x94434886f0237)) (q (w 0x214a0a1c0010116 0x50c58d81590612 0x41048013008a 0x3ec0498034808b) (w 0xbc414a89cd16da 0x2f341a68ca7047e 0x2eec21d81d30162 0x9409c833105aa))) (q (q (w 0x250c0b18aed0e16 0x4c022894f10c2 0xd6000808b021e 0x2444022c2bb0129) (w 0x22c01a809381c6 0xce201ac0130002 0x13140b180290312 0x143c2e6839d0896)) (q (w 0xf0c2f082328163 0x181c514880518ae 0x19cc33b86b10d66 0x2a840af87df0fca) (w 0xb9c287857f0346 0x8242e681630d2a 0x249c4b3896f0896 0x3ee012800112da))))))) (q (q (q (q (q (q (w 0xaec09cc0410449 0x241c05841438572 0x50c02282b91236 0xaec03140b18dda) (w 0xd407d80130162 0x2c615c885c80c7 0x1160098063008a 0x1ab40bb81d30345)) (q (w 0x2bb41a185f10652 0x58c29b85431106 0x2514104816302de 0x143c17386950002) (w 0x4c022895110c2 0x24c4b24035806a 0x4e01a80130002 0xa2c03f820f0539))) (q (q (w 0x1d5c3a481110006 0xa40b2827f1426 0x143c173869502c6 0xb0c2758549045e) (w 0x28c408f87f709f2 0x1d0c3ad89c50fce 0x107441188171042 0x25a4493896d12e2)) (q (w 0xb9c0b1802512ce 0x4045896f0a1e 0x40f9890e8007 0x427a80030572) (w 0x2c444b040038026 0xd60e481d5121a 0x11615c80330576 0x18e1998baf1235)))) (q (q (q (w 0x11600180450025 0x284c011820f18a1 0xf3422e84510892 0x12fc06d84310702) (w 0x8e28782e70d2a 0xb2a03fca430d45 0x19dc325864706da 0x14cc24880230ce6)) (q (w 0x288c3f78821172a 0x1a5405d84310282 0x131c068850f05ce 0x7240ea807e8047) (w 0x14c401182bb00ff 0x131c2c183bf004a 0xae4173850f0d2a 0x58c02280030026))) (q (q (w 0x8e26f8c308007 0x116019887110c6 0x8b42bb809510e5 0x114012886903aa) (w 0x21bc15c885d0576 0xc00088650026 0xd840ce81748127 0x9cc11688631972)) (q (w 0xaec0e481d5037e 0x214c4198045065e 0x544263815902d6 0xc43280931636) (w 0x255a001c0130002 0x8e01982770046 0x45c022c09512f9 0xb9c15d81d512ae))))) (q (q (q (q (w 0x219c07189110046 0x4009800312ca 0x40c9890e8007 0x9dc36580148027) (w 0xb72011c5750066 0x1c54112409389ba 0x243408b80d1923a 0x8c17381350126)) (q (w 0xae400180650026 0x8e27082dc8027 0x36e4ac8145130d 0xc05882bb0269) (w 0x22c4b740038026 0xabc36a83628027 0xbe42a0888b0266 0x1be4390898702aa))) (q (q (w 0x112c26383030a5e 0x25cc4a489851226 0x23fa045c013004a 0x14bc17c858f0aa2) (w 0x1fec13b89d50606 0x74c46440b18026 0x1b9c0a8817b0d5a 0xc0c297872105f2)) (q (w 0x251c4a884c70a82 0x7fa058c0130162 0x14bc17c815502a2 0x26644ef89530606) (w 0x22c00980b112fa 0x2c408089108163 0x2f22058c013004a 0x1ffc43e8651064e)))) (q (q (q (w 0x112c08d89a702b2 0x180c35c839d098a 0x26dc29789cd0ece 0x254488890b1236) (w 0x9404580b113ba 0xd400080130006 0x22e00080130066 0x5641aa80351285)) (q (w 0x24343908155110a 0x22c4b0807b12ae 0x4c0198003004a 0x6f201ac2bb0002) (w 0x24644ca895f0a5e 0x4c0198003006a 0x94c02440358002 0x3ac0eb81810e0e))) (q (q (w 0x1b5c1878279064e 0x103c24f407b82e2 0xa7c074800f046e 0x1ec04380b90342) (w 0x1b5c09f86870d82 0x94c126400f82e2 0x82c0eb81810092 0x25c0b88327022a)) (q (w 0x452024c171034e 0xfc14b407b815a 0x1a2c1ff403f8106 0x137c1c383e90e66) (w 0xd615c8034810f 0xc92045c4e305b9 0x5204bc0350d96 0x25c01a83250572)))))) (q (q (q (q (q (w 0x5600080130066 0x180c2d181ab00a9 0xd627e8493186e 0x6ac1c9802f031d) (w 0xd402a802f81ca 0x198c44382dd161e 0x1a5436380030d5e 0x944b385cd002a)) (q (w 0xd8a01ac44b0002 0x292c5d0824b03ba 0xcc44c987070d12 0xd404a8970812f) (w 0x44878209128a 0xd6000896503aa 0x3c4056c0f5006d 0x1cb409582568163))) (q (q (w 0x1f843ef89af138a 0x5640c382af00a6 0x131c357869b0d2a 0x140414140538a82) (w 0x4ac4d081f7000a 0x26a44e2872d01ae 0x295c3f087df135e 0x5ac0338abf02d2)) (q (w 0x131c357869b0d2a 0x1622580530a82 0x6fc015828f02c1 0x13f432289b48057) (w 0x172c4e2802f1822 0x5ac55f80050fbe 0x2c400e802b03da 0x112c029888b01e2)))) (q (q (q (w 0x244c4a484c70a82 0x4497897f12e6 0x1a543638003004a 0x1abc01a869b0dda) (w 0x16c0084005802a 0x32c0db8103161e 0x26c33e83eb0b5e 0x220c25482b702b2)) (q (w 0x9943f88c290d36 0x1abc41489af0062 0x131c41787e70a82 0x20c43a9882b149e) (w 0x1fec4a5861f0f22 0xac05840318d2a 0xb5c05f402b81e2 0xabc27e864b0d9e))) (q (q (w 0x220c018815902b6 0x2d3c42081bf0056 0x20a441789af0fce 0x150408087fb0f22) (w 0x1bb434a8025098e 0x972018c61f0d5e 0x1cdc328802101ae 0x17341ce861f0d5e)) (q (w 0x205c09b854f0a96 0x7b422787ff0f4a 0x1544444802b13ee 0x24444a381370b9a) (w 0xc4495820512ea 0xc0128001000a 0xd437684850d2a 0x92a002c1d5002a))))) (q (q (q (q (w 0x1c5c0aa4021866a 0x14e4a988830063 0x3ac0898221061d 0x1b04035828f046e) (w 0xa5a007c13f001e 0x3ac163820b00f6 0x1240eb81a1046e 0xba008c6d70022)) (q (w 0x19c52c84fd161e 0xac05881ed02d6 0x9400081730652 0xbe00a86c70006) (w 0x22e438b80970d45 0xc8c1ce85cd005e 0x1409c800100a6 0x150c29b84c70006))) (q (q (w 0xb142f0402f806a 0x1d44272829b0532 0xf2c52a87a502d6 0x1cb41ce84c700ce) (w 0x11e40be81f1021a 0x26a451487870eae 0x1e9c3d283eb135e 0x19c52c83cb0a16)) (q (w 0x54001811d02d6 0x16e1ce8343098e 0x7040f48237007d 0x1a7c24d403f851e) (w 0x1a3c0248011046e 0xd0c012800f007e 0x3e078828f0dae 0x45410581250301)))) (q (q (q (w 0x147c04f821f029e 0x20f45bc828f001e 0x21f41a180f100b6 0x245408089b71216) (w 0x474012802f120e 0x5400281390d8e 0x14fc29c85370006 0x242a008c0350a86)) (q (w 0x150c008844b00a6 0x4600280350006 0x55438b802b03d9 0x1c5c07e402f804a) (w 0x5ac0178895106a 0x440008aa302b2 0xc01a80050272 0xbc04a8952805f))) (q (q (w 0x5341d4402f800a 0x3c0b6856d049e 0x30bc27e850b0a02 0x26a43d588050fbe) (w 0x245424286c70fa2 0xa3c4858025136e 0x21f441e84a701e2 0x2a8c0a8815902d6)) (q (w 0xbc080890b073a 0x4461484c7004a 0x5401a80050272 0x841b3400f8006) (w 0x5ec0df871706d2 0x112c0e9890b12a6 0x3e0028003001e 0x46039806f006d)))))))) (q (q (q (q (q (q (q (w 0xf9421483ab0a3d 0xe1c06f8011010e 0x8626f81c9004a 0x543638001001e) (w 0x114488400f8006 0x1615c8005001e 0x15044488031132d 0x2d415a400f8a86)) (q (w 0x13412581bb0132 0x268430e831503b6 0x5ec0df882f1822 0x129c21d81d31522) (w 0x265c263869d150a 0x3c0128983012a 0xac426400f9232 0x3c0ac816b1122))) (q (q (w 0xc5d682b91232 0x25b40128983002a 0x8400289790002 0x5436380030002) (w 0x3e04980058576 0x1600780650009 0xaec00280010115 0x15400e8312801f)) (q (w 0x151429d89af0d9a 0x230c1cc848f0fc2 0x7f4422816b08a2 0x187c1958887065e) (w 0x13341df86990d5e 0x28b44b8401d8a0e 0x1a5400181c9003a 0x3640128967002a)))) (q (q (q (w 0xaec000800512aa 0x3c0008965121e 0x3f43f0805c803b 0x2ec02089ef02aa) (w 0xc144ac8913027a 0xb8a010c4c7004a 0x6fc03a81fd04c6 0x20bc3f38b4f1086)) (q (w 0x131c357854116aa 0x840e4890d00fe 0x7f4428402b8d8e 0xd9c0df8834805f) (w 0x2e3c017871702aa 0x6c2017c1c90646 0xe5c1c581ab00c2 0x3d407884ab006e))) (q (q (w 0x21f441e81c900ea 0x26a43f088c3005e 0x141c09687bf13de 0xac238813d0176) (w 0x1b1c00180210d3a 0x131c00a800f000a 0x5e2010c2bb003a 0x1a340d6835b0336)) (q (w 0x55417582930d0a 0x9c444832f19da 0x1a8a015c02512e6 0xaec0e4802b086e) (w 0x7401089571222 0x3c00280150006 0x36425c400f8572 0x944c186950a62))))) (q (q (q (q (w 0xb7c4af800112da 0x1400a86c712f2 0xa007c2b9001e 0x760078729008e) (w 0x210c40c87a912c5 0x132403480fd00b2 0x1ca40128959073a 0x840f289428043)) (q (w 0x44aa890d003a 0x1600780050006 0x243c00ec729008d 0x8600780030002) (w 0xae012801d1225 0x1c1c344842b07a5 0x15841f983430b16 0x292017c0250e2a))) (q (q (w 0x19fc19b829d05b6 0x1fcc417808d09f2 0x67c4dd87d11522 0xeec3af872d06fe) (w 0x27dc4bb88170efa 0xbc48e86af003e 0x11c434a8cd110fa 0x13041ce85cd0d3a)) (q (w 0x13f400e890701b2 0x9c068401f8a06 0x2a0c4fb891c805f 0x17340cb8b0f0f7e) (w 0x7a018c0d90982 0x740178031122a 0x3c00280210056 0x242a002c003002a)))) (q (q (q (w 0x3c0018005003a 0x14011800e800b 0x14032800e800b 0x19400e40058572) (w 0x3c00182b91232 0xf3c0444003800a 0x1562002c0710106 0x615c80030002)) (q (w 0x3e38e87271235 0x3c00ac1990d45 0x54001400f8006 0x3d40028036802b) (w 0x2174078883d16f2 0x1407280ac800b 0x312a002c85d01e2 0xe742a084c702d6))) (q (q (w 0x29b200ec0251226 0x1874160866705ca 0x20bc3c8804f0afa 0x10ec22289af0fbe) (w 0x2a143e689a91522 0x74443e8159166a 0xe7400e883d000a 0x241c34a80030332)) (q (w 0x94489869d122a 0x24742a086af078e 0x164888001098e 0x24340028c3b1215) (w 0xc00a87130e4e 0x18d40014005801e 0x3c350890c801f 0xc0cc80050e4a)))))) (q (q (q (q (q (w 0xbd40558910800b 0x1c4c3928727123a 0x1408780d9044a 0x812000c0010006) (w 0xae40004003898e 0x14e41da40018576 0x3e3928224800b 0x1944329843b13ad)) (q (w 0x194c21f8122802b 0x3cc057401d8ca2 0x642010c039003f 0xae00084350366) (w 0x8f400681c10261 0x2c3c278828d09ae 0x904006402f8002 0x135c11e85ab04d6))) (q (q (w 0x458784f1051a 0x6545a186a68063 0x16ac42a808507be 0x6bc27984770322) (w 0xaf448d828d0c6a 0x413b86ed005e 0xfe43d28ade806b 0x14dc0db8069073a)) (q (w 0xad40098063098e 0xa342b980070122 0x173c48d89df0502 0x31ec4ca802f057a) (w 0x9dc4c280351332 0x2442017c001004a 0xd140184035834a 0xbc1158b0f0eb2)))) (q (q (q (w 0x401040318002 0x1d645de80348043 0x8400986cb004a 0xe60178031057a) (w 0x10cc0d783b70b55 0xfe00080cf0c6a 0xe601780210072 0x116000831d1239)) (q (w 0xaf40108039007e 0x1672010c02f0062 0xa44070402f882e 0x12c0f340318002) (w 0x13cc05740398382 0x4146886501e6 0x12601c8036808f 0x58c1ce85410189))) (q (q (w 0x150451d404b8a1e 0x13c40188048809b 0x2c3c000828d09e6 0x12600f89448063) (w 0xd0c0788477006d 0x1ab4638404f8002 0x220c1a985430616 0xe7c16b80f112a6)) (q (w 0xab401b81cd048a 0x16ac15a81630a1e 0x8040d7886108ee 0x2524298890b0d3a) (w 0xa3427980250042 0x2ef426384a30062 0xaf401840538002 0x24407f849e80b3))))) (q (q (q (q (w 0x24e44b8837b0e2e 0x221c034847f02b6 0x124104844b006e 0x16ac02a81630a1e) (w 0x2ef44ce896d08ee 0x18d40d78007008e 0x1b1c48789670402 0x7c03280250042)) (q (w 0x164018828d09e6 0x4a424f40478002 0x90c23f80b3016e 0xad41368079006e) (w 0x73c21d883d08ee 0x1f7c4178bdf0602 0x26a4548837b0f56 0xb4425389ad0fa2))) (q (q (w 0x12c42e80e708fa 0xe74034869d0a82 0xd3c489891d0ba2 0x190c61d863518f6) (w 0x13cc00f80250042 0x131c02c8031051a 0x2dfa024c001008e 0x16642b886bf0a6a)) (q (w 0x1c5c02dc09106a6 0x265c078805d945a 0xdc0e683df048a 0x11dc2d582b50096) (w 0x8040d7800710de 0x8436389831232 0xa34279801f00ca 0x1240298025098e)))) (q (q (q (w 0x4018804700b2 0x13c217887c8097 0x18e01289130202 0x58c287821d02dd) (w 0x2a40e188b90d36 0x3c416b805d098e 0x73415683df048a 0x11dc2d582b5006e)) (q (w 0x18c10081af000e 0x1245de80530096 0x843638485008e 0x13cc00f8065004a) (w 0x402c8031051a 0x1262a8858e808f 0x25f421b805b1459 0xf7c12288890092))) (q (q (w 0xad46768947039a 0x2ef44bc84770b56 0x80431a81af000e 0x11c4b989651222) (w 0x13cc032801f00b2 0x1b1c012828d0062 0xba00fc0010042 0x13c40d482170432)) (q (w 0xba40a040218002 0x58c284874f0372 0x20541cc402f8d26 0x19840d440318c3e) (w 0x4179827a808f 0xf6c0e584f68093 0x12e00084f100de 0xe6c1bf80c90085))))))) (q (q (q (q (q (q (w 0x27bc3498bed1272 0x141c2bf87e1135e 0x8ec10540438896 0x12c0d4802103ce) (w 0x12600084f10092 0x29ca025c0330025 0x14e225892503d6 0x242c49280d30215)) (q (w 0x1a4c2668b1b10ba 0x6417a40598a0e 0x4153401989fa 0x17600082be80b7) (w 0x8e2031c0010519 0x41db406b8002 0x1c600080cc80df 0x104a039c00104d5))) (q (q (w 0x421a40758002 0x1ee000844280f3 0x125203fc00108ed 0x427640838002) (w 0x21e00081ae810b 0x372028c00100a1 0x400340898002 0x23600082fa800f)) (q (w 0x15aa049c0010395 0x427840958002 0x26600085aa812f 0x2a00dc0010035) (w 0x40da400b8002 0x27e00084d68137 0xf2052c0010479 0x4097403d8002)))) (q (q (q (w 0x6000827c8153 0x250a056c01f0115 0x32011c01f0046 0x2be0cc80730376) (w 0x18c00f895f12c2 0x1d02058c09f012e 0x2fc418d815d0cda 0x51c34c80f70036)) (q (w 0x1ac4bd898510e2 0x2c0c58281bb00e6 0x2c3c35184bd001a 0x18c00f82ed05ba) (w 0x2c404f8097004a 0xaa200dc0b10096 0x12f44b1822d05b2 0xbb416e8c7b12ae))) (q (q (w 0x474012801f12b2 0x25c0cc803900a2 0x59c62440b1814a 0x255c4b1822d0a82) (w 0xb740078c7b097a 0x47405889550d3a 0x25640cc803900a2 0x25c012801f12be)) (q (w 0x2c600d800b014a 0xf2059c4bd05b9 0x3b401d802d008e 0x6ec03586a301e6) (w 0x18c00f8199001a 0xf6052809f012e 0x41457b81c50129 0x10f408f889109d6))))) (q (q (q (q (w 0xa41d780f70232 0x1d3c3f0894f0eb6 0x504606886f078a 0x25e449b809305be) (w 0xb5c04b801f007a 0x2c05280c7013e 0x6c05886930d8e 0x2cc251818b01f2)) (q (w 0x1334102402985da 0x160403e8cf2807b 0x207420389fb08a6 0x2a7420f853b079a) (w 0x29c40c5892710ca 0xb5c060850714e6 0x2c05280c7013e 0x1abc01480b10d26))) (q (q (w 0x28c4b240478036 0xf405280c7008e 0x6ec03580ad077e 0x6c0588029001a) (w 0x27c0cc8063012e 0x1f6109814a808f 0x1b441084070da6 0xf343f08a230a7e)) (q (w 0x504155800501de 0x25f44b882a510e6 0x6ec0358047127e 0x7c0cc8c7b001a) (w 0x27c16b809700c6 0x1a4c00580a5018e 0x2c401e80290036 0xf34202807c808f)))) (q (q (q (w 0x1b4410886f0da6 0x1f8451180490a7e 0xb7458780ad01de 0xb7c0a082ab000a) (w 0x11c4bc893712da 0x27c16b801f007a 0x1b1c00580a5018e 0xa400d80b10d26)) (q (w 0x20c0448036800b 0x21ba023c0a500c6 0x265c04984710142 0x3c541803912da) (w 0xa400280b3161e 0x31c04b801b0162 0x6ec0f14005814a 0x66400dc1c700e2))) (q (q (w 0x25c00f895f121a 0x246a014c005013e 0x18c0548919015e 0x126002809f012e) (w 0x31ec48e8bf51719 0xb5c01e89111636 0x217428989190d26 0x27c05480f9008e)) (q (w 0xbb40148049000a 0x31ec060891c8093 0x6c48789111636 0x25c0cc8039008e) (w 0x1405280c7013e 0x246200dc0490052 0x3c002801b0136 0x3c0548918801f)))))) (q (q (q (q (q (w 0x48a002c09f000a 0x178461985b10736 0x1b4c08481070c0a 0x28a4402811f096e) (w 0x1f94442875b135e 0x3dc3f587e10fbe 0x1cc4b081470546 0x17340db81bb0b1a)) (q (w 0x30341a3800d04ce 0x1444ab82dd161e 0x18c00f892312b2 0x27c16b8097004a) (w 0x2c00280a5018e 0x3e402384a30316 0x6e016826e801f 0xdac2d186030419))) (q (q (w 0x1604084810506f6 0x1d6c4f78805023e 0x17c3f587e10fca 0x142422585cd1252) (w 0xccc4c28871002e 0x31c16b802504ee 0x128c0c5800b014a 0x12f400780f9008e)) (q (w 0x340dd807305ba 0x2c3c04f8063012e 0x48c1a84017800a 0x47c0f781070276) (w 0x110448f88611106 0x1d6c03683af124a 0xec41e287990fc2 0xa634985070282)))) (q (q (q (w 0x26bc59c86790a59 0x180c00a404993de 0x168c30e8ca7108e 0xec016870900ce) (w 0x64415984b3012a 0xf143a980491002 0x25cc4a385130b9a 0x61400b802910ce)) (q (w 0x1a14039872b01ee 0x12f400682670376 0xb7458786a3181a 0x94031801f001e) (w 0x31c04f82d7012e 0xd240028643014a 0x11c251818b0016 0x121c137400b81f2))) (q (q (w 0x18c00f81bb056a 0x3e052809f012e 0x1ca005c2ed0015 0x17ea00ac09f001e) (w 0x27c04b80210446 0xfb41de8060802f 0x6a401d82850362 0x95424380990043)) (q (w 0x22c1f3872b002e 0x1ac16e8b0f0d46 0x27c0528097001e 0x2c1a480050c86) (w 0x3e00f8015004a 0xc5c09083c30039 0x1ffc2a7854b0632 0x163430f82310b6e))))) (q (q (q (q (w 0xe744fb858f036e 0x3413389630b9a 0x2cbc5418023097a 0x258400782dd161e) (w 0x25644aa869d002a 0x18c00f895b1246 0x29404f8097004a 0x12a007c00b000a)) (q (w 0x8200ac00f0016 0x95405e80990022 0x9439580ad002e 0xd240028643014a) (w 0xb7400a86c70016 0x340dd80390d46 0x18c04f8097161e 0x1242e68bc08023))) (q (q (w 0x21944a2861f0d32 0x1dac430401792e2 0x2faa00ec471028a 0x254c02485cd073a) (w 0x5c34e801d10e6 0x15bc06d8868802f 0x2a0c133858d002e 0x11c0db8011165e)) (q (w 0x2c3c25e8039001a 0x2c007801505ba 0x25c0128063003e 0x1405280c7013e) (w 0xad400d81908017 0x2442006c0630376 0x246c1768c0d00b2 0x11c486800d00e6)))) (q (q (q (w 0x25c00f80f90152 0x190c04f82d7014a 0xc42006c00b000a 0x2c04b801f00f2) (w 0x121c0f0400f801a 0x243403881ad0376 0x29404f8097003e 0x1de402e40118016)) (q (w 0x26a4410825b0186 0x217404e87bf1446 0x243c023869d08e2 0xe448389151226) (w 0xb7458780a9097a 0x3400781df0022 0x27c16b80050016 0x16012801f012e))) (q (q (w 0x2e03180750321 0x81435384cb1645 0xbf4102400d897a 0x16a007cc0d003e) (w 0x141c53880c705ae 0x1abc03185410182 0x20c0fc40118066 0x13c1a1800900de)) (q (w 0x5615e80048013 0x5e00f80f712a9 0x84411a80570291 0x16444e28a5512ba) (w 0x1f8c5fa8c9d1926 0xf440ac85490fbe 0x244400686930d5e 0x1d64290891b05ee))))))))) (q (q (q (q (q (q (w 0x174400f890d1232 0x1a640028c0d1216 0x3601280151226 0x3274252840b00ed) (w 0x112c034815914ae 0x7c48684cb0a92 0x14606890b0ba2 0x244c006861f0d32)) (q (w 0x2442006c025002a 0x14487800d00ca 0x544878b8d002a 0xe6c1a587e0801b) (w 0x31c52c857f00be 0x21f4225806902b2 0x244400789190016 0x31ec07b80190d26))) (q (q (w 0x11448e891b10ea 0x303448585d1001a 0x7c4868005121e 0x9400a8913122a) (w 0x1c9409689108017 0x94489869d0f82 0x21f400f890d0016 0x9c48c400d802a)) (q (w 0x94489887d001a 0x54486800b0066 0x20c01b400d803e 0x4458d80f501e2) (w 0x1c943538911097a 0x1a4c03187c10bc6 0x54486800b0066 0x2d92006c00d003e)))) (q (q (q (w 0x43c01280350e56 0x7c00a890d0016 0x14032800d0dda 0x244417b830a801b) (w 0x7c4868471021e 0x94489800b0d3a 0x3e0028065002a 0x2474007800910f9)) (q (w 0x2434005810f001a 0x140128063003e 0xbc4374009802a 0x56404189950206) (w 0x6440158069099e 0x20449b897902ae 0x7c4af896d1122 0x2431a800500c6))) (q (q (w 0x51c0ad89608017 0x303401582fd02b2 0x25644aa888512ae 0x2c0008025003e) (w 0x24043807f0c6a 0x51c34c8030801b 0x9c45f88985018e 0x644015807504ee)) (q (w 0x94031801f0026 0x18d400580010dda 0xf4004808700fe 0x51c5fa400f801a) (w 0xf12008c6c702b2 0x144c03481030ea6 0x44433894702a6 0x1bc03a82d7018e))))) (q (q (q (q (w 0x18c00f8c0d0322 0xf40048635000a 0x56464e40138d26 0x259434c861f1172) (w 0x1bb4012801312ce 0x21c03f86350002 0x3c006803d0012 0xb5c02940138016)) (q (w 0x1a640b1888300de 0x214c0478c0d0322 0x221c445887f1112 0xf400786930026) (w 0x7c0058001001a 0xad40e682290c6a 0x1fc002802500c6 0x140328009010e))) (q (q (w 0x12f459e803c8017 0x27ec2d7867d0916 0x1b4440b881d1452 0xb5c43280c70a26) (w 0x173c30f86930d5e 0x1bc04180750d32 0x1544b3804b12da 0x9400580f7002e)) (q (w 0xad40db8635000a 0x2e0318009010e 0x142ae80a7132d 0x2c0048635002a) (w 0x25540538962801b 0x2c0048005003e 0x56402f8042801f 0x34544cc80690896)))) (q (q (q (w 0x24fc44a897d10e6 0xac4a9899d130e 0x7341148c0d014e 0x140128063056a) (w 0x34000800b0316 0x24043807f0c6a 0x2eba006c00f007a 0x3e4b88a2d10da)) (q (w 0x2c004801f001a 0x2442c2866a801b 0x2dcc59e872912e2 0x18c15a81cd000e) (w 0x21c03f8005004a 0x3a009c00b0012 0x2c009800d01ee 0x3022005c009003e))) (q (q (w 0xa840018159028e 0x944428ba912ae 0x77c357869b0c6a 0x1ec046801f007e) (w 0x1fc00584a314a6 0x25e2006c009010e 0xb5c31a88910022 0x1fc529807b011a)) (q (w 0x3434984c3010e 0x128c004803f03be 0x21a2007c01f0016 0x3c08b808506ae) (w 0xfc0ef8025001a 0x1ec04682d7003e 0x1fc00584a314a6 0x140328009010e)))))) (q (q (q (q (w 0x25e416f80aa801b 0xfc31a801f12be 0x1d4063800b0946 0x1fc00680f1006e) (w 0x3e0318009010e 0x255c43180d50099 0xdc041802512b2 0x21c03f800d01e2)) (q (w 0xfc0ef800f00c6 0xc00f84a30012 0x9a443340118016 0x3c0018011022e) (w 0x2c251803f03be 0x1bc16b8083003e 0x3c401b8075018e 0x24043807f001a))) (q (q (w 0x1ca40ec400380c6 0x8ec003800d0006 0x9403182b5039a 0x24043807f000a) (w 0xb7c34984b88007 0x2044c1897902ae 0x77c31a802512be 0x2c2518009007e)) (q (w 0x7c46b4007803e 0xc1a006c00b0946 0x1f84410806f05ae 0x22544f78a23024e) (w 0x44398d150916 0x11c4349869d0616 0x10425f84ad127e 0x3421b87171486)))) (q (w 0x8a431a8015000e 0x9403182b5039a 0x77c043807f000a 0x2c2518009007e) (w 0x140328003003e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h28 h64 h75 h76 h91 h114 h123 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1065 85),(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z271 u5 5),Z3968,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1230,(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨⟨(R u28 (R u12 Z582 12) 28),Z4046,(R u28 (R u12 Z582 12) 28),(R u28 (R u12 Z582 12) 28)⟩,Z1541,Z2332,(R Z3258 u123 123)⟩,⟨⟨Z823,Z4149,Z823,Z823⟩,(R Z1735 u50 50),Z2462,Z3566⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1110 85),(R u37 Z1961 37),Z2812⟩,⟨⟨Z336,Z3988,Z336,Z336⟩,Z1320,(R Z2169 u122 122),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z697,Z4080,Z697,Z697⟩,(R Z1574 u27 27),Z2365,(R u124 Z3303 124)⟩,⟨Z920,Z1775,(R (R u114 Z2592 114) u122 122),Z3632⟩⟩,⟨⟨⟨Z88,Z3906,Z88,Z88⟩,(R u85 Z1166 85),Z2019,Z2856⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4007,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u21 Z1449 21),Z2225,(R u121 Z3144 121)⟩,⟨⟨(R u75 Z756 75),Z4102,(R u75 Z756 75),(R u75 Z756 75)⟩,(R u91 Z1597 91),Z2388,Z3337⟩,⟨(R u91 Z970 91),Z1819,(R Z2641 u123 123),Z3708⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3949,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1203,Z2053,Z2900⟩,⟨⟨Z495,Z4027,Z495,Z495⟩,Z1515,(R u124 Z2266 124),Z3200⟩,⟨⟨(R u12 Z789 12),Z4122,(R u12 Z789 12),(R u12 Z789 12)⟩,(R Z1653 u92 92),Z2418,Z3495⟩,⟨(R Z1036 u92 92),Z1866,Z2683,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1073 85),(R u37 Z1910 37),(R Z2776 u50 50)⟩,⟨⟨Z288,Z3972,Z288,Z288⟩,(R u57 Z1242 57),Z2139,(R u121 Z2941 121)⟩,⟨⟨Z622,Z4066,Z622,Z622⟩,Z1545,Z2342,(R Z3263 u123 123)⟩,⟨⟨(R Z829 u76 76),Z4154,(R Z829 u76 76),(R Z829 u76 76)⟩,Z1753,Z2483,Z3593⟩⟩,⟨⟨⟨Z61,Z3882,Z61,Z61⟩,Z1129,(R u101 Z1985 101),Z2823⟩,⟨⟨Z360,Z3993,Z360,Z360⟩,(R (R Z1338 u92 92) u122 122),(R Z2193 u11 11),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z712,Z4084,Z712,Z712⟩,Z1582,Z2371,(R u124 Z3309 124)⟩,⟨(R u114 Z924 114),Z1797,Z2604,Z3654⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3911,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1170 85),Z2025,Z2865⟩,⟨⟨(R u12 Z460 12),Z4013,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u85 Z1478 85),(R u12 Z2232 12),Z3176⟩,⟨⟨(R u75 Z763 75),Z4107,(R u75 Z763 75),(R u75 Z763 75)⟩,Z1606,Z2392,Z3380⟩,⟨(R u91 Z980 91),Z1842,(R Z2646 u123 123),Z3715⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3954,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1216,Z2059,Z2911⟩,⟨⟨Z505,Z4032,Z505,Z505⟩,Z1520,(R u37 Z2285 37),(R Z3209 u122 122)⟩,⟨⟨(R u12 Z794 12),Z4127,(R u12 Z794 12),(R u12 Z794 12)⟩,(R Z1658 u92 92),Z2425,Z3508⟩,⟨(R Z1040 u92 92),Z1870,(R u124 (R u114 Z2688 114) 124),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),(R u101 Z1934 101),Z2794⟩,⟨⟨(R Z298 u69 69),Z3977,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1271 121),Z2150,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z644 u5 5),Z4070,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1550,Z2346,Z3294⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4160,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u114 Z1757 114),(R u114 Z2571 114),Z3611⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1140 21),(R u101 Z1995 101),Z2839⟩,⟨⟨Z401,Z3997,Z401,Z401⟩,(R u91 (R u75 Z1381 75) 91),(R u75 Z2200 75),(R u57 Z3111 57)⟩,⟨⟨Z720,Z4090,Z720,Z720⟩,(R u91 Z1586 91),Z2375,Z3321⟩,⟨(R u114 Z928 114),Z1801,Z2617,Z3663⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3917,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1190,Z2031,(R Z2880 u64 64)⟩,⟨⟨(R u12 Z471 12),Z4017,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u85 Z1487 85),(R u12 Z2241 12),(R Z3181 u64 64)⟩,⟨⟨Z777,Z4112,Z777,Z777⟩,(R Z1630 u64 64),Z2401,Z3436⟩,⟨(R u28 Z994 28),Z1847,Z2657,Z3721⟩⟩,⟨⟨⟨Z179,Z3959,Z179,Z179⟩,Z1220,(R u57 Z2067 57),(R u57 Z2917 57)⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4037,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1530,(R u101 Z2307 101),(R Z3233 u64 64)⟩,⟨⟨Z805,Z4132,Z805,Z805⟩,(R u37 (R u1 Z1678 1) 37),Z2430,Z3519⟩,⟨(R u21 Z1050 21),(R u101 Z1891 101),Z2692,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1106 85),(R u101 Z1938 101),(R u114 Z2798 114)⟩,⟨⟨Z332,Z3982,Z332,Z332⟩,(R u28 Z1291 28),(R Z2164 u122 122),(R u57 Z3010 57)⟩,⟨⟨(R Z669 u69 69),Z4075,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1562,Z2354,Z3298⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4167,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1770,(R u114 Z2583 114),Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1154,(R u101 Z2000 101),Z2850⟩,⟨⟨Z405,Z4003,Z405,Z405⟩,(R u28 (R u12 Z1406 12) 28),(R u75 Z2211 75),(R u121 Z3132 121)⟩,⟨⟨Z734,Z4096,Z734,Z734⟩,(R u91 Z1591 91),Z2383,Z3328⟩,⟨(R Z957 u27 27),Z1814,Z2627,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3943,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1197,Z2047,(R Z2885 u64 64)⟩,⟨⟨(R u12 Z475 12),Z4022,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1504,(R u124 Z2255 124),Z3187⟩,⟨⟨(R u12 Z784 12),Z4117,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1646,Z2411,Z3452⟩,⟨Z1012,Z1855,(R u114 Z2677 114),Z3746⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3963,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1225,(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4041,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1537,(R u101 Z2320 101),Z3237⟩,⟨⟨Z813,Z4137,Z813,Z813⟩,(R u101 (R u65 Z1704 65) 101),(R Z2456 u64 64),Z3543⟩,⟨(R u85 Z1060 85),(R u101 Z1896 101),(R u37 (R u21 Z2720 21) 37),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u37 Z1907 37),Z2753⟩,⟨⟨Z284,Z3969,Z284,Z284⟩,Z1231,Z2112,(R u57 Z2929 57)⟩,⟨⟨(R u12 (R Z587 u11 11) 12),Z4048,(R u12 (R Z587 u11 11) 12),(R u12 (R Z587 u11 11) 12)⟩,Z1542,Z2335,(R Z3259 u123 123)⟩,⟨⟨(R Z825 u76 76),Z4150,(R Z825 u76 76),(R Z825 u76 76)⟩,(R Z1737 u50 50),Z2466,Z3569⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1111 85),(R u37 Z1969 37),Z2813⟩,⟨⟨(R Z352 u69 69),Z3989,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1331,Z2170,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z703,Z4081,Z703,Z703⟩,(R Z1576 u27 27),Z2367,Z3306⟩,⟨Z921,Z1782,(R (R u114 Z2593 114) u122 122),Z3635⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3907,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1167 85),Z2020,Z2859⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4008,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u21 Z1461 21),(R u12 Z2227 12),(R u121 Z3150 121)⟩,⟨⟨(R u75 Z757 75),Z4103,(R u75 Z757 75),(R u75 Z757 75)⟩,(R u91 Z1598 91),Z2389,Z3339⟩,⟨(R u91 Z971 91),Z1822,(R Z2642 u123 123),Z3710⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3950,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1213,Z2055,Z2905⟩,⟨⟨Z502,Z4028,Z502,Z502⟩,Z1516,(R Z2271 u76 76),(R Z3205 u122 122)⟩,⟨⟨(R u12 Z790 12),Z4123,(R u12 Z790 12),(R u12 Z790 12)⟩,(R Z1654 u92 92),Z2420,Z3496⟩,⟨(R Z1037 u92 92),Z1867,(R u124 (R u114 Z2684 114) 124),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),(R Z2778 u50 50)⟩,⟨⟨Z290,Z3974,Z290,Z290⟩,(R u57 Z1245 57),Z2140,(R u121 Z2942 121)⟩,⟨⟨(R Z639 u5 5),Z4067,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1546,Z2343,(R u124 Z3291 124)⟩,⟨⟨Z830,Z4155,Z830,Z830⟩,(R u114 Z1754 114),Z2485,Z3598⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1130 21),(R u101 Z1986 101),Z2824⟩,⟨⟨Z365,Z3994,Z365,Z365⟩,(R Z1339 u122 122),(R Z2194 u11 11),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z714,Z4085,Z714,Z714⟩,Z1583,Z2372,Z3314⟩,⟨(R u114 Z925 114),Z1798,Z2607,Z3656⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3913,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1171 85),Z2028,Z2871⟩,⟨⟨(R u12 Z462 12),Z4014,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u85 Z1481 85),Z2234,Z3178⟩,⟨⟨(R u75 Z767 75),Z4108,(R u75 Z767 75),(R u75 Z767 75)⟩,(R u28 Z1607 28),Z2394,Z3390⟩,⟨(R u91 Z982 91),Z1843,Z2647,Z3716⟩⟩,⟨⟨⟨Z173,Z3955,Z173,Z173⟩,Z1217,Z2060,(R u57 Z2914 57)⟩,⟨⟨(R Z506 u76 76),Z4033,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1521,(R u37 Z2291 37),(R Z3210 u122 122)⟩,⟨⟨(R u12 Z795 12),Z4128,(R u12 Z795 12),(R u12 Z795 12)⟩,(R u37 (R u1 Z1666 1) 37),Z2426,Z3509⟩,⟨(R Z1041 u92 92),(R u37 (R Z1888 u5 5) 37),(R u114 Z2689 114),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1086 21),(R u101 Z1935 101),Z2795⟩,⟨⟨(R Z322 u5 5),Z3979,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u121 (R u91 Z1274 91) 121),Z2154,(R u57 Z2952 57)⟩,⟨⟨Z645,Z4072,Z645,Z645⟩,Z1551,Z2348,(R u124 Z3295 124)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4161,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u114 Z1758 114),(R u114 Z2577 114),Z3612⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3896,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1142 21),(R u101 Z1996 101),Z2840⟩,⟨⟨Z402,Z3998,Z402,Z402⟩,(R u91 (R u75 Z1384 75) 91),(R u75 Z2203 75),(R u57 Z3112 57)⟩,⟨⟨Z721,Z4093,Z721,Z721⟩,Z1587,Z2377,Z3322⟩,⟨(R u114 Z929 114),Z1808,Z2618,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3940,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1191,Z2034,(R Z2881 u64 64)⟩,⟨⟨(R u12 Z472 12),Z4019,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u85 Z1488 85),Z2251,(R Z3182 u64 64)⟩,⟨⟨(R u12 Z778 12),Z4113,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1634,Z2402,Z3439⟩,⟨(R u28 Z1004 28),Z1848,Z2666,Z3722⟩⟩,⟨⟨⟨Z183,Z3960,Z183,Z183⟩,Z1221,(R u57 Z2070 57),(R u57 Z2919 57)⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4038,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,Z1532,(R u101 Z2310 101),(R Z3234 u64 64)⟩,⟨⟨Z806,Z4134,Z806,Z806⟩,(R u101 (R u65 Z1692 65) 101),Z2432,Z3521⟩,⟨(R u21 Z1052 21),(R u101 Z1892 101),(R u124 Z2693 124),Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1107 85),(R u101 Z1939 101),Z2803⟩,⟨⟨Z333,Z3983,Z333,Z333⟩,(R u28 Z1300 28),(R Z2166 u122 122),(R u57 Z3011 57)⟩,⟨⟨(R Z670 u69 69),Z4077,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1563,Z2359,Z3300⟩,⟨(R u85 (R u65 Z875 65) 85),Z1771,(R (R u114 Z2588 114) u122 122),Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),Z2011,Z2851⟩,⟨⟨(R u1 Z411 1),Z4004,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u28 (R u12 Z1408 12) 28),(R Z2217 u123 123),(R u121 Z3137 121)⟩,⟨⟨Z740,Z4099,Z740,Z740⟩,(R u91 Z1592 91),Z2385,Z3330⟩,⟨(R u91 Z967 91),Z1815,Z2630,Z3684⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,Z1200,Z2049,Z2887⟩,⟨⟨Z478,Z4023,Z478,Z478⟩,Z1507,(R u124 Z2257 124),Z3188⟩,⟨⟨Z786,Z4118,Z786,Z786⟩,Z1647,Z2414,Z3458⟩,⟨Z1016,Z1859,(R u124 Z2678 124),Z3752⟩⟩,⟨⟨⟨Z247,Z3964,Z247,Z247⟩,Z1226,(R u121 Z2093 121),(R u57 Z2925 57)⟩,⟨⟨(R (R u75 Z560 75) u76 76),Z4043,(R (R u75 Z560 75) u76 76),(R (R u75 Z560 75) u76 76)⟩,Z1538,Z2325,Z3239⟩,⟨⟨Z817,Z4139,Z817,Z817⟩,Z1712,(R Z2458 u64 64),Z3545⟩,⟨(R u85 Z1061 85),(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1068 85),(R u37 Z1908 37),Z2767⟩,⟨⟨Z285,Z3970,Z285,Z285⟩,Z1232,Z2117,(R u121 Z2939 121)⟩,⟨⟨Z619,Z4049,Z619,Z619⟩,Z1543,Z2340,(R Z3260 u123 123)⟩,⟨⟨(R Z826 u76 76),Z4152,(R Z826 u76 76),(R Z826 u76 76)⟩,(R u114 Z1750 114),Z2468,Z3570⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1112 85),(R u37 Z1974 37),Z2814⟩,⟨⟨Z353,Z3990,Z353,Z353⟩,(R (R Z1336 u92 92) u122 122),Z2191,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z706,Z4082,Z706,Z706⟩,(R Z1578 u27 27),Z2368,(R u124 Z3307 124)⟩,⟨(R u114 Z922 114),Z1785,Z2594,Z3652⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3908,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),Z2022,Z2860⟩,⟨⟨(R u65 Z450 65),Z4009,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1470,Z2228,Z3155⟩,⟨⟨(R u75 Z761 75),Z4104,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1599,Z2390,Z3341⟩,⟨Z972,Z1839,(R Z2644 u123 123),Z3712⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3951,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1214,Z2057,Z2906⟩,⟨⟨Z503,Z4029,Z503,Z503⟩,Z1518,(R u37 Z2278 37),(R Z3206 u122 122)⟩,⟨⟨Z792,Z4124,Z792,Z792⟩,(R Z1655 u92 92),Z2421,Z3501⟩,⟨Z1038,Z1868,(R u114 Z2685 114),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1080 21),(R u37 Z1913 37),(R u114 Z2790 114)⟩,⟨⟨Z291,Z3975,Z291,Z291⟩,(R u121 (R u91 Z1265 91) 121),Z2141,(R u121 Z2943 121)⟩,⟨⟨(R Z640 u5 5),Z4068,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1547,Z2344,Z3292⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4158,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u114 Z1755 114),Z2488,Z3608⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1131 21),(R u101 Z1987 101),Z2837⟩,⟨⟨Z382,Z3995,Z382,Z382⟩,(R (R Z1340 u92 92) u122 122),(R Z2195 u11 11),Z3105⟩,⟨⟨Z718,Z4086,Z718,Z718⟩,(R u91 Z1584 91),Z2373,Z3317⟩,⟨Z926,Z1799,Z2615,Z3658⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3914,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1180,Z2029,Z2875⟩,⟨⟨(R u12 Z463 12),Z4015,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u85 Z1482 85),(R u12 Z2236 12),(R Z3179 u64 64)⟩,⟨⟨(R u75 Z768 75),Z4109,(R u75 Z768 75),(R u75 Z768 75)⟩,Z1609,Z2398,Z3432⟩,⟨Z985,Z1844,Z2653,Z3718⟩⟩,⟨⟨⟨Z174,Z3956,Z174,Z174⟩,Z1218,Z2061,(R u57 Z2915 57)⟩,⟨⟨(R Z507 u76 76),Z4035,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1527,Z2299,Z3211⟩,⟨⟨(R u12 Z796 12),Z4129,(R u12 Z796 12),(R u12 Z796 12)⟩,(R u37 (R u1 Z1672 1) 37),Z2428,Z3512⟩,⟨(R u21 Z1045 21),(R u101 Z1889 101),(R u124 Z2690 124),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),(R u101 Z1936 101),(R u114 Z2796 114)⟩,⟨⟨(R Z323 u5 5),Z3980,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 (R u91 Z1277 91) 121),Z2156,(R u57 Z2953 57)⟩,⟨⟨Z647,Z4073,Z647,Z647⟩,Z1553,Z2349,(R u124 Z3296 124)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4163,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1760,(R u114 Z2579 114),Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3897,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),(R u101 Z1997 101),Z2841⟩,⟨⟨Z403,Z3999,Z403,Z403⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u75 Z2205 75),(R u57 Z3117 57)⟩,⟨⟨Z723,Z4094,Z723,Z723⟩,Z1588,Z2379,Z3325⟩,⟨Z930,Z1811,Z2619,Z3666⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3941,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1192,Z2043,(R Z2883 u64 64)⟩,⟨⟨(R u12 Z473 12),Z4020,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1496,(R u124 Z2252 124),Z3183⟩,⟨⟨(R u12 Z782 12),Z4114,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1636,Z2404,Z3447⟩,⟨(R u28 Z1006 28),Z1853,(R u114 Z2674 114),Z3724⟩⟩,⟨⟨⟨Z186,Z3961,Z186,Z186⟩,Z1222,(R u57 Z2074 57),(R u57 Z2921 57)⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4039,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1533,(R u101 Z2311 101),(R Z3235 u64 64)⟩,⟨⟨Z807,Z4135,Z807,Z807⟩,(R u101 (R u65 Z1698 65) 101),Z2435,Z3524⟩,⟨(R u21 Z1053 21),(R u101 Z1894 101),(R u37 (R u21 Z2710 21) 37),Z3791⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,(R u85 Z1108 85),(R u101 Z1941 101),Z2806⟩,⟨⟨Z334,Z3984,Z334,Z334⟩,Z1313,(R Z2167 u122 122),(R u57 Z3013 57)⟩,⟨⟨Z671,Z4078,Z671,Z671⟩,Z1569,Z2361,(R u124 Z3301 124)⟩,⟨Z883,Z1773,(R (R u114 Z2589 114) u122 122),Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3903,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),Z2016,Z2852⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4005,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u28 (R u12 Z1411 12) 28),Z2223,(R u121 Z3138 121)⟩,⟨⟨(R Z747 u11 11),Z4100,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1595,Z2386,Z3331⟩,⟨Z968,Z1817,Z2633,Z3689⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3946,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1201,Z2050,Z2889⟩,⟨⟨Z491,Z4024,Z491,Z491⟩,Z1510,(R u124 Z2261 124),Z3193⟩,⟨⟨Z787,Z4119,Z787,Z787⟩,Z1648,Z2415,Z3467⟩,⟨Z1022,Z1861,(R u124 Z2681 124),Z3756⟩⟩,⟨⟨⟨Z258,Z3966,Z258,Z258⟩,Z1227,(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨(R u28 (R u12 Z577 12) 28),Z4044,(R u28 (R u12 Z577 12) 28),(R u28 (R u12 Z577 12) 28)⟩,Z1539,Z2329,Z3240⟩,⟨⟨Z818,Z4140,Z818,Z818⟩,Z1723,(R Z2460 u64 64),Z3563⟩,⟨(R u85 Z1062 85),(R u101 Z1901 101),(R u101 (R u85 Z2742 85) 101),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1069 85),(R u37 Z1909 37),Z2768⟩,⟨⟨Z287,Z3971,Z287,Z287⟩,Z1235,Z2138,(R u121 Z2940 121)⟩,⟨⟨Z621,Z4065,Z621,Z621⟩,Z1544,Z2341,(R Z3262 u123 123)⟩,⟨⟨(R Z828 u76 76),Z4153,(R Z828 u76 76),(R Z828 u76 76)⟩,(R u114 Z1752 114),Z2478,Z3583⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,Z1983,Z2815⟩,⟨⟨Z359,Z3992,Z359,Z359⟩,(R (R Z1337 u92 92) u122 122),(R Z2192 u11 11),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z709,Z4083,Z709,Z709⟩,(R u91 Z1580 91),Z2370,(R u124 Z3308 124)⟩,⟨Z923,Z1796,Z2600,Z3653⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3909,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1169 85),Z2023,Z2862⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,(R u85 Z1475 85),(R u12 Z2230 12),Z3158⟩,⟨⟨(R u75 Z762 75),Z4105,(R u75 Z762 75),(R u75 Z762 75)⟩,Z1603,Z2391,Z3372⟩,⟨(R u91 Z979 91),Z1840,(R Z2645 u123 123),Z3713⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3952,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1215,Z2058,Z2908⟩,⟨⟨Z504,Z4030,Z504,Z504⟩,Z1519,(R u37 Z2281 37),(R Z3207 u122 122)⟩,⟨⟨Z793,Z4126,Z793,Z793⟩,(R Z1657 u92 92),Z2424,Z3505⟩,⟨(R Z1039 u92 92),Z1869,(R u124 (R u114 Z2687 114) 124),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1082 21),(R u101 Z1932 101),(R u114 Z2792 114)⟩,⟨⟨(R Z296 u69 69),Z3976,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),Z2143,(R u121 Z2944 121)⟩,⟨⟨(R Z643 u5 5),Z4069,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1548,Z2345,Z3293⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4159,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1756,(R u121 (R u114 Z2516 114) 121),Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1133 21),(R u101 Z1988 101),Z2838⟩,⟨⟨Z400,Z3996,Z400,Z400⟩,(R u91 (R u75 Z1379 75) 91),Z2198,(R u57 Z3106 57)⟩,⟨⟨Z719,Z4089,Z719,Z719⟩,(R u91 Z1585 91),Z2374,Z3318⟩,⟨(R u114 Z927 114),Z1800,Z2616,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3916,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,Z2030,Z2878⟩,⟨⟨Z466,Z4016,Z466,Z466⟩,(R u85 Z1484 85),(R u12 Z2238 12),(R Z3180 u64 64)⟩,⟨⟨Z774,Z4110,Z774,Z774⟩,(R u28 Z1617 28),Z2399,Z3433⟩,⟨Z989,Z1846,Z2654,Z3719⟩⟩,⟨⟨⟨Z177,Z3957,Z177,Z177⟩,Z1219,Z2064,(R u57 Z2916 57)⟩,⟨⟨(R Z509 u76 76),Z4036,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1529,(R u101 Z2304 101),(R Z3232 u64 64)⟩,⟨⟨Z797,Z4131,Z797,Z797⟩,(R u37 (R u1 Z1677 1) 37),Z2429,Z3517⟩,⟨(R u21 Z1049 21),(R u101 Z1890 101),(R u124 Z2691 124),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1104 85),(R u101 Z1937 101),(R u114 Z2797 114)⟩,⟨⟨Z331,Z3981,Z331,Z331⟩,Z1288,Z2158,(R u57 Z2956 57)⟩,⟨⟨Z648,Z4074,Z648,Z648⟩,Z1557,Z2353,(R u124 Z3297 124)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4164,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1765,(R u114 Z2580 114),Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3899,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1145 21),(R u101 Z1998 101),Z2849⟩,⟨⟨Z404,Z4000,Z404,Z404⟩,(R u28 Z1405 28),(R u75 Z2209 75),(R u57 Z3118 57)⟩,⟨⟨Z724,Z4095,Z724,Z724⟩,Z1589,Z2382,Z3327⟩,⟨Z936,Z1813,Z2620,Z3668⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3942,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1196,Z2046,(R Z2884 u64 64)⟩,⟨⟨(R u12 Z474 12),Z4021,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1500,Z2254,(R Z3184 u64 64)⟩,⟨⟨(R u12 Z783 12),Z4115,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1641,Z2409,Z3449⟩,⟨(R u28 Z1007 28),Z1854,(R u124 (R u114 Z2675 114) 124),Z3735⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3962,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1223,(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4040,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1536,(R u101 Z2317 101),(R Z3236 u64 64)⟩,⟨⟨Z811,Z4136,Z811,Z811⟩,(R u101 (R u65 Z1703 65) 101),Z2450,Z3525⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1109 85),(R u37 Z1960 37),Z2811⟩,⟨⟨Z335,Z3987,Z335,Z335⟩,Z1319,(R Z2168 u122 122),(R u124 Z3095 124)⟩,⟨⟨Z694,Z4079,Z694,Z694⟩,Z1573,Z2362,(R u124 Z3302 124)⟩,⟨(R Z906 u50 50),Z1774,(R (R u114 Z2591 114) u122 122),Z3620⟩⟩,⟨⟨⟨Z87,Z3905,Z87,Z87⟩,(R u85 Z1159 85),Z2017,Z2855⟩,⟨⟨(R u65 Z437 65),Z4006,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u28 (R Z1416 u27 27) 28) u60 60),Z2224,(R u121 Z3143 121)⟩,⟨⟨(R Z749 u11 11),Z4101,(R Z749 u11 11),(R Z749 u11 11)⟩,(R u91 Z1596 91),Z2387,Z3333⟩,⟨Z969,Z1818,Z2636,Z3707⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3948,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1202,Z2052,Z2894⟩,⟨⟨Z492,Z4025,Z492,Z492⟩,Z1513,(R u124 Z2263 124),Z3199⟩,⟨⟨(R u12 Z788 12),Z4120,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1652,Z2416,Z3491⟩,⟨Z1028,Z1865,(R u124 Z2682 124),Z3758⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3967,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1228,(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4045,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,Z1540,Z2330,Z3246⟩,⟨⟨Z819,Z4148,Z819,Z819⟩,Z1727,(R Z2461 u64 64),Z3564⟩,⟨(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2745 85) 101),Z3826⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
